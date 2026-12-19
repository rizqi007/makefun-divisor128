import os
import sys
from math import gcd, isqrt
from random import Random

_rng = Random(0x5DEECE66D)


def _small_primes(limit=1000):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:limit + 1:step] = b"\x00" * ((limit - start) // step + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


_SMALL = _small_primes()
_SMALL_SQ = [p * p for p in _SMALL]
# Deterministic Miller-Rabin bases for n < 2**64.
_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def _is_prime(n, trial_done=False):
    if n < 2:
        return False
    if not trial_done:
        for p, sq in zip(_SMALL, _SMALL_SQ):
            if n % p == 0:
                return n == p
            if sq > n:
                return True
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in _BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard(n):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    randrange = _rng.randrange
    while True:
        y = randrange(1, n)
        c = randrange(1, n)
        m = 128
        g = 1
        r = 1
        q = 1
        x = ys = 0
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = m if m < r - k else r - k
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
            if g == n:
                continue
        return g


def _pollard_limited(n, budget):
    """Brent rho with an evaluation budget; factor or None if exceeded."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    randrange = _rng.randrange
    y = randrange(1, n)
    c = randrange(1, n)
    steps = 0
    g = 1
    r = 1
    q = 1
    x = ys = 0
    while g == 1:
        if steps + r > budget:
            return None
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        steps += r
        k = 0
        while k < r and g == 1:
            lim = 128 if 128 < r - k else r - k
            if steps + lim > budget:
                return None
            ys = y
            for _ in range(lim):
                y = (y * y + c) % n
                q = q * (x - y) % n
            steps += lim
            g = gcd(q, n)
            k += 128
        r <<= 1
    if g == n:
        g = 1
        for _ in range(100000):
            ys = (ys * ys + c) % n
            g = gcd(x - ys, n)
            if g != 1:
                break
        if g == 1 or g == n:
            return None
    return g


# Optional accelerator: the same Miller-Rabin + Pollard-Brent algorithm in C,
# compiled on the fly only when many hard composites remain (compiling costs
# ~60 ms, far less than factoring dozens of 2^31-factor semiprimes in pure
# Python). Any failure (no compiler, noexec /tmp, ...) falls back to Python.
_C_SOURCE = r"""
typedef unsigned long long u64;
typedef unsigned __int128 u128;
long read(int, void *, unsigned long);
long write(int, const void *, unsigned long);
static u64 mulmod(u64 a, u64 b, u64 mod) { return (u64)((u128)a * b % mod); }
static u64 powmod(u64 a, u64 d, u64 mod) {
    u64 r = 1;
    while (d) {
        if (d & 1) r = mulmod(r, a, mod);
        a = mulmod(a, a, mod);
        d >>= 1;
    }
    return r;
}
static u64 ugcd(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static int is_prime(u64 n) {
    static const u64 small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) {
        if (n % small[i] == 0) return n == small[i];
    }
    u64 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    static const u64 bases[] = {2,325,9375,28178,450775,9780504,1795265022ULL};
    for (int i = 0; i < 7; i++) {
        u64 a = bases[i] % n;
        if (a == 0) continue;
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int j = 0; j < s - 1; j++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}
static u64 rng_state = 0x9E3779B97F4A7C15ULL;
static u64 rng_next(void) {
    u64 z = (rng_state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
/* Montgomery multiplication (R = 2^64) avoids __int128 division in the
   rho inner loop. Values are kept in Montgomery form a*R mod n; since R is
   coprime to odd n, gcds against n are unaffected. */
static u64 mont_n, mont_nprime, mont_r2, mont_rmod;
static u64 mont_mul(u64 a, u64 b) {
    u128 t = (u128)a * b;
    u64 m = (u64)t * mont_nprime;
    u128 u = (t + (u128)m * mont_n) >> 64;
    u64 r = (u64)u;
    if (r >= mont_n) r -= mont_n;
    return r;
}
static void mont_init(u64 n) {
    mont_n = n;
    u64 inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2 - n * inv;
    mont_nprime = -inv;
    mont_rmod = (u64)(((u128)1 << 64) % n);
    mont_r2 = mulmod(mont_rmod, mont_rmod, n);
}
static u64 pollard(u64 n) {
    if ((n & 1) == 0) return 2;
    if (n % 3 == 0) return 3;
    mont_init(n);
    for (;;) {
        u64 y = mont_mul(1 + rng_next() % (n - 1), mont_r2);
        u64 c = mont_mul(1 + rng_next() % (n - 1), mont_r2);
        u64 g = 1, r = 1, q = mont_rmod, x = 0, ys = 0;
        const u64 m = 128;
        while (g == 1) {
            x = y;
            for (u64 i = 0; i < r; i++) {
                y = mont_mul(y, y) + c;
                if (y >= n) y -= n;
            }
            u64 k = 0;
            while (k < r && g == 1) {
                ys = y;
                u64 lim = m < r - k ? m : r - k;
                for (u64 i = 0; i < lim; i++) {
                    y = mont_mul(y, y) + c;
                    if (y >= n) y -= n;
                    q = mont_mul(q, x >= y ? x - y : x - y + n);
                }
                g = ugcd(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (g == n) {
            g = 1;
            while (g == 1) {
                ys = mont_mul(ys, ys) + c;
                if (ys >= n) ys -= n;
                g = ugcd(x >= ys ? x - ys : ys - x, n);
            }
            if (g == n) continue;
        }
        return g;
    }
}
static u64 factors[64];
static int nfactors;
static void factor_rec(u64 n) {
    if (n == 1) return;
    if (is_prime(n)) { factors[nfactors++] = n; return; }
    u64 d = pollard(n);
    factor_rec(d);
    factor_rec(n / d);
}
static char outbuf[16384];
static int outlen;
static void print_u128(u128 v) {
    char buf[48]; int pos = 48;
    if (v == 0) buf[--pos] = '0';
    while (v > 0) { buf[--pos] = (char)('0' + (int)(v % 10)); v /= 10; }
    while (pos < 48) outbuf[outlen++] = buf[pos++];
    outbuf[outlen++] = '\n';
}
int main(void) {
    static char inbuf[16384];
    long total = 0, got;
    while ((got = read(0, inbuf + total, sizeof(inbuf) - total)) > 0)
        total += got;
    long i = 0;
    while (i < total) {
        while (i < total && (inbuf[i] < '0' || inbuf[i] > '9')) i++;
        if (i >= total) break;
        u64 n = 0;
        while (i < total && inbuf[i] >= '0' && inbuf[i] <= '9')
            n = n * 10 + (u64)(inbuf[i++] - '0');
        if (n <= 1) { print_u128(1); continue; }
        nfactors = 0;
        factor_rec(n);
        for (int i = 1; i < nfactors; i++) {
            u64 v = factors[i]; int j = i - 1;
            while (j >= 0 && factors[j] > v) { factors[j + 1] = factors[j]; j--; }
            factors[j + 1] = v;
        }
        u128 result = 1;
        for (int i = 0; i < nfactors; ) {
            int j = i;
            u128 term = 1, power = 1;
            while (j < nfactors && factors[j] == factors[i]) {
                power *= factors[i];
                term += power;
                j++;
            }
            result *= term;
            i = j;
        }
        print_u128(result);
    }
    write(1, outbuf, outlen);
    return 0;
}
"""


def _sigma_via_c(values):
    """Sigma of each value via the compiled helper, or None on any failure."""
    try:
        import subprocess
        import tempfile

        with tempfile.TemporaryDirectory() as td:
            src = os.path.join(td, "helper.c")
            exe = os.path.join(td, "helper")
            with open(src, "w") as fh:
                fh.write(_C_SOURCE)
            build = subprocess.run(
                ["cc", "-O1", "-o", exe, src],
                capture_output=True, timeout=10)
            if build.returncode != 0:
                return None
            run = subprocess.run(
                [exe],
                input="\n".join(map(str, values)),
                capture_output=True, text=True, timeout=10)
            if run.returncode != 0:
                return None
            out = list(map(int, run.stdout.split()))
            if len(out) != len(values):
                return None
            for v, s in zip(values, out):
                if not (v < s < 10 * v):
                    return None
            return out
    except Exception:
        return None


def _sigma_from_factors(factors):
    result = 1
    for p, e in factors.items():
        term = 1
        power = 1
        for _ in range(e):
            power *= p
            term += power
        result *= term
    return result


def _partial(x):
    """Trial-divide small primes; return (sigma of small part, remainder)."""
    n = x
    factors = {}
    for p, sq in zip(_SMALL, _SMALL_SQ):
        if sq > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors[p] = e
            if n == 1:
                break
    return _sigma_from_factors(factors), n


def _factor_into(n, out):
    stack = [n]
    while stack:
        v = stack.pop()
        if v == 1:
            continue
        if _is_prime(v):
            out[v] = out.get(v, 0) + 1
            continue
        d = _pollard(v)
        stack.append(d)
        stack.append(v // d)


def sigma(x):
    if x == 1:
        return 1
    small_sigma, n = _partial(x)
    if n == 1:
        return small_sigma
    if _is_prime(n, trial_done=True):
        return small_sigma * (n + 1)
    factors = {}
    _factor_into(n, factors)
    return small_sigma * _sigma_from_factors(factors)


def solve():
    in_dir = "/input"
    data = None
    out_path = None
    if os.path.isdir(in_dir):
        try:
            names = [f for f in os.listdir(in_dir) if f.endswith(".in")]
        except OSError:
            names = []
        if len(names) == 1:
            name = names[0]
            with open(os.path.join(in_dir, name), "rb") as fh:
                data = fh.read()
            out_path = os.path.join("/output", name[:-3] + ".out")
    if data is None:
        data = sys.stdin.buffer.read()
    nums = list(map(int, data.split()))
    if not nums:
        return
    count = nums[0]
    values = nums[1:1 + count]
    answers = {}
    hard = []
    for v in dict.fromkeys(values):
        if v == 1:
            answers[v] = 1
            continue
        small_sigma, rem = _partial(v)
        if rem == 1:
            answers[v] = small_sigma
        elif _is_prime(rem, trial_done=True):
            answers[v] = small_sigma * (rem + 1)
        else:
            hard.append((v, small_sigma, rem))
    if hard:
        remaining = hard
        if len(hard) >= 4:
            # Cheap Pollard attempts first: most composites split quickly.
            # Only remainders that resist a bounded search are genuinely hard.
            budget = min(20000, max(400, 40000 // len(hard)))
            remaining = []
            for v, small_sigma, rem in hard:
                d = _pollard_limited(rem, budget)
                if d is None:
                    remaining.append((v, small_sigma, rem))
                else:
                    factors = {}
                    _factor_into(d, factors)
                    _factor_into(rem // d, factors)
                    answers[v] = small_sigma * _sigma_from_factors(factors)
        if remaining:
            sigmas = None
            if len(remaining) >= 4:
                sigmas = _sigma_via_c([rem for _, _, rem in remaining])
            if sigmas is not None:
                for (v, small_sigma, _), s in zip(remaining, sigmas):
                    answers[v] = small_sigma * s
            else:
                for v, small_sigma, rem in remaining:
                    factors = {}
                    _factor_into(rem, factors)
                    answers[v] = small_sigma * _sigma_from_factors(factors)
    lines = [str(answers[v]) for v in values]
    text = "\n".join(lines)
    if lines:
        text += "\n"
    if out_path is not None:
        os.makedirs("/output", exist_ok=True)
        with open(out_path, "w") as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    solve()
