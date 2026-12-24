"""Algebra tests for the resolvent and correction. No asymptotic claims."""
from fractions import Fraction as F
from itertools import combinations
import sys


def scalar_checks():
    count = 0
    for den in range(3, 17):
        for k in range(2, den):
            for l in range(1, k):
                p, q = F(l, den), F(k, den)
                rho = 1 - q
                u1 = p / (q * (1 - p))
                assert u1 < 1 / rho
                assert 1 - (1-p)*(1+u1*u1*q*rho) == p*(q-p)/(q*(1-p))
                for t in (F(0), F(1, 3), F(1, 2), F(2, 3), F(1)):
                    u = t*u1
                    lam = p + (1-p)*rho*u
                    z = u / (lam * (1+q*u))
                    assert 0 <= z <= 1 and (z == 1) == (t == 1)
                    ell = lam / (p*(1-rho*u))
                    h = rho*(1+q*u)
                    assert ell == 1 / (1-z*h)
                    assert lam == p*ell / (1-p+p*ell)
                    assert h*(1-p+p*ell) == rho/(1-z*lam)
                    assert lam == p*ell*(1-u*rho)
                    assert lam/(1-z*lam) == p*ell*(1+u*q)
                    assert (1-lam)/(p*ell*lam) == (1-p)/(p*p*ell*ell)
                    count += 1
    for i in range(1, 100):
        t = F(i, 100)
        assert (1-t)**2 + 4*t*F(1, 4) == 1-t+t*t < 1
    print(f"{count} exact scalar checks and 99 exact projection perturbations")


def transpose(a):
    return list(map(list, zip(*a)))


def adjoint(a):
    return [[x.conjugate() for x in row] for row in transpose(a)]


def mul(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def combination(a, b, t=F(1)):
    return [[x+t*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def outer(u, v):
    return [[x*y for y in v] for x in u]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    out = [r+s for r, s in zip(a, eye(n))]
    for i in range(n):
        j = max(range(i, n), key=lambda j: abs(out[j][i]))
        out[i], out[j] = out[j], out[i]
        lead = out[i][i]
        if not lead:
            raise ArithmeticError("singular")
        out[i] = [x/lead for x in out[i]]
        for j in range(n):
            if j != i:
                out[j] = [x-out[j][i]*y for x, y in zip(out[j], out[i])]
    return [r[n:] for r in out]


def bits(n, mask):
    return [[x*((mask >> i) & 1) for x in r] for i, r in enumerate(eye(n))]


def masked(h, mask, z):
    n = len(h)
    m = bits(n, mask)
    a = inverse(combination(eye(n), mul(h, m), -z))
    return mul(m, a), a


def cavity():
    # An exactly rational projection. Test every forced pair of masks.
    v = [F(i) for i in [1, 2, -3, 4]]
    h = combination(eye(4), outer(v, v), -1/sum(x*x for x in v))
    assert mul(h, h) == h
    d = [[F(1+i) * x for x in r] for i, r in enumerate(eye(4))]
    counters = [0, 0]
    for z in (F(-1, 3), F(2, 3), 0.7+0.2j, -0.4+0.8j):
        numeric = isinstance(z, complex)
        tol = 1e-11 if numeric else 0
        pairs = [masked(h, mask, z) for mask in range(16)]
        for i in range(4):
            for mask in range(16):
                if mask & (1 << i):
                    continue
                f0, a0 = pairs[mask]
                f1, a1 = pairs[mask | (1 << i)]
                ell, a = f1[i][i], a0[i]
                err = combination(combination(f1, f0, -1), outer(a, a), -ell)
                assert max(abs(x) for row in err for x in row) <= tol
                assert all(abs(x-ell*y) <= tol for x, y in zip(a1[i], a))
                y1 = mul(mul(f1, d), adjoint(f1))
                row = mul(mul([a], d), adjoint(f0))[0]
                assert all(abs(x-ell*y-y1[i][i]*v.conjugate()) <= tol
                           for x, y, v in zip(y1[i], row, a))
                counters[int(numeric)] += 1
    print(f"{counters[0]} exact and {counters[1]} complex numerical forced-bit pairs")


def thinning():
    # B=(I-J/3) tensor (I-J/3), J all ones. Exhaust independent
    # erasure sets through the dimension of the normal space and all thinnings.
    h = [[F(int(i == j))-F(1, 3) for j in range(3)] for i in range(3)]
    b = [[h[i//3][j//3]*h[i%3][j%3] for j in range(9)] for i in range(9)]
    assert mul(b, b) == b
    theta = F(3, 5)
    count = masks = 0
    for size in range(1, 5):
        for cells in combinations(range(9), size):
            try:
                ginv = inverse([[b[i][j] for j in cells] for i in cells])
            except ArithmeticError:
                continue
            lifts = mul([[row[j] for j in cells] for row in b], ginv)
            assert mul(b, lifts) == lifts
            assert [lifts[i] for i in cells] == eye(size)
            masks += 1
            residual = [F(2*i-5, 7) for i in cells]
            for keep in range(1 << size):
                tau = [(keep >> i) & 1 for i in range(size)]
                rhs = [[-(t-theta)*r/(1-theta)] for t, r in zip(tau, residual)]
                delta = mul(lifts, rhs)
                assert all(delta[j][0] == -residual[i]
                           for i, j in enumerate(cells) if tau[i])
                count += 1
    print(f"{masks} exact interpolation maps and {count} exact thinnings")


if __name__ == "__main__":
    if sys.prefix == sys.base_prefix or not __debug__:
        raise SystemExit("Use the project virtual environment with assertions enabled.")
    scalar_checks()
    cavity()
    thinning()
