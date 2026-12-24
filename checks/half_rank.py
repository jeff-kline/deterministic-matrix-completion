"""Check the four bases in the half-rank example by exact Walsh transforms."""

import sys
from itertools import combinations


def walsh(values):
    """Return the unnormalized Walsh transform of an integer list."""
    out = values.copy()
    stride = 1
    while stride < len(out):
        for start in range(0, len(out), 2 * stride):
            for i in range(start, start + stride):
                a, b = out[i], out[i + stride]
                out[i], out[i + stride] = a + b, a - b
        stride *= 2
    return out


def apply_c(y, t):
    result = 0
    for bit in range(0, t, 2):
        lo = (y >> bit) & 1
        hi = (y >> (bit + 1)) & 1
        result |= (hi | ((lo ^ hi) << 1)) << bit
    return result


def verify(t):
    assert t >= 2 and t % 2 == 0
    side = 1 << t
    m = side * side
    signs = {key: [] for key in ("zero", "identity", "C")}
    for x in range(side):
        for y in range(side):
            signs["zero"].append(1)
            signs["identity"].append((-1) ** bin(x & y).count("1"))
            signs["C"].append((-1) ** bin(x & apply_c(y, t)).count("1"))

    # The fourth basis is the identity. Its three cross products are
    # normalized signed Walsh matrices, so their magnitudes are immediate.
    for s in signs.values():
        assert all(v * v == 1 for v in s)
        assert walsh([v * v for v in s]) == [m] + [0] * (m - 1)
    # For the other three pairs, the entry indexed by i,j is the
    # Walsh coefficient at i XOR j divided by m.
    for left, right in combinations(signs.values(), 2):
        spectrum = walsh([a * b for a, b in zip(left, right)])
        assert all(v * v == m for v in spectrum)
    print(f"n={2*m} rank={m}  all six basis pairs verified")


if __name__ == "__main__":
    if sys.prefix == sys.base_prefix or not __debug__:
        raise SystemExit("Use the project virtual environment with assertions enabled.")
    for dimension in (2, 4, 6):
        verify(dimension)
