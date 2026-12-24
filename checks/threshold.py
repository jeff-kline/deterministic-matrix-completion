"""Numerical illustration of equation (2) at a = 1/2 and c = 1."""

import sys
from math import acos, cos, fsum, pi, sin


def tail_moments(t):
    """Integrate 1, x and x^2 over x > t using x = 2 cos(theta)."""
    angle = acos(t / 2)
    mass = (2 * angle - sin(2 * angle)) / pi
    first = 8 * sin(angle)**3 / (3 * pi)
    second = (2 * angle - sin(4 * angle) / 2) / pi
    return mass, first, second


def main():
    # The strictly convex objective has derivative (t - E[(T-t)_+]) / 2.
    low, high = 0.0, 2.0
    for _ in range(40):
        t = (low + high) / 2
        mass, first, _ = tail_moments(t)
        if t < first - t * mass:
            low = t
        else:
            high = t

    t = (low + high) / 2
    mass, first, second = tail_moments(t)
    excess = second - 2 * t * first + t**2 * mass
    threshold = 0.75 + (t**2 + excess) / 4

    # Direct midpoint quadrature of the excess moments in the angle variable.
    panels = 10_000
    step = acos(t / 2) / panels
    angles = [(i + 0.5) * step for i in range(panels)]
    weights = [4 * step * sin(angle)**2 / pi for angle in angles]
    gaps = [2 * cos(angle) - t for angle in angles]
    for power, expected in ((1, t), (2, excess)):
        integral = fsum(w * gap**power for w, gap in zip(weights, gaps))
        if abs(integral - expected) > 1e-8:
            raise SystemExit(f"Excess moment {power} failed the quadrature check")

    print(f"Equation (2) numerical illustration  t={t:.8f}  b_1(1/2)={threshold:.8f}")
    print("40 bisections and 10000 midpoint panels  absolute moment tolerance 1e-8")


if __name__ == "__main__":
    if sys.prefix == sys.base_prefix or not __debug__:
        raise SystemExit("Use the project virtual environment with assertions enabled.")
    main()
