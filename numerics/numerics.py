"""Numerical cross-checks only. Run python numerics.py with NumPy installed."""

from itertools import combinations
from math import comb, gcd
import platform

import numpy as np


TOL = 1e-10
MAX_N = 72
MAX_M = 10


def signed(n, jumps):
    """A set of signed residues. In particular n/2 appears only once."""
    return tuple(sorted({s * a % n for a in jumps for s in (1, -1)}))


def cosines(n):
    """Table with rows p = 1,...,n-1 and columns a = 0,...,n-1."""
    residues = np.arange(n, dtype=np.int64)
    return np.cos((2 * np.pi / n) * (residues[1:, None] * residues % n))


def spectrum(c, jumps):
    """Hessian eigenvalues for all nonzero p (rows), nonzero modes k (columns)."""
    w = c[:, jumps]
    return w @ (1 - w).T


def sanity():
    """Check the formula against a directly assembled Hessian on four examples."""
    examples = [(3, (1,)), (10, (1, 5)), (16, (1, 2, 4, 8)), (17, (1, 2))]
    for n, reps in examples:
        jumps = signed(n, reps)
        ev = spectrum(cosines(n), jumps)
        for p in range(1, n):
            theta = 2 * np.pi * p * np.arange(n) / n
            h = np.zeros((n, n))
            for u, v in combinations(range(n), 2):
                if (v - u) % n in jumps:
                    w = np.cos(theta[v] - theta[u])
                    h[u, u] += w
                    h[v, v] += w
                    h[u, v] = h[v, u] = -w
            # Include the constant mode before sorting, since negative modes may occur.
            expected = np.sort(np.append(ev[p - 1], 0.0))
            np.testing.assert_allclose(np.linalg.eigvalsh(h), expected, atol=TOL, rtol=0)
        print(f"Direct Hessian agrees for all nonzero p at {n=}, T={reps}. "
              f"Minimum on nonconstant modes for p=1 is {ev[0].min():.12g}.")


def check_graphs(n, graphs):
    """Return the weakest best margin and a witness for a set of connected graphs."""
    c = cosines(n)
    # Precompute each signed jump's outer product in the eigenvalue formula.
    rows = c.T
    terms = rows[:, :, None] * (1 - rows[:, None, :])
    weakest = (float("inf"), (), 0)
    for jumps in sorted(graphs):
        ev = terms[jumps[0]].copy()
        positive = c[:, jumps[0]] > TOL
        for a in jumps[1:]:
            ev += terms[a]
            positive &= c[:, a] > TOL
        if not np.any(positive):
            raise ArithmeticError(f"No all-positive witness at {n=}, {jumps=}")
        # Require the positive-cosine witness itself to pass the eigenvalue test.
        by_twist = ev.min(axis=1)
        i = int(np.argmax(np.where(positive, by_twist, -np.inf)))
        margin = float(by_twist[i])
        if not margin > TOL:
            raise ArithmeticError(f"No resolved stable twist at {n=}, {jumps=}, {margin=}")
        weakest = min(weakest, (margin, jumps, i + 1))
    return weakest


def small(n):
    # Enumerate literally every allowed T, including empty sets and redundant signs.
    kmax = 0
    while 4 ** (kmax + 1) < n:
        kmax += 1
    total = connected = 0
    graphs = set()
    for size in range(kmax + 1):
        for jumps in combinations(range(1, n), size):
            total += 1
            if gcd(n, *jumps) == 1:
                connected += 1
                graphs.add(signed(n, jumps))
    assert total == sum(comb(n - 1, r) for r in range(kmax + 1))

    # Independently enumerate every symmetric graph with 2^degree < n.
    # Only the involution n/2 can contribute a singleton instead of a pair.
    broader = set()
    dmax = (n - 1).bit_length() - 1
    for size in range(1, (dmax + 1) // 2 + 1):
        for reps in combinations(range(1, n // 2 + 1), size):
            s = signed(n, reps)
            if 2 ** len(s) < n and gcd(n, *reps) == 1:
                broader.add(s)
    assert graphs == {s for s in broader if 4 ** ((len(s) + 1) // 2) < n}
    weakest = check_graphs(n, broader)
    return (total, connected, len(graphs), len(broader)), weakest


def main():
    print("Floating-point cross-check only. Python", platform.python_version(), "NumPy", np.__version__)
    print(f"Tolerance {TOL:g}. A positive test requires minimum Hessian eigenvalue > tolerance.")
    sanity()
    print("Rows count all labelled T with 4^|T| < n, then connected T, then distinct")
    print("connected signed jump sets from these T, then connected signed sets with 2^degree < n.")
    print("No quotient by graph isomorphism. Connectivity via gcd. Each signed set evaluated once.")
    print("n   all_T   connected_T   signed_main   signed_degree")
    totals = [0] * 4
    worst = (float("inf"), 0, (), 0)
    for n in range(2, MAX_N + 1):
        counts, (margin, jumps, p) = small(n)
        print(f"{n:2} {counts[0]:7} {counts[1]:13} {counts[2]:13} {counts[3]:15}")
        totals = [a + b for a, b in zip(totals, counts)]
        worst = min(worst, (margin, n, jumps, p))
    print("Totals", *totals)
    print("Every graph passed. Weakest best margin among all-positive twists (margin, n, signed, p)")
    print(worst)
    print("Dyadic family. Report max over p != 0 of min over k != 0 of lambda_k(p).")
    print("m    n    degree    best margin         p     k   stable  unresolved")
    for m in range(1, MAX_M + 1):
        n = 2**m
        jumps = signed(n, [2**i for i in range(m)])
        assert len(jumps) == 2 * m - 1
        ev = spectrum(cosines(n), jumps)
        by_twist = ev.min(axis=1)
        i = int(np.argmax(by_twist))
        k = int(np.argmin(ev[i])) + 1
        stable = int(np.count_nonzero(by_twist > TOL))
        uncertain = int(np.count_nonzero(np.abs(by_twist) <= TOL))
        print(f"{m:2} {n:4} {len(jumps):9} {by_twist[i]:20.12g} {i+1:5} {k:5} {stable:8} {uncertain:11}")
        if not np.all(by_twist < -TOL):
            raise ArithmeticError(f"Dyadic family at m={m} has stable or unresolved twists")
    print("Every nonzero dyadic twist has a negative eigenvalue below -tolerance.")


if __name__ == "__main__":
    main()
