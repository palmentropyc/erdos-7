#!/usr/bin/env python3
"""
Independent Verification Program 1 (Literal CRT Bitset Scan) for Erdős Problem #7:
Exact covering deficits at both boundaries of Fang's exclusivity criterion.

Method:
  - Explicitly constructs the residue class x == r_d (mod d) for every divisor d > 1
    of N via the Chinese Remainder Theorem from the p-adic / q_j-adic words in
    Theorems A and B.
  - Verifies bijection with all non-unit divisors of N.
  - Allocates a literal bytearray of length N, marks all residues covered by each
    congruence class, and counts the exact uncovered residues directly.
  - Compares against the closed-form formulas of Theorems A and B.
  - Runs a positive control (exclusive Fang family) and two negative tamper controls
    that must be rejected for the exact mathematical reasons predicted by the proof.

No reliance on `assert`; exits with non-zero status on any failure.
"""

from fractions import Fraction
import itertools
import math
import sys
import time


def fail(msg):
    print(f"FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def check(cond, msg):
    if not cond:
        fail(msg)


def signed_bell_numbers(max_k):
    B = [0] * (max_k + 1)
    B[0] = 1
    for n in range(max_k):
        B[n + 1] = -sum(math.comb(n, k) * B[k] for k in range(n + 1))
    return B


BELL_B = signed_bell_numbers(20)


def S_pe(p, e):
    return (p ** e - 1) // (p - 1)


def bell_value(factors):
    if not factors:
        return 1
    M = 1
    Xs = []
    for p, e in factors:
        M *= p ** e
        Xs.append(Fraction(S_pe(p, e), p ** e))
    k = len(factors)
    total = Fraction(0)
    for mask in range(1 << k):
        prod = Fraction(BELL_B[mask.bit_count()])
        for i in range(k):
            if (mask >> i) & 1:
                prod *= Xs[i]
        total += prod
    val = total * M
    check(val.denominator == 1, f"Non-integer Bell value for {factors}: {val}")
    return val.numerator


def words_to_crt(primes, word_dict):
    """Convert prime-adic digit words (LSB first) to an integer pair (mod, res)."""
    mod = 1
    res = 0
    for m, digs in word_dict.items():
        p = primes[m]
        pe = p ** len(digs)
        r = 0
        pw = 1
        for d in digs:
            check(0 <= d < p, f"Digit {d} out of range [0, {p}) at prime {p}")
            r += d * pw
            pw *= p
        inv = pow(mod, -1, pe)
        step = ((r - res) * inv) % pe
        res = res + mod * step
        mod *= pe
    check(0 <= res < mod, f"CRT residue {res} out of range [0, {mod})")
    return mod, res


def check_divisor_bijection(primes, exps, assigns):
    N = math.prod(p ** e for p, e in zip(primes, exps))
    expected_count = math.prod(e + 1 for e in exps) - 1
    mods = [d for d, _ in assigns]
    check(len(mods) == expected_count,
          f"Expected {expected_count} non-unit divisors, got {len(mods)}")
    check(len(set(mods)) == expected_count, "Duplicate moduli in assignment")
    for d, r in assigns:
        check(d > 1 and N % d == 0, f"Invalid divisor {d} of {N}")
        check(0 <= r < d, f"Residue {r} out of range for modulus {d}")
    return N


def literal_uncovered_count(N, assigns):
    """Count uncovered residues mod N by literal bytearray marking."""
    covered = bytearray(N)
    for d, r in assigns:
        count = (N - 1 - r) // d + 1
        covered[r::d] = b"\x01" * count
    return N - sum(covered)


def build_theorem_A_words(p, qs, bs, tamper=None):
    """Construct the explicit residue classes of Theorem A for N = p * prod q_j^{b_j}."""
    check(len(qs) == p and len(bs) == p, "Theorem A requires exactly p primes > p")
    primes = [p] + list(qs)
    exps = [1] + list(bs)
    k = p + 1

    def wq(m, e, target):
        return (k,) * (e - 1) + (target,)

    divs = [t for t in itertools.product(*[range(e + 1) for e in exps]) if any(t)]
    assigns = []
    for t in divs:
        S = [m for m in range(k) if t[m] > 0]
        w = {}
        if 0 not in S:
            cyc = {S[i]: S[(i + 1) % len(S)] for i in range(len(S))}
            for m in S:
                w[m] = wq(m, t[m], cyc[m])
        else:
            S_ord = [m for m in S if m > 0]
            if not S_ord:
                w[0] = (0,)
            elif S_ord == [p - 1, p]:
                w[0] = (1,)
                bonus = 0 if tamper == "drop_bonus" else (k + 1)
                w[p - 1] = wq(p - 1, t[p - 1], bonus)
                w[p] = wq(p, t[p], bonus)
            else:
                succ0 = S_ord[0]
                w[0] = (succ0 + 1,) if succ0 <= p - 2 else (1,)
                cyc = {0: S_ord[0]}
                for idx in range(len(S_ord) - 1):
                    cyc[S_ord[idx]] = S_ord[idx + 1]
                cyc[S_ord[-1]] = 0
                for m in S_ord:
                    w[m] = wq(m, t[m], cyc[m])
        assigns.append(words_to_crt(primes, w))
    return primes, exps, assigns


def build_theorem_B_words(p, a, qs, bs):
    """Construct the explicit residue classes of Theorem B for N = p^a * prod q_j^{b_j}."""
    check(p >= 5 and a >= 2 and len(qs) == p - 1 and len(bs) == p - 1,
          "Theorem B requires p >= 5, a >= 2, and p - 1 primes > p")
    primes = [p] + list(qs)
    exps = [a] + list(bs)
    k = p

    def wq(m, e, target):
        return (k,) * (e - 1) + (target,)

    divs = [t for t in itertools.product(*[range(e + 1) for e in exps]) if any(t)]
    assigns = []
    for t in divs:
        S = [m for m in range(k) if t[m] > 0]
        w = {}
        if 0 not in S:
            cyc = {S[i]: S[(i + 1) % len(S)] for i in range(len(S))}
            for m in S:
                w[m] = wq(m, t[m], cyc[m])
        else:
            i = t[0]
            S_ord = [m for m in S if m > 0]
            if not S_ord:
                w[0] = (0,) if i == 1 else (p - 1,) * (i - 1) + (0,)
            elif S_ord == [1]:
                if i == 1:
                    w[0] = (2,)
                    w[1] = wq(1, t[1], 0)
                else:
                    w[0] = (2,) + (0,) * (i - 2) + (1,)
                    w[1] = wq(1, t[1], k + 1)
            else:
                if i == 1:
                    if S_ord == [p - 2, p - 1]:
                        w[0] = (1,)
                        w[p - 2] = wq(p - 2, t[p - 2], k + 1)
                        w[p - 1] = wq(p - 1, t[p - 1], k + 1)
                    else:
                        succ0 = S_ord[0]
                        w[0] = (succ0 + 1,) if succ0 <= p - 3 else (1,)
                        cyc = {0: S_ord[0]}
                        for idx in range(len(S_ord) - 1):
                            cyc[S_ord[idx]] = S_ord[idx + 1]
                        cyc[S_ord[-1]] = 0
                        for m in S_ord:
                            w[m] = wq(m, t[m], cyc[m])
                else:
                    ordered = [m for m in S_ord if m >= 2] + [m for m in S_ord if m < 2]
                    succ0 = ordered[0]
                    w[0] = (p - 1,) * (i - 1) + (succ0 - 1,)
                    cyc = {0: ordered[0]}
                    for idx in range(len(ordered) - 1):
                        cyc[ordered[idx]] = ordered[idx + 1]
                    cyc[ordered[-1]] = 0
                    for m in S_ord:
                        w[m] = wq(m, t[m], cyc[m])
        assigns.append(words_to_crt(primes, w))
    return primes, exps, assigns


def build_exclusive_fang(primes, exps):
    """Positive control: Fang's exclusive cycle construction when p_1 > k."""
    k = len(primes)
    check(min(primes) > k, "Exclusive control requires all primes > k")
    divs = [t for t in itertools.product(*[range(e + 1) for e in exps]) if any(t)]
    assigns = []
    for t in divs:
        S = [m for m in range(k) if t[m] > 0]
        cyc = {S[i]: S[(i + 1) % len(S)] for i in range(len(S))}
        w = {m: (k,) * (t[m] - 1) + (cyc[m],) for m in S}
        assigns.append(words_to_crt(primes, w))
    return assigns


def main():
    t0 = time.time()
    print("=== Program 1: Literal CRT Bitset Verification ===")

    # 1. Theorem A cases (p = 3 and p = 5, squarefree and prime powers)
    cases_A = [
        (3, [5, 7, 11], [1, 1, 1]),
        (3, [5, 7, 13], [1, 1, 1]),
        (3, [5, 7, 11], [2, 1, 1]),
        (3, [5, 7, 11], [1, 2, 1]),
        (3, [5, 7, 11], [1, 1, 2]),
        (3, [5, 7, 11], [3, 1, 1]),
        (3, [5, 7, 11], [2, 2, 1]),
        (3, [5, 7, 11], [2, 2, 2]),
        (3, [7, 11, 13], [2, 1, 1]),
        (5, [7, 11, 13, 17, 19], [1, 1, 1, 1, 1]),
    ]
    print("\n[Theorem A: literal mod-N CRT scan]")
    for p, qs, bs in cases_A:
        primes, exps, assigns = build_theorem_A_words(p, qs, bs)
        N = check_divisor_bijection(primes, exps, assigns)
        uncov = literal_uncovered_count(N, assigns)
        bm = bell_value(list(zip(primes, exps)))
        excess = bell_value(list(zip(qs[:p - 2], bs[:p - 2]))) * S_pe(qs[p - 2], bs[p - 2]) * S_pe(qs[p - 1], bs[p - 1])
        pred = bm + excess
        check(uncov == pred, f"Theorem A mismatch at N={N}: direct={uncov}, formula={pred}")
        density = Fraction(uncov, N)
        check(density > Fraction(3, 16), f"Density bound failed at N={N}: {float(density)}")
        print(f"  PASS A: p={p}, qs={qs}, bs={bs}, N={N:8d} | u={uncov:7d} (Bell={bm:7d}, +ex={excess:5d}) | u/N={float(density):.6f}")

    # 2. Theorem B cases (p = 5, a = 2 and a = 3, squarefree and prime powers)
    cases_B = [
        (5, 2, [7, 11, 13, 17], [1, 1, 1, 1]),
        (5, 3, [7, 11, 13, 17], [1, 1, 1, 1]),
        (5, 2, [7, 11, 13, 17], [2, 1, 1, 1]),
        (5, 2, [7, 11, 13, 17], [1, 2, 1, 1]),
        (5, 2, [7, 11, 13, 17], [1, 1, 2, 1]),
        (5, 2, [7, 11, 13, 17], [1, 1, 1, 2]),
        (5, 2, [7, 11, 13, 19], [1, 1, 1, 1]),
    ]
    print("\n[Theorem B: literal mod-N CRT scan]")
    for p, a, qs, bs in cases_B:
        primes, exps, assigns = build_theorem_B_words(p, a, qs, bs)
        N = check_divisor_bijection(primes, exps, assigns)
        uncov = literal_uncovered_count(N, assigns)
        bm = bell_value(list(zip(primes, exps)))
        excess = (p ** (a - 1)) * bell_value(list(zip(qs[:p - 3], bs[:p - 3]))) * S_pe(qs[p - 3], bs[p - 3]) * S_pe(qs[p - 2], bs[p - 2])
        pred = bm + excess
        check(uncov == pred, f"Theorem B mismatch at N={N}: direct={uncov}, formula={pred}")
        density = Fraction(uncov, N)
        check(density > Fraction(1, 6), f"Density bound failed at N={N}: {float(density)}")
        print(f"  PASS B: p={p}, a={a}, qs={qs}, bs={bs}, N={N:8d} | u={uncov:7d} (Bell={bm:7d}, +ex={excess:5d}) | u/N={float(density):.6f}")

    # 3. Positive control: exclusive Fang family (k = 4 < p = 5, a = 2)
    print("\n[Positive control: exclusive family 5^2 * 7 * 11 * 13]")
    ctrl_primes, ctrl_exps = [5, 7, 11, 13], [2, 1, 1, 1]
    ctrl_assigns = build_exclusive_fang(ctrl_primes, ctrl_exps)
    N_ctrl = check_divisor_bijection(ctrl_primes, ctrl_exps, ctrl_assigns)
    uncov_ctrl = literal_uncovered_count(N_ctrl, ctrl_assigns)
    bell_ctrl = bell_value(list(zip(ctrl_primes, ctrl_exps)))
    check(uncov_ctrl == bell_ctrl, f"Positive control failed: {uncov_ctrl} != {bell_ctrl}")
    print(f"  PASS positive control: N={N_ctrl}, direct={uncov_ctrl} == Bell(N)={bell_ctrl} (excess 0)")

    # 4. Negative control 1: dropping bonus digit k+1 on {p, q_{p-1}, q_p} causes extra collision
    print("\n[Negative control 1: tampering bonus digit on {3, 7, 11} in 3*5*7*11]")
    p, qs, bs = 3, [5, 7, 11], [1, 1, 1]
    primes, exps, assigns_bad = build_theorem_A_words(p, qs, bs, tamper="drop_bonus")
    N_bad = check_divisor_bijection(primes, exps, assigns_bad)
    uncov_bad = literal_uncovered_count(N_bad, assigns_bad)
    check(uncov_bad > 300, f"Negative control 1 should strictly exceed 300, got {uncov_bad}")
    print(f"  PASS negative control 1 (rejected as expected): tampered u({N_bad})={uncov_bad} > optimal 300")

    # 5. Negative control 2: sharing digit 1 between {5, 11} and {5, 19} (unsorted primes) instead of {5, 17} and {5, 19}
    print("\n[Negative control 2: wrong shared prime pair (11, 19) in 5*7*11*13*17*19]")
    p, qs_opt, qs_swap, bs = 5, [7, 11, 13, 17, 19], [7, 17, 13, 11, 19], [1, 1, 1, 1, 1]
    primes_s, exps_s, assigns_swap = build_theorem_A_words(p, qs_swap, bs)
    N_swap = check_divisor_bijection(primes_s, exps_s, assigns_swap)
    uncov_swap = literal_uncovered_count(N_swap, assigns_swap)
    bm_5 = bell_value(list(zip([p] + qs_opt, [1] + bs)))
    opt_5 = bm_5 + bell_value([(7, 1), (11, 1), (13, 1)])
    pred_swap = bm_5 + bell_value([(7, 1), (13, 1), (17, 1)])
    check(uncov_swap == pred_swap and uncov_swap > opt_5,
          f"Negative control 2 unexpected: got {uncov_swap}, expected {pred_swap} > {opt_5}")
    print(f"  PASS negative control 2 (rejected as expected): swapped pair (11,19) gives {uncov_swap} == Bell + Bell(7*13*17) > optimal {opt_5}")

    elapsed = time.time() - t0
    print(f"\nALL PROGRAM 1 CHECKS PASSED in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
