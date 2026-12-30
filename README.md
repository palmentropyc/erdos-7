# Erdős Problem #7 (Partial Result): Exact Covering Deficits at Both Boundaries of Exclusivity

This package proves by hand exact closed-form formulas for $u(N)$ (OEIS A399152, the minimum number of residues mod $N$ left uncovered by one congruence class per divisor $d > 1$ of $N$) across both minimal non-exclusive boundary families of Fang's exclusivity criterion:
- **Theorem A (width boundary):** $u(p \prod_{j=1}^p q_j^{b_j}) = \operatorname{Bell}(N) + \operatorname{Bell}(\prod_{j=1}^{p-2} q_j^{b_j}) S(q_{p-1}, b_{p-1}) S(q_p, b_p)$ for every prime $p \ge 3$, $p < q_1 < \dots < q_p$, and $b_j \ge 1$.
- **Theorem B (height boundary):** $u(p^a \prod_{j=1}^{p-1} q_j^{b_j}) = \operatorname{Bell}(N) + p^{a-1} \operatorname{Bell}(\prod_{j=1}^{p-3} q_j^{b_j}) S(q_{p-2}, b_{p-2}) S(q_{p-1}, b_{p-1})$ for every prime $p \ge 5$, $a \ge 2$, $p < q_1 < \dots < q_{p-1}$, and $b_j \ge 1$ (establishing a sharp dichotomy against $p = 3$, where depth-2 collisions occur at $a \ge 3$).
- **Corollaries 1–2:** Sharp uniform density $u(3 q^b r^c s^d)/(3 q^b r^c s^d) > 3/16$ (asymptotically tight at $(5, 7, 11)$), plus $u(N)/N > 3/16$ throughout Theorem A and $u(N)/N > 1/6$ throughout Theorem B.

The unrestricted Erdős–Selfridge odd covering conjecture (Erdős Problem #7) remains **open**.

## Files and Reproduction

- `PROOF.md`: complete self-contained mathematical proof.
- `body.md`: concise submission summary.
- `verify_constructions_crt.py` and `verify_independent_graph_and_lemmas.py`: two independent pure-Python 3 verification suites with positive and negative controls.
- Run `sh run_all.sh` (requires only standard-library `python3`; takes about 10 seconds on a laptop, longer on a busy machine, and writes logs to `logs/`).

## Use of AI

This note, its proofs, and its verification scripts were written by Google Gemini in Antigravity at Daniel Seijo's request. Every computational check and exact rational audit was run and verified with the included Python scripts (`sh run_all.sh`), and the work has not been reviewed by a human mathematician. Corrections requested by the Erdős Problem a Day review were made on 30 December 2026 with Claude Opus 5.6.
