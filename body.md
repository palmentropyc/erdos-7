## Statement

Erdős Problem #7 (the Erdős–Selfridge odd covering problem) asks whether there exists a finite covering system of $\mathbb{Z}$ with pairwise distinct odd moduli $> 1$. For an integer $N > 1$, let $u(N)$ (OEIS A399152 for odd $N$) be the minimum number of residues in $\mathbb{Z}/N\mathbb{Z}$ left uncovered when one congruence class mod $d$ is chosen for every divisor $d > 1$ of $N$. An odd distinct covering system exists iff $u(N) = 0$ for some odd $N > 1$.

Write $S(q, b) = (q^b - 1)/(q - 1)$, $X(q, b) = S(q, b)/q^b$, and for $M = \prod_{i=1}^k p_i^{e_i}$ put $\operatorname{Bell}(M) = M \sum_{I \subseteq [k]} B_{|I|} \prod_{i \in I} X(p_i, e_i)$ (with $\operatorname{Bell}(1) = 1$), where $B_h = \sum_{\pi \in \Pi(h)} (-1)^{|\pi|}$ is the signed Bell number ($\sum_{h \ge 0} B_h z^h/h! = \exp(1 - e^z)$).

## Known

- Qualitative non-existence ($u(N) > 0$) holds for odd $N$ with $\omega(N) \le 5$ (Berger–Felzenbaum–Fraenkel 1987), $3 \nmid N$ (Hough–Nielsen 2019), and squarefree odd $N$ (Balister–Bollobás–Morris–Sahasrabudhe–Tiba 2022).
- Exact $u(N)$: Chengyi Fang (Hexagon 2611.01337v1 / aiXiv:2611.03542, Thm. 2) proved that all non-coprime classes can be separated iff $p_1 \ge k$ with $a_1 = 1$ at equality ($N = \prod_{i=1}^k p_i^{a_i}$, $p_1 < \dots < p_k$), in which case $u(N) = \operatorname{Bell}(N)$ (building on Shearer 1985 and McNew–Setty 2026).
- Beyond exclusivity, exact formulas were known for $3^a q^b r^c$ ($D_1 = 0, D_2 = 3, D_a = 4 \cdot 3^{a-2}$ for $a \ge 3$; Fang v1 2026, Beltran `zuq76p`, Ameztoy `bg8z8f`, Martini `jcg6ha`), squarefree $3 q r s$ and $3 p_1 p_2 p_3 p_4$ (Fang v2 `zenodo.24990628`, Bendkule `aiXiv:2612.03873`, Tessera 2026), and $3^h q^b r^c s^d$ with $25 \nmid N$ (Majchrzak `zenodo.25707236`, 28 Dec 2026).

## Result

We prove by hand exact closed-form formulas for $u(N)$ across **both** minimal non-exclusive boundary families of Fang's criterion, for all primes $p$ and all prime-power exponents:

1. **Theorem A (Width boundary, $k = p + 1, a = 1$).** For every prime $p \ge 3$, distinct primes $p < q_1 < \dots < q_p$, and $b_1, \dots, b_p \ge 1$, with $N = p \prod_{j=1}^p q_j^{b_j}$,
   $$u(N) = \operatorname{Bell}(N) + \operatorname{Bell}\!\left(\prod_{j=1}^{p-2} q_j^{b_j}\right) S(q_{p-1}, b_{p-1}) S(q_p, b_p).$$
   At $p = 3$, this removes Majchrzak's $25 \nmid N$ restriction at $h = 1$ (giving $u(3 q^b r^c s^d) = \operatorname{Bell}(3 q^b r^c s^d) + (q^b - S(q, b)) S(r, c) S(s, d)$ for all $b, c, d \ge 1$), and for all primes $p \ge 5$ the entire width-boundary family is new.

2. **Theorem B (Height boundary, $k = p, a \ge 2$).** For every prime $p \ge 5$, distinct primes $p < q_1 < \dots < q_{p-1}$, $a \ge 2$, and $b_1, \dots, b_{p-1} \ge 1$, with $N = p^a \prod_{j=1}^{p-1} q_j^{b_j}$,
   $$u(N) = \operatorname{Bell}(N) + p^{a-1} \operatorname{Bell}\!\left(\prod_{j=1}^{p-3} q_j^{b_j}\right) S(q_{p-2}, b_{p-2}) S(q_{p-1}, b_{p-1}).$$
   Together with the $p = 3$ result ($D_a = 4 \cdot 3^{a-2}$ for $a \ge 3$), this establishes a sharp dichotomy: $p = 3$ is the unique prime with depth-2 collisions at the height boundary, whereas for every $p \ge 5$ and all $a \ge 2$, the exact excess freezes at a single depth-1 factor $p^{a-1}$.

3. **Corollaries 1 & 2 (Uniform density bounds).** For $p = 3$ in Theorem A, $u(3 q^b r^c s^d)/(3 q^b r^c s^d) > 3/16$ for all $5 \le q < r < s$ and $b, c, d \ge 1$, asymptotically sharp as $b, c, d \to \infty$ at $(5, 7, 11)$. Universally, $u(N)/N > 3/16$ throughout Theorem A ($p \ge 3$) and $u(N)/N > 1/6$ throughout Theorem B ($p \ge 5$).

## Method

All results are proved by hand in `PROOF.md`:
- **Positivity of $\mathcal{D}_0 \sqcup \mathcal{D}_0$:** Self-contained proof of the BFPS cluster-expansion criterion, applied directly at $p = 3$ ($\min Z = 17/120$), via explicit rationals at $p = 5$, and via $q_j \ge p + 3j - 1$ plus cubic telescoping $\prod_{j=1}^p (p+3j-5)/(p+3j-6) < ((4p-4)/(p-4))^{1/3} \le 2$ for all $p \ge 7$.
- **Stopped Shearer Excess Lemma:** Handles arbitrary high-multiplicity multisets $\mathcal{A}(x)$ on a $p$-adic leaf (even when $Z(\mathcal{D}_0 \sqcup \mathcal{A}(x)) \le 0$) by stopping vertex insertion at the first non-positive subgraph and applying Shearer ratio monotonicity, giving $\delta(x) \ge E(\mathcal{B}) \ge 0$ for every simple $\mathcal{B} \subseteq \mathcal{A}(x)$.
- **Multilinear simplex collapse & Bell swap identity:** Collapses arbitrary prime-power exponent splits to single-slice vertices; pigeonhole, $X_a \beta(R \cup \{b\}) - X_b \beta(R \cup \{a\}) = (X_a - X_b)\beta(R)$, and an unused-digits bound yield sharp lower bounds.
- **Matching constructions:** Explicit CRT $p$-adic / $q_m$-adic cycle-and-bonus-digit assignments with only $\{p q_r^e, p q_{r+1}^f\}$ colliding.

## How to check

Run `sh run_all.sh` (pure Python 3 stdlib, ~6s). Two independent scripts verify the constructions, lemmas, and controls:
- `verify_constructions_crt.py`: literal mod-$N$ CRT bitset scan up to $N = 7,232,225$, exclusive positive control, and two negative tamper controls.
- `verify_independent_graph_and_lemmas.py`: independent congruence-collision audit up to $N > 7.7 \times 10^{13}$ ($p = 7$), exhaustive branch-and-bound minimizer on small moduli (including sharpness control $u(945) = 191 \ne 188$), and exact `Fraction` lemma audits.

## What is not ours

The Shearer/Bell framework, BFPS criterion, Fang's exclusivity theorem (v1) and squarefree $3 q r s$/$3 p_1 p_2 p_3 p_4$ formulas (v2), the $3^a q^b r^c$ family, Bendkule's $3 q r s$ slice, Majchrzak's $3^h q^b r^c s^d$ ($25 \nmid N$), and qualitative positivity $u(N) > 0$ (BFF 1987; Hough–Nielsen 2019) are prior work.

## Status

Partial result on Erdős Problem #7 (exact A399152 formulas on two all-prime, all-exponent boundary families). Erdős Problem #7 remains **open**.
