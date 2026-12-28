# Working Notes and Prior-Art Audit Log (Erdős Problem #7)

## 1. Selection Context Across Target List

Initial screening was run on the four target problems in order:
- **Problem #470 ($10, weird numbers):** `mm.py 470` open for partials (5 counted, 1 set aside). Prior-art search found part (ii) unconditionally proved in Lean 4 on 2026-12-26 (`Hiphex/erdos-470-ii`, also `zenodo.25440101`), and part (i) heavily covered by 274 runs in `AndrewRegnier/erdos-470`, `Javilop/erdos-470-odd-weird` (`jxes3n`), `Adi-Baba/470`, Kawane (`mmuvsg`/`csw73f`), Tušar (`zenodo.25050351`), Yi Yu, Nawaf, Bhaskar, David Balsa (`vfs4u3`/`lyls7l`), and 4,317 files in `lefttosolve2/open-math-agents`. Skipped as saturated.
- **Problem #1052 ($10, unitary perfect numbers):** `mm.py 1052` open for partials (2 counted, 1 set aside). Prior-art search found `Epiqplayz/erdos-1052-unitary-perfect-obstructions` (`zenodo.24767217`: box to $10^{16}$, $\omega \ge 14$, 19 fixed-$v_2$ closures, $3 \nmid n$ and $\gcd(n,15)=1$ bounds, Goto sharpening, impossibility barriers), `nakanoh/erdos-1052-unitary-perfect-bounds` (2026-12-28 Lean bounds for $3 \nmid n$), `lluiseriksson` (squareful odd part), Hargrave (`zenodo.24734755`, nearly squarefree), Yi Yu (squarefree), `DanielP-clario` (`5e7x5f`), `rolottr` (`pbj6tx`), and 6,156 files in `lefttosolve2/open-math-agents`. Skipped in favor of a cleaner, genuinely new all-$n$ hand-proved theorem.
- **Problem #7 ($25, odd covering systems):** `mm.py 7` open for partials (5 counted, 2 set aside); `status.py 7` open (`claim: none`). Clear, wide-open all-prime boundary gap right past Fang's exclusivity criterion (`hexagon:2611.01337v1` / `aiXiv:2611.03542`, Theorem 2), extending Bendkule's $u(3 q r s)$ and complementing the $p = 3$ height family $u(3^a q^b r^c)$. Selected and completed.
- *(Note: Problem #50 was also checked during screening; its recent submissions `igke05`, `daa4ll`, `nzz3e8`, `nup4rk`, `chd8y6` cover finite-cell criteria, tube decay, Hausdorff dimension 1 of $D^+ f = \infty$, and pointwise affine remainder $200/113$. Not pursued once Problem #7 yielded Theorems A and B.)*

## 2. Prior-Art Searches on Erdős Problem #7

### 2.1 Existing Submissions in `COUNTED.md` (all 7 read via `ops/rev.py`)
- `pvkba6` (2026-12-22, thealex9817, VERIFIED): distinct odd moduli $\le 17$ cannot cover $\mathbb{Z}$.
- `sbyabr` (2026-12-24, David Balsa, VERIFIED): exact $u(M)$ for odd $M \in [413, 801]$ and squarefree $u(pqr)$.
- `q711e3` (2026-12-27, David Balsa, VERIFIED): exact $u(M)$ for odd $M \in [803, 1201]$.
- `68d0nk` (2026-12-27, David Balsa, VERIFIED): exact $u(M)$ for odd $M \in [1203, 1601]$.
- `zuq76p` (2026-12-27, Juan Beltran, VERIFIED): exact formula for $u(9 q^2 r)$ and exact table for odd $M \le 30001$ (`Mandrilsquad1441/erdos-resultados/erdos7/datos/salida_E_3_30001.txt`).
- `bg8z8f` (2026-12-27, Iban Ameztoy, VERIFIED): Lean 4 proof of exact formula for $u(3^a q^b r^c)$ for $a \ge 3$, $b, c \ge 1$, $q, r \ge 5$.
- `jcg6ha` (2026-12-28, Nicolas Fernando Martini, VERIFIED; `rolottr/erdos-7-odd-covering-a399152`): Lean 4 proof of exact formula for $u(3^a q^b r^c)$ for all $a, b, c \ge 1$ and $u(M) > 53M/432$.

### 2.2 Section 1 Searches on #7
- `erdosproblemaday.com/report/7`: SKIPPED (July 2026 run).
- `erdosproblemaday.com/problem/7` and `FormalConjectures/ErdosProblems/7.lean`: open (`StrictCoveringSystem ℤ`, odd moduli $> 1$, linked to OEIS A399152).
- `ops/ghtree.py 7`: hits in `grandchallenge/MATH-PROGRAMME`, `lefttosolve2/open-math-agents` (20 files), `rjwalters/lean-genius` (`Erdos7Problem.lean`).
- `ops/ghprior.sh 7`: `EidonLabsInc/proof-lab` ($\operatorname{lcm} > 10^4$), `Svyable/erdos7`, `vibemathing/problem-erdosproblems-7`.
- `ops/hexagrep.py 'covering system' 'odd covering'`: 1 match (`2612.01061`, Chucheng Xiang, BBMST union-bound barrier).
- `ops/hexagrep.py 'A399152' 'uncovered' 'deficit' 'Fang' '2611\.01337'`: 0 matches in local index.
- `grep -iE 'covering' ops/nistal.txt`: 0 relevant matches (only quantum erasure channel).
- `ops/prior.py 'Erdős Problem 7' 'odd covering system' 'odd covering systems'`: DataCite hits include Idan Hackmon (`zenodo.25721676`, Dec 28, "Three structural necessary conditions for odd distinct covering systems"), Scott Leibrand (`zenodo.25694056`, Dec 27, consecutive integers covered), Bendkule (`zenodo.25685449`). None proves Theorem A or Theorem B.
- `ops/prior.py 'A399152' 'minimum uncovered residues' 'odd covering deficit'`: Bendkule (`zenodo.25102078` / `figshare.35306311`), Filip Majchrzak (`zenodo.25482894`, periods $45 \cdot 2^n$).
- Direct inspection of opened primary preprints & repos:
  - Chengyi Fang (`hexagon:2611.01337v1` / `aiXiv:2611.03542`, PDF opened): Theorem 1 gives $u(3^a q r)$; Theorem 2 gives the exact exclusivity criterion ($p_i \ge k$ with $a_i = 1$ at equality).
  - Shlok Bendkule (`aiXiv:2612.03873`, abstract opened; `zenodo.25102078`, `zenodo.25701683` checked): Theorem 2.1 gives squarefree $u(3 q r s) = \operatorname{Bell}(3 q r s) + (q - 1)$.
  - Tessera (`Tessera868/five-prime-odd-covering-deficits`, `PROOF.md` opened): gives squarefree $u(3 p_1 p_2 p_3 p_4)$ for $17 \le p_1 < p_2 < p_3 < p_4$.
  - `teorth/erdosproblems#797`: exact table of A399152 up to $M = 9007$.
  - `La5u/odd-covering-systems` ($7 \mid Q$), `IEadCa1/erdos-7` ($v_3 \le 2, v_5 \le 1$ bounds).

### 2.3 Section 4 Searches (with Exact Object Names and Author Surnames)
- `gh search repos` (staggered 7s):
  - `'A399152'`: `rolottr/erdos-7-odd-covering-a399152`, `davidbp87-droid/erdos-7-odd-covering-u-1201`, `davidbp87-droid/erdos-7-odd-covering-u-1601`.
  - `'odd covering'`: `Stroudmj00/odd-coverings-315`, `Stroudmj00/squarefree-odd-coverings`, `La5u/odd-covering-systems`, `Tessera868/five-prime-odd-covering-deficits`, `Joz739/odd-covering-systems-28-moduli`, `255541002AsimGokalp/erdos7-odd-covering-lean`, `rolottr/erdos-7-odd-covering-a399152`, `davidbp87-droid/erdos-7-*`, `MikeTheWiTness/odd-covering-systems`, `gwr0-0/squarefree-covering-multiplicity`.
  - `'covering deficit'`: `Tessera868/five-prime-odd-covering-deficits` (only math hit).
  - `'Fang covering'`, `'Bendkule covering'`, `'Shearer covering'`, `'McNew Setty'`, `'Bell uncovered'`, `'exclusive residue'`, `'uncovered residues'`: 0 relevant repos.
- `gh api -X GET search/issues` (staggered 7s):
  - `'A399152'`: `teorth/erdosproblems#797`, `#572`, `#577`.
  - `'odd covering deficit'`: `Okidoki9903/unsolved-science#3611` (formalizes three-prime squarefree $u(pqr)$ and counts optimizers), `epsilon-lain/goldcheck#1` (open), `1337isnot1337/solved-conjectures#65` (open, handoff released 2026-12-11).
  - `'exclusive residue'`: 0 math hits.
  - `'repo:1337isnot1337/solved-conjectures covering'`: `#65` (open), none on A399152 boundary formulas.
- Branches checked on all related repos: `rolottr/erdos-7-odd-covering-a399152` (`main`), `Tessera868/five-prime-odd-covering-deficits` (`main`), `Mandrilsquad1441/erdos-resultados` (`main`), `La5u/odd-covering-systems` (`main`), `Stroudmj00/odd-coverings-315` (`main`), `F1Justin/MathLab` (checked all branches and releases; `exact-cover-completion-v1.0.1` is about Korec / Lam–Leung disjoint exact covers, not $u(N)$).
- `ops/dcs.py`:
  - `creators.name:Fang AND titles.title:"covering"` (27 total; relevant: `zenodo.25118701` small moduli/multiplicities, `zenodo.25057271` $\operatorname{lcm} > 10^{15}$, `zenodo.24990628` = `hexagon:2611.01337v1`).
  - `creators.name:Bendkule` (68 total; `zenodo.25701683` Dec 28 checked, no new #7 boundary formula beyond $3qrs$).
  - `creators.name:McNew AND titles.title:"covering"` (2 total; `arxiv.2507.23041`).
  - `descriptions.description:"exclusive residue"` (7 total; no overlap).
  - `descriptions.description:"399152"` (3 total; `zenodo.25482894`, `figshare.35306311`, `zenodo.25102078`).
  - `descriptions.description:"Bell" AND descriptions.description:"uncovered"` (140 total; no overlap).

Conclusion of prior-art audit: No prior paper, preprint, repository, branch, issue, or submission establishes Theorem A (beyond the $p = 3$, $b_1 = b_2 = b_3 = 1$ slice $u(3qrs)$ of Bendkule) or Theorem B (for any $p \ge 5$).

## 3. Failed Attempts, Pitfalls Caught, and Refinements

1. **Initial naive distinct-label threshold ($p_1 > 2^{k-1}$) vs. Fang's cycle threshold ($p_1 \ge k$):** Early exploration rediscovered the $p_1 > 2^{k-1}$ distinct-label regime before opening Fang's PDF (`hexagon:2611.01337v1`). Reading Fang's Theorem 2 immediately revealed the sharp cycle threshold $p_1 \ge k$ (with $a_1 = 1$ at equality), directing us directly to the two genuinely open non-exclusive boundary families just past Fang's threshold.
2. **Height-2 phase transition in $3^2 q^b r^c s^d$:** Inspecting Beltran's table for $3^2 \cdot 5^2 \cdot 7 \cdot 11 = 17325$ showed $u(17325) - \operatorname{Bell}(17325) = 398$ (whereas naive extension of the $9 q r s$ formula gave $400$) because $3 \cdot 11$ moves onto the pure-$9$ branch when $X_5 = 6/25$ is large. This shows $3^a q^b r^c s^d$ ($a \ge 2$) has a genuine exponent-dependent phase transition, whereas both Theorem A ($k = p + 1, a = 1$) and Theorem B ($k = p, p \ge 5, a \ge 2$) are completely uniform across all primes and all exponents.
3. **High-multiplicity leaves in Theorem B:** On a $p$-adic leaf $x \in \mathbb{Z}/p^a\mathbb{Z}$ with $P(x) = 0$, the active multiset $\mathcal{A}(x)$ can have multiplicity up to $a$, causing $Z(\mathcal{D}_0 \sqcup \mathcal{A}(x)) \le 0$ for large $a$. Naive dropping of duplicate classes fails because $H(\mathcal{D}_0 \setminus N[m])$ can exceed $Z(\mathcal{D}_0 \setminus N[m])$. This was resolved cleanly by the **Stopped Shearer Excess Lemma** (Lemma 4.4(2)): ordering $\mathcal{B}$ first and stopping at the first index $t$ where an induced subgraph of $G_t$ becomes non-positive forces $Z(G_t) \le 0 \le H(G_r)$ via Shearer ratio monotonicity, preserving $\delta(x) \ge E(\mathcal{B}) \ge 0$ for arbitrary multiplicity $a$.
4. **BFPS inductive invariant audit:** An initial draft of Lemma 4.1 bounded $Z(H_0 \setminus N(v))/Z(H_0)$ by $\varphi(N(v))$, which gives the weaker classical LLL condition $w(v)(1+\mu_v)\varphi(N(v)) \le \mu_v$ (failing at $p = 5$). Auditing on a single edge $G = \{v_1, v_2\}$ recovered the exact tight inductive invariant $Z(H \setminus \{v\})/Z(H) \le \varphi(B \cup \{v\})/\varphi(B)$ for all $B \subseteq V \setminus H$, proving the sharp BFPS condition $w(v)\varphi(N_G[v]) \le \mu_v$ in 12 self-contained lines.
5. **Unused-digits count in Lemma 4.5(3):** Caught an off-by-one between $|R| + 1$ (terminal digits only) and $|R| + 2$ (terminal digits plus the single escape digit needed for prime powers $b_j \ge 2$). Re-verified all three applications in Theorems A and B with the exact count $|R| + 2$; all inequalities still hold with wide margins ($q_{p-1} \ge p + 3$ in Theorem A; $q_{p-2} \ge 4p - 7 > 2p$ in Theorem B).
6. **Verification script controls:** Caught two bugs in initial test-case setups (a tamper test placing bonus digit $7$ mod $7$, and an adversarial multiset giving $Z = 0$ instead of $Z < 0$); fixed both and confirmed clean pass in 6.3s.

## 4. Doubts and Weakest Points

- **Human review:** Neither the proofs nor the scripts have been reviewed by a human mathematician or formalized in a proof assistant (e.g., Lean 4).
- **Strongest load-bearing steps to scrutinize first:**
  1. The induction in Lemma 4.1 (BFPS positivity) and the stopping step in Lemma 4.4(2) (Stopped Shearer Excess Lemma, especially verifying that $S_2 = (G_{t-1} \cap N(m_t)) \setminus H'$ can be deleted before telescoping $S_1 = H' \cap N(m_t)$ using ratio monotonicity inside $G_{t-1}$).
  2. The pairwise collision case-split in Section 6.2 (Theorem B upper bound, verifying that no $(S, i = 1)$ word and $(S', i' \ge 2)$ word collide on branch `2` or elsewhere).
- **Scope:** Qualitative non-existence ($u(N) > 0$) for the moduli of Theorems A and B is already known from BFF (1987) and Hough–Nielsen (2019); the contribution is the exact evaluation of $u(N)$ (OEIS A399152), the sharp $p = 3$ vs. $p \ge 5$ structural dichotomy, the sharp $3/16$ density bound for $3 q^b r^c s^d$, and the stopped-Shearer + simplex-collapse technique.
