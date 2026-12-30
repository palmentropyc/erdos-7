# Exact Covering Deficits at Both Boundaries of Exclusivity (Erdős Problem #7 / OEIS A399152)

## 1. Statement and Notation

**Erdős Problem #7** (the Erdős–Selfridge odd covering problem; [Formal Conjectures `7.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/7.lean), [Erdős Problem a Day #7](https://erdosproblemaday.com/problem/7)) asks whether there exists a finite covering system of $\mathbb{Z}$ whose moduli are pairwise distinct odd integers greater than $1$.

For any integer $N > 1$, let $\mathcal{D}(N) := \{d \mid N : d > 1\}$ be the set of non-unit divisors of $N$. For an assignment $\mathcal{C} = \{C_d : d \in \mathcal{D}(N)\}$ choosing one congruence class $C_d = \{x \in \mathbb{Z} : x \equiv r_d \pmod d\}$ per divisor $d \in \mathcal{D}(N)$, let
$$H(\mathcal{C}) := \frac{1}{N}\,\Big|\,(\mathbb{Z}/N\mathbb{Z}) \setminus \bigcup_{d \in \mathcal{D}(N)} C_d\,\Big|$$
be the uncovered density, and define the **minimum uncovered residue count** (OEIS A399152 for odd $N$) by
$$u(N) := \min_{\mathcal{C}} \big(N \cdot H(\mathcal{C})\big).$$
Since adjoining unused divisors of $N$ cannot increase the uncovered set, an odd distinct covering system exists if and only if $u(N) = 0$ for some odd $N > 1$.

For a prime $q$ and integer $b \ge 1$, put
$$S(q, b) := \frac{q^b - 1}{q - 1} = \sum_{e=0}^{b-1} q^e, \qquad X(q, b) := \frac{S(q, b)}{q^b} = \sum_{e=1}^{b} q^{-e}.$$
For $h \ge 0$, let $B_h := \sum_{\pi \in \Pi(h)} (-1)^{|\pi|}$ denote the signed Bell number (the number of even-block minus odd-block set partitions of $[h]$, with $B_0 = 1, B_1 = -1, B_2 = 0, B_3 = 1, B_4 = 1, B_5 = -2, \dots$ and exponential generating function $\sum_{h \ge 0} B_h z^h / h! = \exp(1 - e^z)$). For any integer $M = \prod_{i=1}^k p_i^{e_i}$ with distinct primes $p_1, \dots, p_k$ and exponents $e_i \ge 1$ (and with $M = 1$ giving $\beta(1) = \operatorname{Bell}(1) = 1$), define the **signed independence-polynomial density** and **Bell count** by
$$\beta(M) := \sum_{I \subseteq [k]} B_{|I|} \prod_{i \in I} X(p_i, e_i), \qquad \operatorname{Bell}(M) := M \cdot \beta(M).$$
Equivalently, if $G(M)$ is the non-coprime graph on $\mathcal{D}(M)$ (joining $d_1, d_2$ iff $\gcd(d_1, d_2) > 1$) with vertex weights $w(d) = 1/d$, then $\beta(M) = Z(G(M))$, where for any finite weighted graph $(G, w)$ we write
$$Z(G) := \sum_{\substack{I \subseteq V(G) \\ I \text{ independent in } G}} (-1)^{|I|} \prod_{v \in I} w(v).$$
Indeed, an independent set $I \subseteq \mathcal{D}(M)$ consists of pairwise coprime divisors, so the prime supports of its elements partition their union $S \subseteq [k]$ into $|I|$ nonempty blocks, and summing $\prod_{d \in I} d^{-1}$ over all exponent choices on each prime $p_i$ ($i \in S$) yields $\prod_{i \in S} X(p_i, e_i)$.

---

## 2. What Was Known

*Classical background (qualitative non-existence, cited via the opened sources below).* Classical structural obstructions show that no odd distinct covering system can have fewer than $6$ distinct prime factors in its lcm (Berger–Felzenbaum–Fraenkel 1987), that its lcm must be divisible by $3$ (Hough–Nielsen 2019), and that it cannot consist solely of squarefree odd moduli (Balister–Bollobás–Morris–Sahasrabudhe–Tiba 2022). These results establish $u(N) > 0$ qualitatively on their domains rather than evaluating $u(N)$ exactly.

*Exact evaluations of $u(N)$ (opened primary sources).*
1. **Exclusivity criterion.** Extending Shearer's ratio bound (1985) and the complementary Bell expression of McNew–Setty (2026), Chengyi Fang ([Hexagon `2611.01337v1`](https://hexagonmath.org/pdf/2611.01337v1) / [aiXiv `2611.03542`](https://aixiv.online/abs/2611.03542), Theorem 2) proved that for $N = \prod_{i=1}^k p_i^{a_i}$ ($p_1 < \dots < p_k$, $a_i \ge 1$), there exists an *exclusive* assignment (making all non-coprime classes disjoint) if and only if $p_1 \ge k$, with $a_1 = 1$ whenever $p_1 = k$; in this entire exclusive range, $u(N) = \operatorname{Bell}(N)$.
2. **Height boundary at $p = 3$ ($k = 3, p_1 = 3, a \ge 2$).** Fang ([Hexagon `2611.01337v1`](https://hexagonmath.org/pdf/2611.01337v1), Theorem 1) determined $u(3^a q r) = \operatorname{Bell}(3^a q r) + D_a$ for all $a \ge 1$ and distinct primes $q, r \ge 5$, where $D_1 = 0$, $D_2 = 3$, and $D_a = 4 \cdot 3^{a-2}$ for $a \ge 3$. Juan Beltran ([EPAD `zuq76p`](https://erdosproblemaday.com/submission/zuq76p)) proved the slice $u(9 q^2 r)$ and computed exact tables up to $N \le 30001$ (extending [teorth/erdosproblems#797](https://github.com/teorth/erdosproblems/issues/797)). Iban Ameztoy ([EPAD `bg8z8f`](https://erdosproblemaday.com/submission/bg8z8f), $a \ge 3$) and Nicolas Fernando Martini ([EPAD `jcg6ha`](https://erdosproblemaday.com/submission/jcg6ha), [rolottr/erdos-7-odd-covering-a399152](https://github.com/rolottr/erdos-7-odd-covering-a399152), all $a \ge 1$) proved in Lean 4 that $u(3^a q^b r^c) = \operatorname{Bell}(3^a q^b r^c) + D_a S(q, b) S(r, c)$ for all $a, b, c \ge 1$ and $q, r \ge 5$, with sharp uniform density bound $u(N)/N > 53/432$.
3. **Width boundary at $p = 3$, squarefree and $25 \nmid N$ cases.** Chengyi Fang v2 ([Zenodo `24990628`](https://doi.org/10.5281/zenodo.24990628), 9 Dec 2026, Theorems 3–4) proved squarefree $u(3 q r s) = \operatorname{Bell}(3 q r s) + (q - 1)$ and squarefree $u(3 p_1 p_2 p_3 p_4)$ for all $5 \le p_1 < p_2 < p_3 < p_4$. Shlok Bendkule ([aiXiv `2612.03873`](https://aixiv.online/abs/2612.03873), Theorem 2.1) independently proved squarefree $u(3 q r s) = \operatorname{Bell}(3 q r s) + (q - 1)$, and Tessera ([Tessera868/five-prime-odd-covering-deficits](https://github.com/Tessera868/five-prime-odd-covering-deficits)) determined squarefree $u(3 p_1 p_2 p_3 p_4)$ for $p_1 \ge 17$. On 28 Dec 2026, Filip Majchrzak ([Zenodo `25707236`](https://doi.org/10.5281/zenodo.25707236)) proved $u(3^h q^b r^c s^d)$ for all $h \ge 1$ under the restriction $25 \nmid N$ (which overlaps Theorem A at $p = 3$ when $25 \nmid N$, while leaving open $25 \mid N$ and all $p \ge 5$).

Just beyond Fang's exclusivity threshold ($p_1 \ge k$, with $a_1 = 1$ if $p_1 = k$), there are exactly two minimal non-exclusive boundary families for arbitrary prime $p$:
- **Width boundary ($k = p + 1$, $a_1 = 1$):** $N = p \prod_{j=1}^p q_j^{b_j}$ ($p \ge 3$, $p < q_1 < \dots < q_p$, $b_j \ge 1$).
- **Height boundary ($k = p$, $a_1 \ge 2$):** $N = p^a \prod_{j=1}^{p-1} q_j^{b_j}$ ($p \ge 3$, $a \ge 2$, $p < q_1 < \dots < q_{p-1}$, $b_j \ge 1$).

---

## 3. Main Results (Proved by Hand)

**Theorem A (Exact Width-Boundary Formula for All Odd Primes $p \ge 3$).**
*Let $p \ge 3$ be a prime, let $p < q_1 < q_2 < \dots < q_p$ be $p$ distinct primes greater than $p$, and let $b_1, \dots, b_p \ge 1$ be arbitrary positive integers. Set $N = p \prod_{j=1}^p q_j^{b_j}$. Then*
$$u(N) = \operatorname{Bell}(N) + \operatorname{Bell}\!\left(\prod_{j=1}^{p-2} q_j^{b_j}\right) S(q_{p-1}, b_{p-1}) S(q_p, b_p).$$
In particular, for $p = 3$ and all distinct primes $5 \le q < r < s$ and all $b, c, d \ge 1$,
$$u(3 q^b r^c s^d) = \operatorname{Bell}(3 q^b r^c s^d) + \big(q^b - S(q, b)\big) S(r, c) S(s, d),$$
removing Majchrzak's $25 \nmid N$ restriction at $h = 1$ (and generalizing Fang v2 / Bendkule's squarefree $u(3 q r s)$ to all prime-power exponents), while for all primes $p \ge 5$ the entire width-boundary family is new.

**Theorem B (Exact Height-Boundary Formula for All Primes $p \ge 5$).**
*Let $p \ge 5$ be a prime, let $p < q_1 < q_2 < \dots < q_{p-1}$ be $p - 1$ distinct primes greater than $p$, and let $a \ge 2$ and $b_1, \dots, b_{p-1} \ge 1$ be arbitrary positive integers. Set $N = p^a \prod_{j=1}^{p-1} q_j^{b_j}$. Then*
$$u(N) = \operatorname{Bell}(N) + p^{a-1} \operatorname{Bell}\!\left(\prod_{j=1}^{p-3} q_j^{b_j}\right) S(q_{p-2}, b_{p-2}) S(q_{p-1}, b_{p-1}).$$

Together with the known $p = 3$ formula $u(3^a q^b r^c) = \operatorname{Bell}(3^a q^b r^c) + D_a S(q, b) S(r, c)$ ($D_2 = 3$, $D_a = 4 \cdot 3^{a-2}$ for $a \ge 3$), Theorem B establishes a **sharp dichotomy at $p = 3$ versus $p \ge 5$**: $p = 3$ is the unique prime exhibiting depth-2 forced collisions at the height boundary of exclusivity, whereas for every prime $p \ge 5$ and every height $a \ge 2$, the exact excess freezes at a single depth-1 collision of factor $p^{a-1}$.

**Corollary 1 (Sharp Uniform Density Bound for $p = 3$ in Theorem A).**
*For all distinct primes $5 \le q < r < s$ and all positive integers $b, c, d \ge 1$,*
$$\frac{u(3 q^b r^c s^d)}{3 q^b r^c s^d} > \frac{3}{16},$$
*and the constant $3/16$ is asymptotically sharp:* $\lim_{b, c, d \to \infty} u(3 \cdot 5^b \cdot 7^c \cdot 11^d) / (3 \cdot 5^b \cdot 7^c \cdot 11^d) = 3/16$.

**Corollary 2 (Universal Positive Density Bounds Across Theorems A and B).**
*Every integer $N$ covered by Theorem A ($p \ge 3$) satisfies $u(N)/N > 3/16$, and every integer $N$ covered by Theorem B ($p \ge 5$) satisfies $u(N)/N > 1/6$.*
*(Note: qualitative non-existence $u(N) > 0$ of strict odd covering systems on these moduli is already implied by Berger–Felzenbaum–Fraenkel 1987 for $p = 3$ and Hough–Nielsen 2019 for $p \ge 5$.)*

---

## 4. Independence-Polynomial Positivity and the Stopped Shearer Excess Lemma

For a finite graph $G = (V, E)$ with positive weights $w : V \to (0, \infty)$, let $N_G(v)$ and $N_G[v] := \{v\} \cup N_G(v)$ denote the open and closed neighborhoods of $v$ in $G$. For any induced subgraph $H \subseteq G$ and $v \in H$, the independence polynomial satisfies the fundamental deletion identity
$$Z(H) = Z(H \setminus \{v\}) - w(v)\, Z(H \setminus N_H[v]). \tag{1}$$

### Lemma 4.1 (Cluster-Expansion Positivity; Bissacot–Fernández–Procacci–Scoppola)
*Let $(G, w)$ be a finite weighted graph with $w(v) > 0$, and suppose there exist real numbers $\mu_v > 0$ ($v \in V$) such that for every $v \in V$,*
$$w(v)\, \varphi(N_G[v]) \le \mu_v, \qquad \text{where } \varphi(A) := \sum_{\substack{I \subseteq A \\ I \text{ independent in } G}} \prod_{u \in I} \mu_u. \tag{2}$$
*Then for every induced subgraph $H \subseteq G$, we have $Z(H) > 0$, and for every $v \in H$ and every subset $B \subseteq V \setminus H$,*
$$\frac{Z(H \setminus \{v\})}{Z(H)} \le \frac{\varphi(B \cup \{v\})}{\varphi(B)}. \tag{3}$$
*In particular (taking $B = \emptyset$), for every $H \subseteq G$ and $v \in H$,*
$$\frac{Z(H \setminus \{v\})}{Z(H)} \le 1 + \mu_v \qquad \text{and} \qquad w(v)\,\frac{Z(H \setminus N_H[v])}{Z(H)} \le \mu_v. \tag{4}$$

*Proof.* We induct on $|H|$. The base case $H = \emptyset$ has $Z(\emptyset) = 1 > 0$ and (3) is vacuous. Let $|H| \ge 1$, fix $v \in H$ and $B \subseteq V \setminus H$, and set $H_0 := H \setminus \{v\}$. By the induction hypothesis, $Z(H_0) > 0$. Enumerate $N_H(v) = \{u_1, \dots, u_m\} \subseteq H_0$, and define $H_j := H_0 \setminus \{u_1, \dots, u_j\}$ for $0 \le j \le m$, so $H_m = H \setminus N_H[v]$. Put
$$B_j := (B \cap N_G(v)) \cup \{v, u_1, \dots, u_{j-1}\} \qquad (1 \le j \le m+1).$$
For each $j \in \{1, \dots, m\}$, we have $u_j \in H_{j-1}$ and $B_j \subseteq V \setminus H_{j-1}$, with $B_j \cup \{u_j\} = B_{j+1}$. Applying (3) inductively to $(H_{j-1}, u_j, B_j)$ and multiplying over $j = 1, \dots, m$ yields
$$\frac{Z(H \setminus N_H[v])}{Z(H_0)} = \prod_{j=1}^m \frac{Z(H_j)}{Z(H_{j-1})} \le \prod_{j=1}^m \frac{\varphi(B_{j+1})}{\varphi(B_j)} = \frac{\varphi(B_{m+1})}{\varphi(B_1)}.$$
Since $B_{m+1} \subseteq N_G[v]$ and every term of $\varphi$ is positive, $\varphi(B_{m+1}) \le \varphi(N_G[v])$. Moreover, $B_1 = (B \cap N_G(v)) \cup \{v\}$ satisfies $\varphi(B_1) = \mu_v + \varphi(B \cap N_G(v))$ because every independent set of $B_1$ containing $v$ must be $\{v\}$ itself. Multiplying by $w(v)$ and using (2),
$$w(v)\,\frac{Z(H \setminus N_H[v])}{Z(H_0)} \le \frac{w(v)\,\varphi(N_G[v])}{\mu_v + \varphi(B \cap N_G(v))} \le \frac{\mu_v}{\mu_v + \varphi(B \cap N_G(v))} < 1.$$
By (1), $Z(H) = Z(H_0)\big(1 - w(v)\,Z(H \setminus N_H[v])/Z(H_0)\big) > 0$, and inverting gives
$$\frac{Z(H_0)}{Z(H)} \le \frac{\mu_v + \varphi(B \cap N_G(v))}{\varphi(B \cap N_G(v))} = 1 + \frac{\mu_v}{\varphi(B \cap N_G(v))}.$$
Finally, split $B = X \sqcup Y$ with $X := B \cap N_G(v)$ and $Y := B \setminus N_G(v)$. Every independent set $I \subseteq B$ splits uniquely as $(I \cap X) \sqcup (I \cap Y)$, so $\varphi(B) \le \varphi(X)\,\varphi(Y)$ and hence $1/\varphi(X) \le \varphi(Y)/\varphi(B)$. On the other hand, $\varphi(B \cup \{v\}) = \varphi(B) + \mu_v \varphi(Y)$, so
$$\frac{Z(H_0)}{Z(H)} \le 1 + \frac{\mu_v}{\varphi(X)} \le 1 + \mu_v \frac{\varphi(Y)}{\varphi(B)} = \frac{\varphi(B \cup \{v\})}{\varphi(B)},$$
establishing (3). For $B = \emptyset$, $\varphi(\{v\})/\varphi(\emptyset) = 1 + \mu_v$, and by (1), $w(v)\,Z(H \setminus N_H[v])/Z(H) = Z(H_0)/Z(H) - 1 \le \mu_v$. $\square$

### Lemma 4.2 (Shearer Ratio Monotonicity and Congruence-Class Lower Bound)
*Let $(G, w)$ be a finite weighted graph such that $Z(H) > 0$ for every induced subgraph $H \subseteq G$.*
1. *(Deletion monotonicity)* *For every $H \subseteq G$ and $v \in H$, $Z(H) < Z(H \setminus \{v\})$.*
2. *(Ratio monotonicity)* *For all $A \subseteq B \subseteq G$ and every $v \in A$,*
$$\frac{Z(B)}{Z(B \setminus \{v\})} \le \frac{Z(A)}{Z(A \setminus \{v\})}. \tag{5}$$
3. *(Shearer lower bound)* *Suppose each vertex $v \in V(G)$ is associated with an event $C_v$ in a probability space $(\Omega, \mu)$ with $\mu(C_v) = w(v)$, such that $C_v$ is independent of the $\sigma$-algebra generated by $\{C_u : u \notin N_G[v]\}$ for every $v \in V(G)$. Writing $H(T) := \mu\big(\bigcap_{v \in T} C_v^c\big)$ for $T \subseteq V(G)$, we have $H(T) \ge Z(T)$ for every $T \subseteq V(G)$.*

*Proof.* (1) Immediate from (1) since $w(v) > 0$ and $Z(H \setminus N_H[v]) > 0$.

(2) We induct on $|B|$. By telescoping over the elements of $B \setminus A$ (which increases the set size up to $|B|$ without exceeding $|B|$), it suffices to treat $B = A \cup \{u\}$ with $u \notin A$. By (1), (5) is equivalent to
$$\frac{Z(B \setminus N_B[v])}{Z(B \setminus \{v\})} \ge \frac{Z(A \setminus N_A[v])}{Z(A \setminus \{v\})}.$$
If $u \in N_G(v)$, then $B \setminus N_B[v] = A \setminus N_A[v]$ while $Z(B \setminus \{v\}) < Z(A \setminus \{v\})$ by (1), so the ratio strictly increases. If $u \notin N_G(v)$, then rearranging the inequality gives
$$\frac{Z((A \setminus N_A[v]) \cup \{u\})}{Z(A \setminus N_A[v])} \ge \frac{Z((A \setminus \{v\}) \cup \{u\})}{Z(A \setminus \{v\})},$$
which is the induction hypothesis applied to the pair $(A \setminus N_A[v]) \cup \{u\} \subseteq (A \setminus \{v\}) \cup \{u\}$ (with larger set of size $|B| - 1 < |B|$) and vertex $u$.

(3) We prove by induction on $|T|$ that for every $T \subseteq V(G)$ and $v \in T$, $H(T)/H(T \setminus \{v\}) \ge Z(T)/Z(T \setminus \{v\}) > 0$ (and hence $H(T) \ge Z(T) > 0$ by telescoping from $H(\emptyset) = Z(\emptyset) = 1$). Put $T' := T \setminus \{v\}$ and $U := T \setminus N_T[v]$. Because $C_v$ is independent of $\{C_u : u \in U\}$,
$$H(T) = H(T') - \mu\!\left(C_v \cap \bigcap_{u \in T'} C_u^c\right) \ge H(T') - \mu\!\left(C_v \cap \bigcap_{u \in U} C_u^c\right) = H(T') - w(v)\,H(U).$$
Telescoping the induction hypothesis along any vertex ordering from $U$ to $T'$ gives $H(T')/H(U) \ge Z(T')/Z(U)$, i.e., $H(U)/H(T') \le Z(U)/Z(T')$. Dividing the previous display by $H(T') > 0$ yields
$$\frac{H(T)}{H(T')} \ge 1 - w(v)\,\frac{H(U)}{H(T')} \ge 1 - w(v)\,\frac{Z(U)}{Z(T')} = \frac{Z(T)}{Z(T')} > 0. \qquad \square$$

### Lemma 4.3 (Positivity of $\mathcal{D}_0 \sqcup \mathcal{D}_0$ for All Primes $p \ge 3$)
*Let $p \ge 3$ be a prime, let $p < q_1 < q_2 < \dots < q_p$ be $p$ distinct primes, let $b_1, \dots, b_p \ge 1$, and put $M := \prod_{j=1}^p q_j^{b_j}$ and $\mathcal{D}_0 := \mathcal{D}(M)$. Let $\mathcal{D}_0 \sqcup \mathcal{D}_0$ be the weighted non-coprime graph formed by two disjoint copies of $\mathcal{D}_0$ (two vertices are adjacent iff their moduli share a prime factor, with weight $w(d) = 1/d$). Then:*
1. *For every induced subgraph $H \subseteq \mathcal{D}_0 \sqcup \mathcal{D}_0$, we have $Z(H) > 0$.*
2. *For $p \ge 5$, the BFPS condition (2) holds on $\mathcal{D}_0 \sqcup \mathcal{D}_0$ with $\mu_d = d^{-1} \prod_{j \in \operatorname{supp}(d)} \lambda_j$, where*
   - *for $p = 5$: $(\lambda_1, \dots, \lambda_5) = (\tfrac{21}{10}, \tfrac{8}{5}, \tfrac{3}{2}, \tfrac{4}{3}, \tfrac{13}{10})$, giving $\prod_{j=1}^5 (1 + \lambda_j X_j) < \tfrac{205}{100}$ and $\prod_{j=1}^4 (1 + \lambda_j X_j) < 2$;*
   - *for $p \ge 7$: $\lambda_j = (1 - 4 X_j)^{-1}$ ($1 \le j \le p$), giving $\prod_{j=1}^p (1 + \lambda_j X_j) < 2$.*

*Proof.* Set $X_j := X(q_j, b_j) < 1/(q_j - 1)$ for $1 \le j \le p$.

**Case $p = 3$.** Here $q_1 \ge 5, q_2 \ge 7, q_3 \ge 11$, so $X_1 < 1/4, X_2 < 1/6, X_3 < 1/10$. For any induced subgraph $H \subseteq \mathcal{D}_0 \sqcup \mathcal{D}_0$, let $w_S := \sum_{d \in H, \operatorname{supp}(d) = S} 1/d$ for each nonempty $S \subseteq \{1, 2, 3\}$. Then $0 \le w_S \le 2 \prod_{i \in S} X_i$, and grouping independent sets by their support partitions gives
$$Z(H) = 1 - (w_1 + w_2 + w_3) + (w_1 w_2 + w_1 w_3 + w_2 w_3) - w_1 w_2 w_3 - w_{12}(1 - w_3) - w_{13}(1 - w_2) - w_{23}(1 - w_1) - w_{123}.$$
Since $w_i \le 2 X_i < 1/2 < 1$, the coefficients of $w_{123}, w_{12}, w_{13}, w_{23}$ are strictly negative, so replacing them by their strict upper bounds $2 \prod_{i \in S} \bar{X}_i$ with $\bar{X} = (1/4, 1/6, 1/10)$ strictly decreases $Z(H)$. After this substitution, the partial derivative with respect to $w_1$ is
$$-(1 - w_2)(1 - w_3) + 2 \bar{X}_2 \bar{X}_3 < -(1 - \tfrac{1}{3})(1 - \tfrac{1}{5}) + 2(\tfrac{1}{6})(\tfrac{1}{10}) = -\tfrac{1}{2} < 0,$$
and similarly $\partial/\partial w_2 < -(1 - \tfrac{1}{2})(1 - \tfrac{1}{5}) + \tfrac{1}{20} = -\tfrac{7}{20} < 0$ and $\partial/\partial w_3 < -(1 - \tfrac{1}{2})(1 - \tfrac{1}{3}) + \tfrac{1}{12} = -\tfrac{1}{4} < 0$. Hence $Z(H)$ is strictly greater than its value at $w_S = 2 \prod_{i \in S} \bar{X}_i$ with $\bar{X} = (1/4, 1/6, 1/10)$:
$$Z(H) > 1 - 2\left(\frac{1}{4} + \frac{1}{6} + \frac{1}{10}\right) + 2\left(\frac{1}{24} + \frac{1}{40} + \frac{1}{60}\right) + \frac{2}{240} = \frac{17}{120} > 0.$$

**Cases $p \ge 5$ (BFPS factorization).** For any positive $\lambda_1, \dots, \lambda_p$, put $\mu_v := w(v) \prod_{i \in \operatorname{supp}(v)} \lambda_i$ for $v \in \mathcal{D}_0 \sqcup \mathcal{D}_0$. Fix $v$ with prime support $S \subseteq [p]$. Every independent set $I \subseteq N_G[v]$ has pairwise disjoint prime supports each intersecting $S$. Assigning each $u \in I$ to $\min(\operatorname{supp}(u) \cap S) \in S$ maps $I$ injectively to a tuple $(f_I(i))_{i \in S}$ where $f_I(i)$ is either empty (weight $1$) or a vertex $u \in \mathcal{D}_0 \sqcup \mathcal{D}_0$ with $i \in \operatorname{supp}(u)$ (weight $\mu_u$). Summing independently over $i \in S$,
$$\varphi(N_G[v]) \le \prod_{i \in S} \left(1 + \sum_{\substack{u \in \mathcal{D}_0 \sqcup \mathcal{D}_0 \\ i \in \operatorname{supp}(u)}} \mu_u\right) = \prod_{i \in S} \left(1 + 2 \lambda_i X_i \prod_{j \ne i} (1 + \lambda_j X_j)\right).$$
Therefore (2) holds for every $v \in \mathcal{D}_0 \sqcup \mathcal{D}_0$ provided
$$1 + 2 \lambda_i X_i \prod_{j \ne i} (1 + \lambda_j X_j) \le \lambda_i \qquad \text{for all } 1 \le i \le p. \tag{6}$$

*Subcase $p = 5$.* Here $q_1 \ge 7, q_2 \ge 11, q_3 \ge 13, q_4 \ge 17, q_5 \ge 19$, so $X_j < \bar{X}_j$ where $\bar{X} = (\tfrac{1}{6}, \tfrac{1}{10}, \tfrac{1}{12}, \tfrac{1}{16}, \tfrac{1}{18})$. Choose $\lambda = (\tfrac{21}{10}, \tfrac{8}{5}, \tfrac{3}{2}, \tfrac{4}{3}, \tfrac{13}{10})$. Direct exact rational arithmetic yields
$$P_5 := \prod_{j=1}^5 (1 + \lambda_j \bar{X}_j) = \frac{27}{20}\cdot\frac{29}{25}\cdot\frac{9}{8}\cdot\frac{13}{12}\cdot\frac{193}{180} = \frac{654849}{320000} = 2.046403125 < \frac{205}{100},$$
and $P_{5,4} := \prod_{j=1}^4 (1 + \lambda_j \bar{X}_j) = \frac{30537}{16000} < 2$. Moreover, for $i = 1, 2, 3, 4, 5$, the values of $1 + 2 \lambda_i \bar{X}_i P_5 / (1 + \lambda_i \bar{X}_i)$ are
$$\frac{989327}{480000} < \frac{21}{10},\quad \frac{62581}{40000} < \frac{8}{5},\quad \frac{232761}{160000} < \frac{3}{2},\quad \frac{210373}{160000} < \frac{4}{3},\quad \frac{204109}{160000} < \frac{13}{10}.$$
Since $X_j < \bar{X}_j$, (6) holds strictly for all $i$.

*Subcase $p \ge 7$.* Every prime $> 3$ is congruent to $\pm 1 \pmod 6$. Checking the residues $p \equiv 5 \pmod 6$ and $p \equiv 1 \pmod 6$ shows that the $j$-th integer $> p$ coprime to $6$ is at least $p + 3j - 1$, so
$$q_j \ge p + 3j - 1 \qquad \text{and hence} \qquad X_j < \frac{1}{q_j - 1} \le \frac{1}{p + 3j - 2} \qquad (1 \le j \le p). \tag{7}$$
In particular $4 X_j < 4/(p + 1) \le 1/2 < 1$, so $\lambda_j := (1 - 4 X_j)^{-1} > 1$ is well-defined. Then $1 + \lambda_j X_j = (1 - 3 X_j)/(1 - 4 X_j)$ is strictly increasing on $X_j \in (0, 1/4)$, giving
$$1 + \lambda_j X_j < \frac{p + 3j - 5}{p + 3j - 6} \qquad (1 \le j \le p).$$
For every real $u > 2$, $(u - 1)^3(u + 1) - u^3(u - 2) = 2u - 1 > 0$, whence $u/(u - 1) < ((u + 1)/(u - 2))^{1/3}$. Applying this with $u = p + 3j - 5 \ge 5$ and telescoping over $j = 1, \dots, p$,
$$\prod_{j=1}^p (1 + \lambda_j X_j) < \prod_{j=1}^p \left(\frac{p + 3(j + 1) - 7}{p + 3j - 7}\right)^{1/3} = \left(\frac{4p - 4}{p - 4}\right)^{1/3} \le 2,$$
because $4p - 4 \le 8(p - 4) \iff p \ge 7$. Hence $\prod_{j \ne i} (1 + \lambda_j X_j) < 2$, so $1 + 2 \lambda_i X_i \prod_{j \ne i} (1 + \lambda_j X_j) < 1 + 4 \lambda_i X_i = \lambda_i$, verifying (6). By Lemma 4.1, $Z(H) > 0$ for every induced subgraph $H \subseteq \mathcal{D}_0 \sqcup \mathcal{D}_0$. $\square$

### Lemma 4.4 (Monotonicity and Stopped Shearer Excess Lemma)
*Let $\mathcal{D}_0 = \mathcal{D}(M)$ be a divisor family with $Z(H) > 0$ for all induced subgraphs $H \subseteq \mathcal{D}_0$. For any finite multiset $\mathcal{A}$ of elements of $\mathcal{D}_0$ (with vertices adjacent in $\mathcal{D}_0 \sqcup \mathcal{A}$ iff their moduli share a prime factor, and weights $w(m) = 1/m$), define the* **Shearer excess** *by*
$$E(\mathcal{A}) := Z(\mathcal{D}_0 \sqcup \mathcal{A}) - Z(\mathcal{D}_0) + \sum_{m \in \mathcal{A}} \frac{1}{m}\, Z(\mathcal{D}_0 \setminus N[m]).$$
1. *(Monotonicity)* *If $Z(H) > 0$ for every induced subgraph $H \subseteq \mathcal{D}_0 \sqcup \mathcal{A}$, then $E(\mathcal{B}) \le E(\mathcal{A})$ for every sub-multiset $\mathcal{B} \subseteq \mathcal{A}$; in particular $E(\mathcal{A}) \ge E(\emptyset) = 0$.*
2. *(Stopped Shearer Excess)* *Let $\mathcal{C}$ be any assignment of one congruence class mod $m$ for each $m \in \mathcal{D}_0 \sqcup \mathcal{A}$ (with independent classes for distinct copies in $\mathcal{A}$ allowed), and let $H(\mathcal{D}_0 \sqcup \mathcal{A})$ be the uncovered density in $\mathbb{Z}/M\mathbb{Z}$. Define the* **slack**
$$\delta(\mathcal{A}) := H(\mathcal{D}_0 \sqcup \mathcal{A}) - Z(\mathcal{D}_0) + \sum_{m \in \mathcal{A}} \frac{1}{m}\, Z(\mathcal{D}_0 \setminus N[m]).$$
*Then for every sub-multiset $\mathcal{B} \subseteq \mathcal{A}$ such that $Z(H) > 0$ for all induced subgraphs $H \subseteq \mathcal{D}_0 \sqcup \mathcal{B}$, we have*
$$\delta(\mathcal{A}) \ge E(\mathcal{B}) \ge 0. \tag{8}$$

*Proof.* (1) Induct on $|\mathcal{A} \setminus \mathcal{B}|$. Adding one vertex $m$ to $\mathcal{B}$ and applying (1) gives
$$E(\mathcal{B} \cup \{m\}) - E(\mathcal{B}) = \frac{1}{m}\,\Big(Z(\mathcal{D}_0 \setminus N[m]) - Z\big((\mathcal{D}_0 \sqcup \mathcal{B}) \setminus N[m]\big)\Big).$$
Since $\mathcal{D}_0 \setminus N[m] \subseteq (\mathcal{D}_0 \sqcup \mathcal{B}) \setminus N[m] \subseteq \mathcal{D}_0 \sqcup \mathcal{A}$, repeated application of Lemma 4.2(1) yields $Z((\mathcal{D}_0 \sqcup \mathcal{B}) \setminus N[m]) \le Z(\mathcal{D}_0 \setminus N[m])$, so $E(\mathcal{B} \cup \{m\}) \ge E(\mathcal{B})$.

(2) Order the elements of $\mathcal{A} = \{m_1, \dots, m_r\}$ so that $\{m_1, \dots, m_b\} = \mathcal{B}$, and set $G_s := \mathcal{D}_0 \sqcup \{m_1, \dots, m_s\}$ for $0 \le s \le r$. If $Z(H) > 0$ for every induced subgraph $H \subseteq G_r$, then Lemma 4.2(3) (with CRT independence of coprime congruence classes on $\mathbb{Z}/M\mathbb{Z}$) gives $H(G_r) \ge Z(G_r)$, hence $\delta(\mathcal{A}) \ge E(\mathcal{A}) \ge E(\mathcal{B}) \ge 0$ by part (1).

Otherwise, since $Z(H) > 0$ for all induced $H \subseteq G_b$, there is a minimal index $t \in \{b + 1, \dots, r\}$ such that some induced subgraph $H \subseteq G_t$ satisfies $Z(H) \le 0$. By minimality of $t$, $Z(H') > 0$ for every induced subgraph $H' \subseteq G_{t-1}$, and $m_t \in H$. Write $H = H' \cup \{m_t\}$ with $H' \subseteq G_{t-1}$; then (1) gives
$$\frac{Z(H')}{Z(H' \setminus N_{G_t}(m_t))} \le w(m_t).$$
Set $S_1 := H' \cap N_{G_t}(m_t) = \{w_1, \dots, w_c\}$ and $S_2 := (G_{t-1} \cap N_{G_t}(m_t)) \setminus H'$. By Lemma 4.2(1), $Z(G_{t-1}) \le Z(G_{t-1} \setminus S_2)$. Deleting $w_1, \dots, w_c$ one by one and applying Lemma 4.2(2) at each step (since $H' \setminus \{w_1, \dots, w_{i-1}\} \subseteq (G_{t-1} \setminus S_2) \setminus \{w_1, \dots, w_{i-1}\}$ inside $G_{t-1}$) gives
$$\frac{Z(G_{t-1})}{Z(G_{t-1} \setminus N_{G_t}(m_t))} \le \frac{Z(G_{t-1} \setminus S_2)}{Z(G_{t-1} \setminus (S_2 \cup S_1))} \le \frac{Z(H')}{Z(H' \setminus S_1)} \le w(m_t).$$
Hence $Z(G_t) = Z(G_{t-1}) - w(m_t)\, Z(G_{t-1} \setminus N_{G_t}(m_t)) \le 0$. Meanwhile, $E(\{m_1, \dots, m_t\}) - E(\{m_1, \dots, m_{t-1}\}) = w(m_t)\big(Z(\mathcal{D}_0 \setminus N[m_t]) - Z(G_{t-1} \setminus N[m_t])\big) \ge 0$ because all induced subgraphs of $G_{t-1}$ have positive $Z$, and part (1) on $G_{t-1}$ gives $E(\{m_1, \dots, m_{t-1}\}) \ge E(\mathcal{B}) \ge 0$. Since $H(G_r) \ge 0 \ge Z(G_t)$ and $w(m_s) Z(\mathcal{D}_0 \setminus N[m_s]) > 0$ for $s > t$,
$$\delta(\mathcal{A}) \ge Z(G_t) - Z(\mathcal{D}_0) + \sum_{s=1}^t w(m_s)\,Z(\mathcal{D}_0 \setminus N[m_s]) = E(\{m_1, \dots, m_t\}) \ge E(\mathcal{B}) \ge 0. \qquad \square$$

### Lemma 4.5 (Bell Swap Identity and Unused-Digits Ratio Bound)
*Let $q_1 < \dots < q_m$ be distinct odd primes with exponents $b_1, \dots, b_m \ge 1$, and write $X_j := X(q_j, b_j)$ and $\beta(S) := \beta(\prod_{j \in S} q_j^{b_j})$ for $S \subseteq [m]$.*
1. *(Ordering)* *$X_1 > X_2 > \dots > X_m$.*
2. *(Swap identity)* *For any $R \subseteq [m]$ and $a, b \in [m] \setminus R$,*
$$X_a\, \beta(R \cup \{b\}) - X_b\, \beta(R \cup \{a\}) = (X_a - X_b)\, \beta(R). \tag{9}$$
3. *(Unused-digits ratio bound)* *Suppose $q_1 > |S|$ for $S = R \cup \{j\} \subseteq [m]$ ($j \notin R$). Then*
$$\beta(R \cup \{j\}) \ge \frac{q_j - (|R| + 2)}{q_j}\,\beta(R). \tag{10}$$

*Proof.* (1) If $q_a < q_b$ are odd primes, then $q_b \ge q_a + 2$, so $X_a \ge 1/q_a > 1/(q_a + 1) \ge 1/(q_b - 1) > (1 - q_b^{-b_b})/(q_b - 1) = X_b$.

(2) Expanding $\beta(R \cup \{x\}) = \sum_{I \subseteq R} B_{|I|} \prod_{i \in I} X_i + X_x \sum_{I \subseteq R} B_{|I|+1} \prod_{i \in I} X_i = \beta(R) + X_x\,\gamma(R)$ where $\gamma(R)$ does not depend on $x$, we obtain
$$X_a \beta(R \cup \{b\}) - X_b \beta(R \cup \{a\}) = X_a(\beta(R) + X_b \gamma(R)) - X_b(\beta(R) + X_a \gamma(R)) = (X_a - X_b)\,\beta(R).$$

(3) Since every prime $q_i$ ($i \in S$) satisfies $q_i \ge q_1 \ge |S| + 1 = |R| + 2$, we may assign each divisor $d = \prod_{i \in T} q_i^{e_i}$ ($T \subseteq S$ nonempty, $1 \le e_i \le b_i$) an explicit residue class via Fang's cycle construction: fix a cyclic permutation $\sigma_T$ of $T$, label the $|S|$ primes of $S$ by distinct digits in $\{0, \dots, |S| - 1\}$, reserve digit $|S|$ as an escape digit, and prescribe at each $i \in T$ the $q_i$-adic word $(|S|, \dots, |S|, \text{label}(\sigma_T(i)))$ of length $e_i$ (LSB first). Two words at $q_i$ are compatible iff they have the same length and terminal digit (since the terminal digit differs from $|S|$), so if two classes intersect on a nonempty $T_1 \cap T_2$, iterating $\sigma_{T_1} = \sigma_{T_2}$ traverses both cycles inside $T_1 \cap T_2$, forcing $T_1 = T_2$ and identical exponents. Thus all non-coprime classes are disjoint, so inclusion-exclusion gives uncovered density exactly $\beta(R \cup \{j\})$. At prime $q_j$, every divisor containing $q_j$ has first (mod $q_j$) digit in $\{0, \dots, |S|\}$ (size $|R| + 2$). On the remaining $q_j - (|R| + 2)$ residues mod $q_j$, no divisor divisible by $q_j$ is active, while the remaining divisors form the exclusive family on $R$ with uncovered density $\beta(R)$. Summing over those residues gives (10). $\square$

---

## 5. Proof of Theorem A

Let $p \ge 3$ be a prime, $p < q_1 < \dots < q_p$, $b_1, \dots, b_p \ge 1$, $M := \prod_{j=1}^p q_j^{b_j}$, $N := p M$, and $\mathcal{D}_0 := \mathcal{D}(M)$. Write $X_j := X(q_j, b_j)$ and $\beta(S) := \beta(\prod_{j \in S} q_j^{b_j})$ for $S \subseteq [p]$.

### 5.1 Lower Bound
Let $\mathcal{C}$ be any assignment of one residue class per divisor $d \in \mathcal{D}(N)$. Translating modulo $p$, assume $C_p = \{x \equiv 0 \pmod p\}$. For each $t \in \{0, 1, \dots, p - 1\}$, let
$$\mathcal{A}_t := \{m \in \mathcal{D}_0 : C_{pm} \text{ has residue } t \pmod p\}.$$
Then $\mathcal{A}_0, \mathcal{A}_1, \dots, \mathcal{A}_{p-1}$ partition $\mathcal{D}_0$. On slice $t = 0$, $C_p$ covers everything. On each slice $t \in \{1, \dots, p - 1\}$, the uncovered density $H_t$ of $\mathbb{Z}/M\mathbb{Z}$ is governed by the multiset $\mathcal{D}_0 \sqcup \mathcal{A}_t \subseteq \mathcal{D}_0 \sqcup \mathcal{D}_0$. By Lemma 4.3(1), $Z(H) > 0$ for every induced subgraph $H \subseteq \mathcal{D}_0 \sqcup \mathcal{A}_t$, so Lemma 4.2(3) gives $H_t \ge Z(\mathcal{D}_0 \sqcup \mathcal{A}_t)$. Expanding $Z(\mathcal{D}_0 \sqcup \mathcal{A}_t) = Z(\mathcal{D}_0) - \sum_{m \in \mathcal{A}_t} m^{-1} Z(\mathcal{D}_0 \setminus N[m]) + E(\mathcal{A}_t)$ and summing over $t = 1, \dots, p - 1$,
$$H(\mathcal{C}) = \frac{1}{p} \sum_{t=1}^{p-1} H_t \ge \left(1 - \frac{1}{p}\right) Z(\mathcal{D}_0) - \frac{1}{p} \sum_{m \in \mathcal{D}_0 \setminus \mathcal{A}_0} \frac{1}{m}\, Z(\mathcal{D}_0 \setminus N[m]) + \frac{1}{p} \sum_{t=1}^{p-1} E(\mathcal{A}_t).$$
Observe that every independent set of $G(N)$ either contains no multiple of $p$ (sum $Z(\mathcal{D}_0)$), contains $p$ alone (sum $-p^{-1} Z(\mathcal{D}_0)$), or contains a unique $pm$ ($m \in \mathcal{D}_0$) plus an independent set of $\mathcal{D}_0 \setminus N[m]$ (sum $-p^{-1} \sum_{m \in \mathcal{D}_0} m^{-1} Z(\mathcal{D}_0 \setminus N[m])$). Thus the first two terms combine to $\beta(N) + p^{-1} \sum_{m \in \mathcal{A}_0} m^{-1} Z(\mathcal{D}_0 \setminus N[m])$, yielding
$$H(\mathcal{C}) \ge \beta(N) + \frac{1}{p} \sum_{m \in \mathcal{A}_0} \frac{1}{m}\, Z(\mathcal{D}_0 \setminus N[m]) + \frac{1}{p} \sum_{t=1}^{p-1} E(\mathcal{A}_t). \tag{11}$$

Let $\mathcal{P} := \{q_j^e : 1 \le j \le p, \, 1 \le e \le b_j\} \subseteq \mathcal{D}_0$ be the set of pure prime-power divisors of $M$, and set $\mathcal{B}_t := \mathcal{A}_t \cap \mathcal{P}$ for $0 \le t \le p - 1$. By Lemma 4.4(1), $E(\mathcal{A}_t) \ge E(\mathcal{B}_t)$ for $1 \le t \le p - 1$, and dropping composite terms from $\mathcal{A}_0$ only reduces the sum. Define the nonnegative weights $y_{t, j} := \sum_{q_j^e \in \mathcal{B}_t} q_j^{-e}$, so $\sum_{t=0}^{p-1} y_{t, j} = X_j$ for every $j \in [p]$. Because any two powers of the same prime $q_j$ are adjacent in $\mathcal{D}_0 \sqcup \mathcal{B}_t$, an independent set $I \subseteq \mathcal{D}_0 \sqcup \mathcal{B}_t$ picks at most one power of each $q_j$ from $\mathcal{B}_t$, and $N_{\mathcal{D}_0}[q_j^e]$ depends only on $j$. Grouping independent sets by the set $J \subseteq [p]$ of primes chosen from $\mathcal{B}_t$ gives
$$E(\mathcal{B}_t) = \sum_{\substack{J \subseteq [p] \\ |J| \ge 2}} (-1)^{|J|} \left(\prod_{j \in J} y_{t, j}\right) \beta([p] \setminus J).$$
Thus the right-hand excess in (11) is at least $p^{-1} \Phi(y)$, where
$$\Phi(y) := \sum_{j=1}^p y_{0, j}\, \beta([p] \setminus \{j\}) + \sum_{t=1}^{p-1} \sum_{\substack{J \subseteq [p] \\ |J| \ge 2}} (-1)^{|J|} \left(\prod_{j \in J} y_{t, j}\right) \beta([p] \setminus J).$$

For each fixed $j \in [p]$, every variable $y_{t, j}$ appears to degree at most $1$ in $\Phi(y)$, and no term contains $y_{t, j} y_{t', j}$ for $t \ne t'$. Hence $\Phi$ is affine linear in each column vector $(y_{0, j}, \dots, y_{p-1, j})$ over the compact simplex $\Delta_j = \{v \in \mathbb{R}_{\ge 0}^p : \sum_{t=0}^{p-1} v_t = X_j\}$. Minimizing coordinate-by-coordinate shows that $\Phi$ attains its global minimum on $\prod_{j=1}^p \Delta_j$ at a vertex, where for every $j \in [p]$ there is a single slice $t(j) \in \{0, \dots, p - 1\}$ with $y_{t(j), j} = X_j$ and $y_{t, j} = 0$ for $t \ne t(j)$. Note that any such vertex corresponds to a genuine simple subset $\mathcal{B}_t^* := \{q_j^e : t(j) = t, \, 1 \le e \le b_j\} \subseteq \mathcal{D}_0$, so Lemma 4.4(1) applies to $E(\mathcal{B}_t^*)$ at the vertex.

- **Case 1: Some $j \in [p]$ has $t(j) = 0$.** Since $E(\mathcal{B}_t^*) \ge 0$ for all $t \ge 1$,
  $$\Phi(y^*) \ge X_j\,\beta([p] \setminus \{j\}) \ge X_p\,\beta([p] \setminus \{p\}),$$
  where the second inequality follows from Lemma 4.5(1)–(2) (since $X_j \ge X_p$ and $\beta([p] \setminus \{j, p\}) > 0$). Applying Lemma 4.5(3) to $S = [p] \setminus \{p\} = ([p] \setminus \{p-1, p\}) \cup \{p - 1\}$ (size $p - 1$, so $|R| + 2 = p$) yields
  $$\beta([p] \setminus \{p\}) \ge \frac{q_{p-1} - p}{q_{p-1}}\,\beta([p] \setminus \{p - 1, p\}).$$
  Since $q_{p-1} \ge p + 3$ (for $p = 3$, $q_2 \ge 7 \ge 6$; for $p \ge 5$, (7) gives $q_{p-1} \ge 4p - 4 \ge p + 11$), we have $(q_{p-1} - p)(q_{p-1} - 1) - q_{p-1} = q_{p-1}(q_{p-1} - p - 2) + p > 0$, hence $(q_{p-1} - p)/q_{p-1} > 1/(q_{p-1} - 1) > X_{p-1}$. Therefore $\Phi(y^*) > X_{p-1} X_p\,\beta([p] \setminus \{p - 1, p\})$.

- **Case 2: $t(j) \in \{1, \dots, p - 1\}$ for all $j \in [p]$.** By the pigeonhole principle, two distinct primes $i < j$ share a slice $t^* \in \{1, \dots, p - 1\}$. By Lemma 4.4(1), keeping only the powers of $q_i$ and $q_j$, that is all of $\{q_i^e : 1 \le e \le b_i\} \cup \{q_j^f : 1 \le f \le b_j\}$, inside $\mathcal{B}_{t^*}^*$ and dropping all other slices gives
  $$\Phi(y^*) \ge E(\mathcal{B}_{t^*}^*) \ge X_i X_j\,\beta([p] \setminus \{i, j\}).$$
  Repeatedly applying Lemma 4.5(1)–(2) (swapping $j$ up to $p$ first if $j < p$, then swapping $i$ up to $p - 1$ if $i < p - 1$, using positivity of $\beta$ from Lemma 4.3(1)) gives
  $$X_i X_j\,\beta([p] \setminus \{i, j\}) \ge X_{p-1} X_p\,\beta([p] \setminus \{p - 1, p\}).$$

Multiplying $H(\mathcal{C}) \ge \beta(N) + p^{-1} X_{p-1} X_p \beta([p] \setminus \{p - 1, p\})$ by $N = p \prod_{j=1}^p q_j^{b_j}$ establishes the lower bound
$$u(N) \ge \operatorname{Bell}(N) + \operatorname{Bell}\!\left(\prod_{j=1}^{p-2} q_j^{b_j}\right) S(q_{p-1}, b_{p-1}) S(q_p, b_p).$$

### 5.2 Upper Bound (Explicit Construction)
Index the $k = p + 1$ primes by $0 \leftrightarrow p$ and $m \leftrightarrow q_m$ ($1 \le m \le p$). For every $m \in \{1, \dots, p\}$, $q_m \ge q_1 \ge p + 2 = k + 1$, so the digits $\{0, \dots, k - 1\}$ (target labels) and $k$ (escape digit) exist mod $q_m$. Furthermore, since $q_{p-1} \ge p + 3 = k + 2$, a bonus digit $k + 1$ exists mod $q_{p-1}$ and mod $q_p$. For $m \ge 1$, $e \ge 1$, and a terminal digit $\tau \ne k$, write $W_m(e, \tau) := (k, \dots, k, \tau)$ of length $e$ (LSB first).

For every $d \in \mathcal{D}(N)$ with prime support $S \subseteq \{0, 1, \dots, p\}$ and exponents $e_m = v_{p_m}(d) \ge 1$ ($m \in S$), prescribe $C_d$ via CRT from the following local digit words:
1. If $0 \notin S$: let $\sigma_S$ be the cyclic shift on $S$ in increasing order, and set $w_m(d) := W_m(e_m, \sigma_S(m))$ for all $m \in S$.
2. If $S = \{0\}$ (so $d = p$): set $w_0(p) := (0)$.
3. If $S = S^* := \{0, p - 1, p\}$: set $w_0(d) := (1)$, $w_{p-1}(d) := W_{p-1}(e_{p-1}, k + 1)$, and $w_p(d) := W_p(e_p, k + 1)$.
4. Otherwise ($0 \in S$, $S \ne \{0\}, S^*$): let $S_{\mathrm{ord}} := S \setminus \{0\} = \{m_1 < m_2 < \dots < m_s\}$. Define the cycle $\sigma_S$ by $0 \to m_1 \to m_2 \to \dots \to m_s \to 0$. Set $w_m(d) := W_m(e_m, \sigma_S(m))$ for $m \in S_{\mathrm{ord}}$, and set
   $$w_0(d) := \begin{cases} (m_1 + 1) & \text{if } m_1 \le p - 2, \\ (1) & \text{if } m_1 \in \{p - 1, p\}. \end{cases}$$
   Notice that $m_1 \in \{p - 1, p\}$ with $S \ne S^*$ occurs **only** when $S = \{0, p - 1\}$ or $S = \{0, p\}$, and that for $m_1 \le p - 2$ we have $m_1 + 1 \in \{2, \dots, p - 1\}$.

**Claim:** *Two distinct non-coprime divisors $d_1, d_2 \in \mathcal{D}(N)$ satisfy $C_{d_1} \cap C_{d_2} \ne \emptyset$ if and only if $\{d_1, d_2\} = \{p q_{p-1}^e, p q_p^f\}$ for some $1 \le e \le b_{p-1}$, $1 \le f \le b_p$.*

*Proof of Claim.* Let $S_1 = \operatorname{supp}(d_1)$, $S_2 = \operatorname{supp}(d_2)$ with $S_1 \cap S_2 \ne \emptyset$, and suppose $C_{d_1} \cap C_{d_2} \ne \emptyset$, i.e., $w_m(d_1)$ and $w_m(d_2)$ are compatible for every $m \in S_1 \cap S_2$. For every $m \ge 1$, since every terminal digit differs from the escape digit $k$, compatibility at $m$ forces identical lengths $v_{q_m}(d_1) = v_{q_m}(d_2)$ and identical terminal digits.
- If $S_1 = S^*$, then $S_1$ is the unique support using terminal digit $k + 1$ at $p - 1$ and $p$, so $S_2 \ne S^*$ forces $S_1 \cap S_2 = \{0\}$ with shared $0$-digit $1$. But the only supports with $0$-digit $1$ are $\{0, p - 1\}$, $\{0, p\}$, and $S^*$, all of which intersect $\{p - 1, p\}$, a contradiction. If $S_1 = S_2 = S^*$, compatibility at $p - 1$ and $p$ gives $d_1 = d_2$.
- Now suppose $S_1, S_2 \ne S^*$, so both carry cycles $\sigma_{S_1}, \sigma_{S_2}$. If $0 \in S_1 \cap S_2$ and the shared $0$-digit is $1$, then $S_1, S_2 \in \{\{0, p - 1\}, \{0, p\}\}$; if $S_1 = S_2$ then compatibility at $p - 1$ or $p$ gives $d_1 = d_2$, while if $S_1 \ne S_2$ we obtain $\{d_1, d_2\} = \{p q_{p-1}^e, p q_p^f\}$ (which indeed intersect, as both have $0$-digit $1$ and coprime remaining parts). In every other case, compatibility at $0$ (digit $0$ implies $S_1 = S_2 = \{0\}$; digit $m_1 + 1 \in \{2, \dots, p - 1\}$ implies $\sigma_{S_1}(0) = \sigma_{S_2}(0) = m_1 \in S_1 \cap S_2$) and compatibility at every $m \in (S_1 \cap S_2) \setminus \{0\}$ force $\sigma_{S_1}(m) = \sigma_{S_2}(m) \in S_1 \cap S_2$ for all $m \in S_1 \cap S_2$. Iterating this shared bijection from any element of $S_1 \cap S_2$ visits all of $S_1$ and $S_2$ inside $S_1 \cap S_2$, so $S_1 = S_2$ and identical exponents give $d_1 = d_2$. $\square$

By inclusion-exclusion, $H(\mathcal{C}) = \sum_{J \subseteq \mathcal{D}(N)} (-1)^{|J|} \mu(\bigcap_{d \in J} C_d)$. By the Claim, $\bigcap_{d \in J} C_d \ne \emptyset$ iff either (i) $J$ is pairwise coprime (an independent set of $G(N)$), contributing $\beta(N)$, or (ii) $J = \{p q_{p-1}^e, p q_p^f\} \sqcup J_0$ where $1 \le e \le b_{p-1}$, $1 \le f \le b_p$, and $J_0$ is a pairwise coprime subset of $\mathcal{D}(\prod_{j=1}^{p-2} q_j^{b_j})$ (since any $d \in J_0$ sharing $p$, $q_{p-1}$, or $q_p$ is disjoint from at least one of $p q_{p-1}^e, p q_p^f$). For Type (ii), $(-1)^{|J|} = (-1)^{|J_0|}$ and $\mu(\bigcap_{d \in J} C_d) = (p q_{p-1}^e q_p^f)^{-1} \prod_{d \in J_0} d^{-1}$. Summing over $e, f, J_0$ gives $p^{-1} X_{p-1} X_p \beta([p - 2])$. Multiplying by $N$ completes the proof of Theorem A. $\square$

---

## 6. Proof of Theorem B

Let $p \ge 5$ be a prime, $a \ge 2$, $p < q_1 < \dots < q_{p-1}$, $b_1, \dots, b_{p-1} \ge 1$, $M := \prod_{j=1}^{p-1} q_j^{b_j}$, $N := p^a M$, and $\mathcal{D}_0 := \mathcal{D}(M)$. Write $X_p := X(p, a) < 1/(p - 1)$, $X_j := X(q_j, b_j)$ ($1 \le j \le p - 1$), and $\beta(S) := \beta(\prod_{j \in S} q_j^{b_j})$ for $S \subseteq [p - 1]$. Note that $\mathcal{D}_0 \sqcup \mathcal{D}_0$ is an induced subgraph of the $p$-prime graph in Lemma 4.3, so $Z(H) > 0$ for every induced subgraph $H \subseteq \mathcal{D}_0 \sqcup \mathcal{D}_0$.

### 6.1 Lower Bound
Let $\mathcal{C}$ be any assignment of one residue class per divisor $d \in \mathcal{D}(N)$. Translating modulo $p^a$, assume $C_p = \{x \equiv 0 \pmod p\}$. For each leaf $x \in \mathbb{Z}/p^a\mathbb{Z}$, let $P(x) := |\{1 \le i \le a : x \in C_{p^i}\}|$, let $\mathcal{A}(x)$ be the multiset of all $m \in \mathcal{D}_0$ with multiplicity $|\{1 \le i \le a : x \equiv r_{p^i m} \pmod{p^i}\}|$, and let $H(x)$ be the uncovered density of $\mathbb{Z}/M\mathbb{Z}$ on slice $x$. Define the **leaf slack** $\delta(x)$ by
$$H(x) = \big(1 - P(x)\big)\,Z(\mathcal{D}_0) - \sum_{m \in \mathcal{A}(x)} \frac{1}{m}\, Z(\mathcal{D}_0 \setminus N[m]) + \delta(x). \tag{12}$$
Averaging (12) over all $x \in \mathbb{Z}/p^a\mathbb{Z}$ gives
$$H(\mathcal{C}) = (1 - X_p)\,Z(\mathcal{D}_0) - X_p \sum_{m \in \mathcal{D}_0} \frac{1}{m}\, Z(\mathcal{D}_0 \setminus N[m]) + \frac{1}{p^a} \sum_{x \in \mathbb{Z}/p^a\mathbb{Z}} \delta(x) = \beta(N) + \frac{1}{p^a} \sum_{x \in \mathbb{Z}/p^a\mathbb{Z}} \delta(x),$$
because every independent set of $G(N)$ contains at most one multiple of $p$ (total weight $X_p$ on pure powers $p^i$ and $X_p / m$ on $p^i m$).

We verify two universal properties of $\delta(x)$ for every $x \in \mathbb{Z}/p^a\mathbb{Z}$:
1. **Nonnegativity everywhere:** If $P(x) \ge 1$, then $H(x) = 0$ and $\delta(x) = (P(x) - 1) Z(\mathcal{D}_0) + \sum_{m \in \mathcal{A}(x)} m^{-1} Z(\mathcal{D}_0 \setminus N[m]) \ge 0$. If $P(x) = 0$, then Lemma 4.4(2) with $\mathcal{B} = \emptyset$ gives $\delta(x) \ge E(\emptyset) = 0$.
2. **Depth-1 subset lower bound:** For any simple subset $\mathcal{B} \subseteq \mathcal{D}_0$ contained in $\mathcal{A}(x)$: if $P(x) = 0$, then Lemma 4.4(2) (valid since $\mathcal{D}_0 \sqcup \mathcal{B} \subseteq \mathcal{D}_0 \sqcup \mathcal{D}_0$) yields $\delta(x) \ge E(\mathcal{B})$; if $P(x) \ge 1$, then $\delta(x) \ge \sum_{m \in \mathcal{B}} m^{-1} Z(\mathcal{D}_0 \setminus N[m]) \ge E(\mathcal{B})$ because $\sum_{m \in \mathcal{B}} m^{-1} Z(\mathcal{D}_0 \setminus N[m]) - E(\mathcal{B}) = Z(\mathcal{D}_0) - Z(\mathcal{D}_0 \sqcup \mathcal{B}) \ge 0$ by Lemma 4.2(1).

Now examine the first (mod $p$) digit $d^* \in \{0, \dots, p - 1\}$ of $C_{p^2}$ and the depth-1 pure prime-power classes $C_{p q_j^e}$ ($1 \le j \le p - 1$, $1 \le e \le b_j$).

- **Case 0: $d^* = 0$ ($C_{p^2} \subseteq C_p$).** On all $p^{a-2}$ leaves $x \in C_{p^2}$, we have $P(x) \ge 2$ and hence $\delta(x) \ge Z(\mathcal{D}_0) = \beta([p - 1])$. Since $\delta(x) \ge 0$ on all other leaves, $p^{-a} \sum_x \delta(x) \ge p^{-2} \beta([p - 1])$. Applying Lemma 4.5(3) twice (first deleting $q_{p-1}$ from $[p - 1]$, then deleting $q_{p-2}$ from $[p - 2]$) gives
  $$\frac{\beta([p - 1])}{\beta([p - 3])} \ge \frac{q_{p-1} - p}{q_{p-1}} \cdot \frac{q_{p-2} - (p - 1)}{q_{p-2}}.$$
  By (7), for every $p \ge 5$, $q_{p-2} \ge p + 3(p - 2) - 1 = 4p - 7 > 2(p - 1)$ and $q_{p-1} \ge 4p - 4 > 2p$, so both factors exceed $1/2$, whence $\beta([p - 1]) / \beta([p - 3]) > 1/4$. Meanwhile,
  $$p X_{p-2} X_{p-1} < \frac{p}{(q_{p-2} - 1)(q_{p-1} - 1)} \le \frac{p}{(4p - 8)(4p - 5)} \le \frac{5}{12 \cdot 15} = \frac{1}{36} < \frac{1}{4}.$$
  Therefore $p^{-2} \beta([p - 1]) > p^{-1} X_{p-2} X_{p-1} \beta([p - 3])$.

- **Case 1: $d^* \ne 0$.** By symmetry of $\{1, \dots, p - 1\}$, assume $d^* = p - 1$. For each $t \in \{0, \dots, p - 1\}$, let $\mathcal{B}_t := \{q_j^e : r_{p q_j^e} \equiv t \pmod p\} \subseteq \mathcal{D}_0$, and set $y_{t, j} := \sum_{q_j^e \in \mathcal{B}_t} q_j^{-e}$, so $\sum_{t=0}^{p-1} y_{t, j} = X_j$ for every $j \in [p - 1]$.
  - On every leaf $x \equiv 0 \pmod p$ ($p^{a-1}$ leaves): $P(x) \ge 1$ and $\mathcal{B}_0 \subseteq \mathcal{A}(x)$, so $\delta(x) \ge \sum_{j=1}^{p-1} y_{0, j} \beta([p - 1] \setminus \{j\})$.
  - On every leaf $x \in C_{p^2}$ ($p^{a-2}$ leaves, all with $x \equiv p - 1 \pmod p$): $P(x) \ge 1$ and $\mathcal{B}_{p-1} \subseteq \mathcal{A}(x)$, so $\delta(x) \ge \sum_{j=1}^{p-1} y_{p-1, j} \beta([p - 1] \setminus \{j\})$. All remaining leaves with $x \equiv p - 1 \pmod p$ satisfy $\delta(x) \ge 0$.
  - On every leaf $x \equiv t \pmod p$ for $t \in \{1, \dots, p - 2\}$ ($p^{a-1}$ leaves each): $\mathcal{B}_t \subseteq \mathcal{A}(x)$, so by Property 2 above, $\delta(x) \ge E(\mathcal{B}_t)$.

  Averaging over all $p^a$ leaves gives $p^{-a} \sum_x \delta(x) \ge p^{-1} \Psi(y)$, where
  $$\Psi(y) := \sum_{j=1}^{p-1} \left(y_{0, j} + \frac{1}{p}\, y_{p-1, j}\right) \beta([p - 1] \setminus \{j\}) + \sum_{t=1}^{p-2} E(\mathcal{B}_t).$$
  As in Section 5.1, $\Psi(y)$ is affine linear in each column $(y_{0, j}, \dots, y_{p-1, j})$ over the simplex $\{\sum_{t=0}^{p-1} v_t = X_j, \, v_t \ge 0\}$, so its minimum is attained at a vertex $y^*$ where each $j \in [p - 1]$ assigns all of $X_j$ to a single digit $t(j) \in \{0, \dots, p - 1\}$.
  - *Subcase 1a: Some $j \in [p - 1]$ has $t(j) \in \{0, p - 1\}$.* Since $E(\mathcal{B}_t^*) \ge 0$, Lemma 4.5(1)–(2) gives
    $$\Psi(y^*) \ge \frac{1}{p}\, X_j\,\beta([p - 1] \setminus \{j\}) \ge \frac{1}{p}\, X_{p-1}\,\beta([p - 2]).$$
    By Lemma 4.5(3) applied to $[p - 2] = [p - 3] \cup \{p - 2\}$ (where $|[p - 3]| + 2 = p - 1$),
    $$\frac{\beta([p - 2])}{\beta([p - 3])} \ge \frac{q_{p-2} - (p - 1)}{q_{p-2}}.$$
    Since $q_{p-2} \ge 4p - 7 > 2p$ for all $p \ge 5$, we have $(q_{p-2} - p + 1)(q_{p-2} - 1) - p q_{p-2} = q_{p-2}(q_{p-2} - 2p) + (p - 1) > 0$, whence $(q_{p-2} - (p - 1))/q_{p-2} > p / (q_{p-2} - 1) > p X_{p-2}$. Thus $\Psi(y^*) > X_{p-2} X_{p-1}\,\beta([p - 3])$.
  - *Subcase 1b: $t(j) \in \{1, \dots, p - 2\}$ for all $j \in [p - 1]$.* By pigeonhole on $p - 1$ primes in $p - 2$ digits, some digit $t^* \in \{1, \dots, p - 2\}$ contains two distinct primes $i < j$. By Lemma 4.4(1) and Lemma 4.5(1)–(2),
    $$\Psi(y^*) \ge E(\mathcal{B}_{t^*}^*) \ge X_i X_j\,\beta([p - 1] \setminus \{i, j\}) \ge X_{p-2} X_{p-1}\,\beta([p - 3]).$$

Multiplying $H(\mathcal{C}) \ge \beta(N) + p^{-1} X_{p-2} X_{p-1} \beta([p - 3])$ by $N = p^a \prod_{j=1}^{p-1} q_j^{b_j}$ yields
$$u(N) \ge \operatorname{Bell}(N) + p^{a-1} \operatorname{Bell}\!\left(\prod_{j=1}^{p-3} q_j^{b_j}\right) S(q_{p-2}, b_{p-2}) S(q_{p-1}, b_{p-1}).$$

### 6.2 Upper Bound (Explicit Construction)
Index the $k = p \ge 5$ primes by $0 \leftrightarrow p$ and $m \leftrightarrow q_m$ ($1 \le m \le p - 1$). Every $q_m \ge q_1 \ge p + 2 = k + 2$ has target digits $\{0, \dots, k - 1\}$, escape digit $k$, and bonus digit $k + 1$. Keep the notation $W_m(e, \tau) := (k, \dots, k, \tau)$ of length $e$ for $m \ge 1$ and $\tau \ne k$.

For every $d \in \mathcal{D}(N)$ with support $S \subseteq \{0, 1, \dots, p - 1\}$ and exponents $e_m = v_{p_m}(d) \ge 1$ ($m \in S$), define local digit words (LSB first) and combine via CRT:
1. If $0 \notin S$: let $\sigma_S$ be the increasing cyclic shift on $S$, and set $w_m(d) := W_m(e_m, \sigma_S(m))$ for $m \in S$.
2. If $S = \{0\}$ (so $d = p^i$, $1 \le i \le a$): set $w_0(p) := (0)$, and for $i \ge 2$ set $w_0(p^i) := (p - 1, \dots, p - 1, 0)$ of length $i$.
3. If $S = \{0, 1\}$ ($d = p^i q_1^{e_1}$):
   - for $i = 1$: $w_0(d) := (2)$ and $w_1(d) := W_1(e_1, 0)$;
   - for $i \ge 2$: $w_0(d) := (2, 0, \dots, 0, 1)$ of length $i$ (one `2`, $i - 2$ zeros, one `1`) and $w_1(d) := W_1(e_1, k + 1)$.
4. If $0 \in S$, $S \ne \{0\}, \{0, 1\}$, and $i := e_0 = 1$:
   - If $S = S^* := \{0, p - 2, p - 1\}$: set $w_0(d) := (1)$, $w_{p-2}(d) := W_{p-2}(e_{p-2}, k + 1)$, and $w_{p-1}(d) := W_{p-1}(e_{p-1}, k + 1)$.
   - Otherwise, let $S_{\mathrm{ord}} := S \setminus \{0\} = \{m_1 < \dots < m_s\}$, define $\sigma_S : 0 \to m_1 \to \dots \to m_s \to 0$, set $w_m(d) := W_m(e_m, \sigma_S(m))$ for $m \in S_{\mathrm{ord}}$, and set $w_0(d) := (m_1 + 1)$ if $m_1 \le p - 3$ (which lies in $\{2, \dots, p - 2\}$), or $w_0(d) := (1)$ if $m_1 \in \{p - 2, p - 1\}$ (which occurs **only** for $S = \{0, p - 2\}$ or $S = \{0, p - 1\}$).
5. If $0 \in S$, $S \ne \{0\}, \{0, 1\}$, and $i := e_0 \ge 2$: then $S_{\mathrm{ord}} := S \setminus \{0\}$ contains at least one element $\ge 2$. Order $S_{\mathrm{ord}}$ with its elements $\ge 2$ first (increasing) followed by $1$ if $1 \in S_{\mathrm{ord}}$: $S_{\mathrm{ord}} = \{r_1, \dots, r_s\}$ with $r_1 \in \{2, \dots, p - 1\}$. Define the cycle $\sigma_S : 0 \to r_1 \to \dots \to r_s \to 0$, set $w_m(d) := W_m(e_m, \sigma_S(m))$ for $m \in S_{\mathrm{ord}}$, and set
   $$w_0(d) := (\underbrace{p - 1, \dots, p - 1}_{i - 1}, r_1 - 1),$$
   whose terminal digit $r_1 - 1$ lies in $\{1, \dots, p - 2\}$ (distinct from both $0$ and $p - 1$).

**Claim:** *Two distinct non-coprime divisors $d_1, d_2 \in \mathcal{D}(N)$ satisfy $C_{d_1} \cap C_{d_2} \ne \emptyset$ if and only if $\{d_1, d_2\} = \{p q_{p-2}^e, p q_{p-1}^f\}$ for some $1 \le e \le b_{p-2}$, $1 \le f \le b_{p-1}$.*

*Proof of Claim.* Let $S_1 = \operatorname{supp}(d_1), S_2 = \operatorname{supp}(d_2)$ with $S_1 \cap S_2 \ne \emptyset$, and suppose $w_m(d_1), w_m(d_2)$ are compatible for every $m \in S_1 \cap S_2$. As before, compatibility at any $m \ge 1$ forces equal exponents $v_{q_m}(d_1) = v_{q_m}(d_2)$ and equal terminal digits.
- **No bonus-digit cross-collisions:** Terminal digit $k + 1$ occurs *only* at $q_1$ for $(S = \{0, 1\}, i \ge 2)$ and at $q_{p-2}, q_{p-1}$ for $(S = S^*, i = 1)$.
  - Suppose $d_1$ has $(S_1 = \{0, 1\}, i_1 \ge 2)$: if $0 \notin S_2$, then $S_1 \cap S_2 \ne \emptyset$ forces $1 \in S_1 \cap S_2$; if $0 \in S_2$, its $0$-word starts with $2$, and the only other divisors whose $0$-word starts with $2$ have $1 \in S_2$ (either $(S_2 = \{0, 1\}, i_2 \ge 2)$ or $i_2 = 1$ with $\sigma_{S_2}(0) = 1$). Either way $1 \in S_1 \cap S_2$, so compatibility at $q_1$ forces $d_2$ to also use terminal digit $k + 1$ at $q_1$, whence $S_2 = \{0, 1\}$ and $i_2 \ge 2$. Then compatibility of $(2, 0^{i_1 - 2}, 1)$ and $(2, 0^{i_2 - 2}, 1)$ forces $i_1 = i_2$, and compatibility at $q_1$ forces $e_1(d_1) = e_1(d_2)$, so $d_1 = d_2$.
  - Suppose $d_1$ has $(S_1 = S^*, i_1 = 1)$: if $0 \notin S_2$, then $S_1 \cap S_2 \ne \emptyset$ directly gives $S_2 \cap \{p - 2, p - 1\} \ne \emptyset$; if $0 \in S_2$, its $0$-word is $(1)$, and the only divisors whose $0$-word starts with $1$ are $(\{0, p - 2\}, 1)$, $(\{0, p - 1\}, 1)$, and $(S^*, 1)$, all intersecting $\{p - 2, p - 1\}$. Either way, compatibility of bonus digit $k + 1$ at $q_{p-2}$ or $q_{p-1}$ forces $S_2 = S^*$, $i_2 = 1$, and identical exponents, so $d_1 = d_2$.
- **Remaining divisors:** Now neither $d_1$ nor $d_2$ uses bonus digit $k + 1$, so both carry cycles $\sigma_{S_1}, \sigma_{S_2}$ (with $1$-cycle on $\{0\}$ for pure $p^i$).
  - If $0 \notin S_1 \cap S_2$, then compatibility at every $m \in S_1 \cap S_2 \subseteq [p - 1]$ forces $\sigma_{S_1}(m) = \sigma_{S_2}(m) \in S_1 \cap S_2$; iterating this shared map visits all of $S_1$ and $S_2$ inside $S_1 \cap S_2$, giving $S_1 = S_2$ (and $0 \notin S_1 = S_2$) and $d_1 = d_2$.
  - If $0 \in S_1 \cap S_2$, inspect the first digit of $w_0(d_1)$ and $w_0(d_2)$:
    - First digit $0$: only $d = p$, so $d_1 = d_2 = p$.
    - First digit $p - 1$: both words have the form $(p - 1)^{i - 1} \tau$ with $\tau \in \{0, 1, \dots, p - 2\}$ and $i \ge 2$. Compatibility forces $i_1 = i_2$ and $\tau_1 = \tau_2$. If $\tau_1 = 0$, both are pure $p^i$ so $d_1 = d_2$; if $\tau_1 = r - 1 \in \{1, \dots, p - 2\}$, then $\sigma_{S_1}(0) = \sigma_{S_2}(0) = r \in S_1 \cap S_2$, and following the cycles gives $S_1 = S_2$ and $d_1 = d_2$.
    - First digit $m_1 + 1 \in \{2, \dots, p - 2\}$: since $(S = \{0, 1\}, i \ge 2)$ was already excluded, both have $i_1 = i_2 = 1$ and $\sigma_{S_1}(0) = \sigma_{S_2}(0) = m_1 \in S_1 \cap S_2$, so following the cycles gives $S_1 = S_2$ and $d_1 = d_2$.
    - First digit $1$: since $(S^*, 1)$ was already excluded, both have $i_1 = i_2 = 1$ and $S_1, S_2 \in \{\{0, p - 2\}, \{0, p - 1\}\}$. If $S_1 = S_2$ then $d_1 = d_2$; if $S_1 \ne S_2$, we obtain precisely $\{d_1, d_2\} = \{p q_{p-2}^e, p q_{p-1}^f\}$, which indeed intersect. $\square$

Exactly as in Section 5.2, inclusion-exclusion sums Type (i) pairwise coprime subsets (giving $\beta(N)$) and Type (ii) subsets $\{p q_{p-2}^e, p q_{p-1}^f\} \sqcup J_0$ with $J_0$ pairwise coprime in $\mathcal{D}(\prod_{j=1}^{p-3} q_j^{b_j})$ (giving $p^{-1} X_{p-2} X_{p-1} \beta([p - 3])$). Multiplying by $N = p^a \prod_{j=1}^{p-1} q_j^{b_j}$ proves Theorem B. $\square$

---

## 7. Proofs of Corollaries 1 and 2

*Proof of Corollary 1.* By Theorem A with $p = 3$ and $x = X(q, b) \in (0, 1/4)$, $y = X(r, c) \in (0, 1/6)$, $z = X(s, d) \in (0, 1/10)$,
$$\frac{u(3 q^b r^c s^d)}{3 q^b r^c s^d} = \beta(3 q^b r^c s^d) + \frac{1}{3}(1 - x) y z = \frac{2}{3} - x - y - z + \frac{1}{3} x y + \frac{1}{3} x z + \frac{2}{3} y z + x y z =: g(x, y, z).$$
On $(0, 1/4] \times (0, 1/6] \times (0, 1/10]$, all three partial derivatives are strictly negative:
$$\frac{\partial g}{\partial x} = -1 + \frac{y + z}{3} + yz \le -\frac{161}{180} < 0, \qquad \frac{\partial g}{\partial y} = -1 + \frac{x + 2z}{3} + xz \le -\frac{99}{120} < 0, \qquad \frac{\partial g}{\partial z} = -1 + \frac{x + 2y}{3} + xy \le -\frac{55}{72} < 0.$$
Therefore $g(x, y, z) > g(1/4, 1/6, 1/10) = 3/16$ for all $5 \le q < r < s$ and $b, c, d \ge 1$. Taking $(q, r, s) = (5, 7, 11)$ and $b, c, d \to \infty$ gives $(x, y, z) \to (1/4, 1/6, 1/10)$, so $u(N)/N \to 3/16$. $\square$

*Proof of Corollary 2.* Let $N = p^a M$ with $p \ge 5$, where either $a = 1$ and $M = \prod_{j=1}^p q_j^{b_j}$ (Theorem A), or $a \ge 2$ and $M = \prod_{j=1}^{p-1} q_j^{b_j}$ (Theorem B). By Lemma 4.3(2), the BFPS weights $\mu_m$ ($m \in \mathcal{D}_0 = \mathcal{D}(M)$) satisfy (4) on every induced subgraph of $\mathcal{D}_0$. Put $L := \sum_{m \in \mathcal{D}_0} \mu_m = \prod_j (1 + \lambda_j X_j) - 1$. By Lemma 4.3(2):
- In Theorem B ($p \ge 5$, $M$ has $p - 1$ primes): $L < 2 - 1 = 1$.
- In Theorem A ($p \ge 7$): $L < 2 - 1 = 1$; in Theorem A ($p = 5$): $L < \frac{205}{100} - 1 = \frac{21}{20}$.

Ordering $\mathcal{D}_0 = \{m_1, \dots, m_r\}$ and telescoping the first inequality of (4) gives
$$Z(\mathcal{D}_0) = \prod_{s=1}^r \frac{Z(\{m_1, \dots, m_s\})}{Z(\{m_1, \dots, m_{s-1}\})} \ge \prod_{s=1}^r \frac{1}{1 + \mu_{m_s}} \ge \exp\!\left(-\sum_{m \in \mathcal{D}_0} \mu_m\right) = e^{-L}.$$
Applying the second inequality of (4) to each $m \in \mathcal{D}_0$ gives $\sum_{m \in \mathcal{D}_0} m^{-1} Z(\mathcal{D}_0 \setminus N[m]) / Z(\mathcal{D}_0) \le \sum_{m \in \mathcal{D}_0} \mu_m = L$. Hence, since $u(N)/N > \beta(N) = Z(\mathcal{D}_0)\big(1 - X_p - X_p \sum_{m \in \mathcal{D}_0} m^{-1} Z(\mathcal{D}_0 \setminus N[m]) / Z(\mathcal{D}_0)\big)$,
$$\frac{u(N)}{N} > \beta(N) \ge e^{-L}\,\big(1 - X_p(1 + L)\big).$$
- For Theorem B ($p \ge 5$): $L < 1$ and $X_p < 1/(p - 1) \le 1/4$, so $u(N)/N > e^{-1}(1 - 2/4) = \frac{1}{2e} > \frac{1}{6}$ (as $e < 3$).
- For Theorem A ($p \ge 7$): $L < 1$ and $X_p = 1/p \le 1/7$, so $u(N)/N > e^{-1}(1 - 2/7) = \frac{5}{7e} > \frac{5}{21} > \frac{3}{16}$.
- For Theorem A ($p = 5$): $L < 21/20$ and $X_5 = 1/5$, so $u(N)/N > e^{-21/20}(1 - \frac{1}{5}\cdot\frac{41}{20}) = \frac{59}{100} e^{-21/20} > \frac{59}{300} > \frac{3}{16}$ (using $e^{21/20} < 2.86 < 3$).
Combined with Corollary 1 ($p = 3$), every $N$ in Theorem A has $u(N)/N > 3/16$. $\square$

---

## 8. Computational Corroboration and Independent Verification

The proofs of Theorems A and B and Corollaries 1 and 2 are completely analytic and do not depend on any computation. As an independent sanity check, `run_all.sh` executes two separately written, zero-dependency Python 3 programs (total runtime under 10 seconds, no reliance on `assert`):

1. **`verify_constructions_crt.py` (Literal mod-$N$ CRT bitset scan):**
   - Explicitly builds all congruence classes via CRT and counts uncovered residues by marking a literal length-$N$ array on 10 Theorem A instances (up to $N = 1,616,615$ at $p = 5$) and 7 Theorem B instances (up to $N = 7,232,225$ at $p = 5$, $a \in \{2, 3\}$, and prime powers), matching Theorems A and B with zero discrepancies.
   - Positive control: Fang's exclusive family $5^2 \cdot 7 \cdot 11 \cdot 13 = 25,025$ matches $\operatorname{Bell}(25025) = 11,461$ (excess $0$).
   - Negative controls (both rejected as predicted): tampering the bonus digit on $\{3, 7, 11\}$ in $1155$ raises the uncovered count from $300$ to $304$; swapping $(11, 19)$ into the shared digit of $5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19$ raises the uncovered count from $644,430$ to $644,856 = \operatorname{Bell}(N) + \operatorname{Bell}(7 \cdot 13 \cdot 17)$.
2. **`verify_independent_graph_and_lemmas.py` (Independent congruence-collision audit, exact branch-and-bound minimizer, and exact rational lemma audits):**
   - Independently reconstructs the congruences and tests $\gcd(d_1, d_2) \mid (r_{d_1} - r_{d_2})$ across all non-coprime divisor pairs up to $N = 6,010,129,354,229$ (Theorem A, $p = 7$, 575 divisors) and $N = 77,531,294,073,233$ (Theorem B, $p = 7, a = 3$, 863 divisors), confirming exact match with the predicted colliding pairs.
   - Runs a from-scratch exhaustive branch-and-bound minimizer (using no Bell numbers or formulas) verifying exact optimality on exclusive controls ($225, 441$), Theorem A moduli ($1155, 1365, 1785, 1995$), a sharpness negative control for Theorem B ($N = 945 = 3^3 \cdot 5 \cdot 7$, where $u(945) = 191$ differs from the $p \ge 5$ formula value $188$, confirming $p \ge 5$ is sharp), and a minimizer sensitivity control (restricting all 3-divisors of $1155$ to one slice raises the exhaustive minimum from $300$ to $318$).
   - Verifies in exact `fractions.Fraction` arithmetic every analytic step: the $128$-corner $p = 3$ positivity check ($\min Z = 17/120$), the $p = 5$ BFPS rational inequalities, the mod-6 telescoping bound for all primes $7 \le p \le 101$, the Stopped Shearer Excess Lemma on high-multiplicity multisets with $Z(\mathcal{D}_0 \sqcup \mathcal{A}) < 0$ (plus a non-positivity negative control), the Bell swap identity, and Corollaries 1–2.
   - Separately, all $384$ moduli of the form $3 q^b r^c s^d \le 30001$ (including all $39$ non-squarefree cases) in Beltran's public table (`salida_E_3_30001.txt`) agree with Theorem A with zero mismatches.

---

## 9. Limits and Credits

- **Status of Erdős Problem #7:** Remains **open**. Neither Theorem A nor Theorem B resolves whether an odd distinct covering system exists.
- **What is not ours:** The signed independence-polynomial framework and Shearer ratio method are due to Shearer (1985), McNew–Setty (2026), and Fang (2026); the BFPS cluster-expansion criterion is due to Bissacot–Fernández–Procacci–Scoppola (2011); the exact exclusivity threshold (Fang v1 2026 Theorem 2), the $p = 3$ height family $u(3^a q^b r^c)$ (Fang 2026; Beltran 2026; Ameztoy 2026; Martini 2026), the squarefree $3 q r s$ and $3 p_1 p_2 p_3 p_4$ formulas (Fang v2 `zenodo.24990628`, Bendkule 2026, Tessera 2026), and $u(3^h q^b r^c s^d)$ for $25 \nmid N$ (Majchrzak `zenodo.25707236`, 28 Dec 2026) are prior work. Qualitative positivity $u(N) > 0$ on the families of Theorems A and B follows already from Berger–Felzenbaum–Fraenkel (1987) and Hough–Nielsen (2019).
- **What is new here:** Theorem A for all primes $p \ge 5$ and for $p = 3$ with $25 \mid N$ (removing Majchrzak's $25 \nmid N$ restriction at $h = 1$), all of Theorem B ($p \ge 5, a \ge 2$) establishing the sharp $p = 3$ vs. $p \ge 5$ dichotomy, Corollaries 1 and 2 (including the sharp $3/16$ density constant for $3 q^b r^c s^d$, which requires $25 \mid N$), and the Stopped Shearer Excess Lemma + multilinear simplex collapse method handling arbitrary prime-power heights and exponent splits.
