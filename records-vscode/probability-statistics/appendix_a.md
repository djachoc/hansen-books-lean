<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — appendix_a.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 73 entries (39 Definition, 6 Result, 28 Theorem); 48 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Definition A.1

**Depends on:** none

**Statement.**
**Definition A.1** A sequence $a_{n}$ has the **limit** $a$, written $a_{n} \rightarrow a$ as $n \rightarrow \infty$, or alternatively as $\lim _{n \rightarrow \infty} a_{n}=a$, if for all $\delta>0$ there is some $n_{\delta}<\infty$ such that for all $n \geq n_{\delta},\left|a_{n}-a\right| \leq \delta$.

**Note (addendum).** Mathematical completion: For a sequence $(a_{n})_{n \ge 1}$ in $\mathbb{R}$ (or $\mathbb{C}$) and a finite limit $a \in \mathbb{R}$ (or $\mathbb{C}$; `Filter.Tendsto a Filter.atTop (nhds a)` in `Mathlib`, Rudin (1976, Definition 3.1)), the weak inequality $|a_{n} - a| \le \delta$ for all $\delta > 0$ is equivalent to the strict condition $|a_{n} - a| < \delta$ (apply the definition to $\delta/2$), and any limit that exists is unique: if $a_{n} \to a$ and $a_{n} \to b$, then $|a - b| \le |a - a_{n}| + |a_{n} - b| \le 2\delta$ for $n \ge \max(n_{\delta}^{(a)}, n_{\delta}^{(b)})$ and all $\delta > 0$, forcing $a = b$. For extended-real limits $a \in \{-\infty, +\infty\}$ (implicitly permitted by contrast in `Definition A.2`, `Definition A.3`, `Definition A.4`, and `Theorem A.1`; `Filter.atTop` / `Filter.atBot` in `Mathlib`), $|a_{n} - a|$ is undefined; instead $a_{n} \to +\infty$ means that for every $M \in \mathbb{R}$ there exists $n_{M} < \infty$ such that $a_{n} \ge M$ for all $n \ge n_{M}$, and $a_{n} \to -\infty$ means $a_{n} \le M$ for all $n \ge n_{M}$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 7-7; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.2

**Depends on:** Definition A.1

**Statement.**
**Definition A.2** When $a_{n}$ has a finite limit $a$ we say that $a_{n}$ **converges** or is **convergent**.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 9-9; manuscript p. 372.

---

### Definition A.3

**Depends on:** Definition A.1

**Statement.**
**Definition A.3** $\liminf _{n \rightarrow \infty} a_{n}=\lim _{n \rightarrow \infty} \inf _{m \geq n} a_{m}$.

**Note (addendum).** Mathematical completion: Requires $(a_{n})_{n \ge 1}$ to take values in $\mathbb{R}$ (or $[-\infty, +\infty]$, `EReal` in `Mathlib`, where $\liminf$ is `Filter.liminf`; $\inf$ is inapplicable to $\mathbb{C}$). Set $b_{n} := \inf_{m \ge n} a_{m} \in [-\infty, +\infty]$; because $\{m : m \ge n + 1\} \subset \{m : m \ge n\}$, the sequence $(b_{n})_{n \ge 1}$ is monotonically non-decreasing ($b_{n} \le b_{n+1}$), so its limit in the extended real line $[-\infty, +\infty]$ always exists unconditionally and equals $\sup_{n \ge 1} b_{n} = \sup_{n \ge 1} \inf_{m \ge n} a_{m}$ (by least-upper-bound completeness of $\mathbb{R}$, Rudin (1976, Theorem 1.19), whenever $(b_{n})$ is finite and bounded above). In particular, $\liminf_{n \to \infty} a_{n} \in \mathbb{R}$ is finite whenever $(a_{n})$ is bounded in $\mathbb{R}$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 11-11; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.4

**Depends on:** Definition A.1

**Statement.**
**Definition A.4** $\limsup _{n \rightarrow \infty} a_{n}=\lim _{n \rightarrow \infty} \sup _{m \geq n} a_{m}$.

**Note (addendum).** Mathematical completion: Requires $(a_{n})_{n \ge 1}$ to take values in $\mathbb{R}$ (or $[-\infty, +\infty]$, `Filter.limsup` in `Mathlib`; Rudin (1976, Definition 3.16)). Set $c_{n} := \sup_{m \ge n} a_{m} \in [-\infty, +\infty]$; because $\{m : m \ge n + 1\} \subset \{m : m \ge n\}$, the sequence $(c_{n})_{n \ge 1}$ is monotonically non-increasing ($c_{n+1} \le c_{n}$), so its limit in $[-\infty, +\infty]$ always exists unconditionally and equals $\inf_{n \ge 1} c_{n} = \inf_{n \ge 1} \sup_{m \ge n} a_{m}$ (finite whenever $(a_{n})$ is bounded in $\mathbb{R}$, with $\limsup_{n \to \infty}(-a_{n}) = -\liminf_{n \to \infty} a_{n}$). Since $\inf_{m \ge n} a_{m} \le a_{n} \le \sup_{m \ge n} a_{m}$ for every $n \ge 1$, monotonicity of limits yields $\liminf_{n \to \infty} a_{n} \le \limsup_{n \to \infty} a_{n}$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 13-13; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.1

**Depends on:** Definition A.1, Definition A.3, Definition A.4

**Regime.** deterministic; real sequence a_n with limit a

**Delivers.** equality of limit inferior, limit, and limit superior

**Statement.**
**Theorem A.1** If $a_{n}$ has a limit $a$ then $\liminf _{n \rightarrow \infty} a_{n}=\lim _{n \rightarrow \infty} a_{n}=\limsup _{n \rightarrow \infty} a_{n}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.1): Let $(a_{n})_{n \ge 1}$ be a real sequence with limit $a \in [-\infty, +\infty]$ (`Filter.Tendsto.liminf_eq` and `Filter.Tendsto.limsup_eq` in `Mathlib`; Rudin (1976, Theorem 3.17)). If $a \in \mathbb{R}$ is finite, then for every $\delta > 0$ there exists $n_{\delta} < \infty$ (`Definition A.1`) such that $a - \delta \le a_{m} \le a + \delta$ for all $m \ge n_{\delta}$; taking the infimum and supremum over $m \ge n$ for any $n \ge n_{\delta}$ gives $a - \delta \le \inf_{m \ge n} a_{m} \le \sup_{m \ge n} a_{m} \le a + \delta$, so both $\inf_{m \ge n} a_{m}$ and $\sup_{m \ge n} a_{m}$ converge to $a$ as $n \to \infty$. If $a = +\infty$, for every $M \in \mathbb{R}$ there exists $n_{M}$ such that $a_{m} \ge M$ for all $m \ge n_{M}$, whence $\sup_{m \ge n} a_{m} \ge \inf_{m \ge n} a_{m} \ge M$ for $n \ge n_{M}$ and both limits equal $+\infty$ (and symmetrically $-\infty$ when $a = -\infty$). Conversely (`tendsto_of_liminf_eq_limsup` in `Mathlib`), if $\liminf_{n \to \infty} a_{n} = \limsup_{n \to \infty} a_{n} = a \in [-\infty, +\infty]$, the squeeze inequality $\inf_{m \ge n} a_{m} \le a_{n} \le \sup_{m \ge n} a_{m}$ forces $\lim_{n \to \infty} a_{n} = a$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 15-15; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L23-L29). Also: [`theorem_A_1_real`](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L31-L35)

---

### Theorem A.2

**Depends on:** Definition A.2

**Regime.** deterministic; real sequence a_n satisfying the Cauchy tail condition

**Delivers.** convergence of the sequence a_n to a finite limit

**Statement.**
**Theorem A.2** **Cauchy Criterion**. The sequence $a_{n}$ converges if for all $\epsilon>0$

$$
\inf _{m} \sup _{j>m}\left|a_{j}-a_{m}\right| \leq \epsilon .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.2): Holds for sequences $(a_{n})_{n \ge 1}$ in $\mathbb{R}$ (or any complete metric space such as $\mathbb{R}^{k}$ or $\mathbb{C}$ via `CompleteSpace.complete` / `cauchySeq_tendsto_of_complete` in `Mathlib`; Rudin (1976, Theorem 3.11) and Davidson (1994, Section 2.2), whereas completeness fails in $\mathbb{Q}$), and the condition is both necessary and sufficient for convergence (`Definition A.2`). *Proof*: First verify equivalence with the standard two-index Cauchy condition: given $\epsilon > 0$, applying the displayed hypothesis with $\epsilon/3 > 0$ gives $\inf_{m \ge 1} \sup_{j > m} |a_{j} - a_{m}| \le \epsilon/3 < \epsilon/2$, so by definition of the infimum there exists $m_{0} \ge 1$ with $\sup_{j > m_{0}} |a_{j} - a_{m_{0}}| < \epsilon/2$; setting $N_{\epsilon} := m_{0} + 1$, the triangle inequality gives $|a_{j} - a_{k}| \le |a_{j} - a_{m_{0}}| + |a_{k} - a_{m_{0}}| < \epsilon$ for all $j, k \ge N_{\epsilon}$. Taking $\epsilon = 1$ bounds $|a_{n}| \le \max_{1 \le i \le N_{1}} |a_{i}| + 1 < \infty$ for all $n \ge 1$, so $L_{-} := \liminf_{n \to \infty} a_{n}$ (`Definition A.3`) and $L_{+} := \limsup_{n \to \infty} a_{n}$ (`Definition A.4`) are finite real numbers with $L_{-} \le L_{+}$. For any $\epsilon > 0$ and all $j, k \ge N_{\epsilon}$, $a_{j} \le a_{k} + \epsilon$; taking $\sup_{j \ge N_{\epsilon}}$ and then $\inf_{k \ge N_{\epsilon}}$ yields $L_{+} \le \sup_{j \ge N_{\epsilon}} a_{j} \le \inf_{k \ge N_{\epsilon}} a_{k} + \epsilon \le L_{-} + \epsilon$. Letting $\epsilon \downarrow 0$ gives $L_{+} \le L_{-}$, so $L_{-} = L_{+} =: a \in \mathbb{R}$, and the converse of `Theorem A.1` yields $a_{n} \to a$. (Necessity: if $a_{n} \to a \in \mathbb{R}$, choosing $N$ with $|a_{n} - a| \le \epsilon/2$ for $n \ge N$ gives $\inf_{m \ge 1} \sup_{j > m} |a_{j} - a_{m}| \le \sup_{j > N} |a_{j} - a_{N}| \le \epsilon$.)

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 17-21; manuscript p. 372.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L37-L51). Also: [`theorem_A_2_inf_sup`](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L53-L72)

---

### Definition A.5

**Depends on:** none

**Statement.**
**Definition A.5** **Summation Notation**. The sum of $a_{1}, \ldots, a_{n}$ is

$$
S_{n}=a_{1}+\cdots+a_{n}=\sum_{i=1}^{n} a_{i}=\sum\nolimits_{i=1}^{n} a_{i}=\sum\nolimits_{1}^{n} a_{i}=\sum a_{i} .
$$

The sequence of sums $S_{n}$ is called a **series**.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 25-31; manuscript p. 372.

---

### Definition A.6

**Depends on:** Definition A.2, Definition A.5

**Statement.**
**Definition A.6** The series $S_{n}$ is **convergent** if it has a finite limit as $n \rightarrow \infty$, thus $S_{n} \rightarrow S<\infty$.

**Note (addendum).** Mathematical completion: Here \"$S_{n} \to S < \infty$\" requires the partial sums $S_{n} = \sum_{i=1}^{n} a_{i}$ (`Definition A.5`) to converge to a *finite* real (or complex) limit $S \in \mathbb{R}$, i.e., $|S| < \infty$ (`HasSum` / `Summable` in `Mathlib`, excluding $S = -\infty$ as well as $S = +\infty$). A necessary condition for series convergence is $\lim_{n \to \infty} a_{n} = 0$ (`Summable.tendsto_atTop_zero` in `Mathlib`; Rudin (1976, Theorem 3.23)), since $a_{n} = S_{n} - S_{n-1} \to S - S = 0$; this condition is not sufficient, as the harmonic series $S_{n} = \sum_{i=1}^{n} i^{-1}$ has $i^{-1} \to 0$ yet diverges to $+\infty$ because $S_{2^{m}} = 1 + \sum_{k=1}^{m} \sum_{i=2^{k-1}+1}^{2^{k}} i^{-1} \ge 1 + m/2$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 33-33; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.7

**Depends on:** Definition A.5, Definition A.6

**Statement.**
**Definition A.7** The series $S_{n}$ is **absolutely convergent** if $\sum_{i=1}^{n}\left|a_{i}\right|$ is convergent.

**Note (addendum).** Mathematical completion: In $\mathbb{R}$ (or $\mathbb{C}$), every absolutely convergent series is convergent (`Definition A.6`; Davidson (1994, Theorem 2.24), Rudin (1976, Theorem 3.45), and `Summable.of_norm` in `Mathlib`): let $T_{n} := \sum_{i=1}^{n} |a_{i}|$; if $(T_{n})$ converges, then for any $j > m \ge 1$ the triangle inequality gives $|S_{j} - S_{m}| = |\sum_{i=m+1}^{j} a_{i}| \le \sum_{i=m+1}^{j} |a_{i}| = T_{j} - T_{m}$, so $(S_{n})$ satisfies the Cauchy criterion (`Theorem A.2`) and converges to a finite limit $S = \sum_{i=1}^{\infty} a_{i}$ satisfying $|\sum_{i=1}^{\infty} a_{i}| \le \sum_{i=1}^{\infty} |a_{i}|$ (`hansen_2022_econometrics :: Result (Triangle Inequality B.9)`). Moreover, an absolutely convergent series converges to the same sum under every bijection (rearrangement) $\pi : \mathbb{N}_{\ge 1} \to \mathbb{N}_{\ge 1}$ (Rudin (1976, Theorem 3.55); used in discrete expectations `Definition 2.5`), whereas conditionally convergent series such as $\sum_{i=1}^{n} (-1)^{i-1}i^{-1} \to \log 2$ do not.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 35-35; manuscript p. 372.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.3

**Depends on:** Definition A.1, Definition A.5, Definition A.6, Definition A.7, Definition A.17

**Regime.** deterministic; series S_n with non-negative terms satisfying the Comparison, Ratio, or Integral Test condition

**Delivers.** absolute convergence of the series S_n

**Statement.**
**Theorem A.3** **Tests for Convergence**. The series $S_{n}$ is absolutely convergent if any of the following hold:

1. **Comparison Test**. If $0 \leq a_{i} \leq b_{i}$ and $\sum_{i=1}^{n} b_{i}$ converges.
2. **Ratio Test**. If $a_{i} \geq 0$ and $\lim _{n \rightarrow \infty} \frac{a_{n+1}}{a_{n}}<1$.
3. **Integral Test**. If $a_{i}=f(i)>0$ where $f(x)$ is monotonically decreasing and $\int_{1}^{\infty} f(x) d x<\infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.3): In all three tests $a_{i} \ge 0$, so $|a_{i}| = a_{i}$ and absolute convergence (`Definition A.7`) coincides with ordinary convergence (`Definition A.6`); for general signed or complex terms $a_{i}$, applying items 1–3 to $|a_{i}|$ yields absolute convergence of $\sum_{i=1}^{n} a_{i}$ (and in every test it suffices that the hypotheses hold eventually, for all $i \ge N_{0}$). *Proofs*: (1) *Comparison Test* (`Summable.of_nonneg_of_le` in `Mathlib`; Rudin (1976, Theorem 3.25)): Since $0 \le a_{i} \le b_{i}$, $(S_{n})$ and $B_{n} := \sum_{i=1}^{n} b_{i}$ are non-decreasing with $S_{n} \le B_{n} \le \lim_{m \to \infty} B_{m} =: B < \infty$; being monotonically non-decreasing and bounded above in $\mathbb{R}$, $(S_{n})$ converges to $\sup_{n \ge 1} S_{n} \le B$ (Rudin (1976, Theorem 3.14)). (2) *Ratio Test* (`summable_of_ratio_test_tendsto_lt_one` in `Mathlib`; Rudin (1976, Theorem 3.34)): Requires $a_{n} > 0$ eventually so $a_{n+1}/a_{n}$ is defined (and weakens to $\limsup_{n \to \infty} (a_{n+1}/a_{n}) = L < 1$). Choose $r \in (\max(L, 0), 1)$ and $N \ge 1$ such that $a_{n+1}/a_{n} \le r$ for all $n \ge N$; by induction $0 < a_{n} \le a_{N} r^{n-N}$ for $n \ge N$, and since $\sum_{n=N}^{M} a_{N} r^{n-N} = a_{N}(1 - r^{M-N+1})/(1 - r) \to a_{N}/(1 - r) < \infty$ as $M \to \infty$, item 1 yields convergence. (3) *Integral Test* (`AntitoneOn.sum_le_integral` and `summable_of_sum_range_le` in `Mathlib`): Requires $f : [1, \infty) \to [0, \infty)$ to be monotonically non-increasing (which ensures Riemann integrability on every $[1, n]$; Bass (2024, Proposition 1.6) and Bass (2024, Theorem 9.1)) with finite improper integral $\int_{1}^{\infty} f(x)\,dx := \lim_{R \to \infty} \int_{1}^{R} f(x)\,dx < \infty$. For each integer $i \ge 2$ and $x \in [i - 1, i]$, monotonicity gives $a_{i} = f(i) \le f(x)$, so $a_{i} \le \int_{i-1}^{i} f(x)\,dx$; summing over $i = 2, \dots, n$ yields $S_{n} \le f(1) + \int_{1}^{n} f(x)\,dx \le f(1) + \int_{1}^{\infty} f(x)\,dx < \infty$, and monotonicity of $(S_{n})$ yields convergence.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 37-41; manuscript p. 372-373.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L160-L171). Also: [`theorem_A_3_part1`](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L76-L82), [`theorem_A_3_part2`](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L84-L94), [`theorem_A_3_part3`](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L96-L126), [`theorem_A_3_part3_nonneg`](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L128-L158)

---

### Theorem A.4

**Depends on:** Definition A.1, Definition A.5

**Regime.** deterministic; sequence a_i converging to a as i -> infinity

**Delivers.** convergence of Cesaro arithmetic means n^{-1} sum_{i=1}^n a_i to a as n -> infinity

**Statement.**
**Theorem A.4** **Theorem of Cesaro Means**. If $a_{i} \rightarrow a$ as $i \rightarrow \infty$ then $n^{-1} \sum_{i=1}^{n} a_{i} \rightarrow a$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.4): Assume $a \in \mathbb{R}$ is finite (`Filter.Tendsto.cesaro` in `Mathlib`; Davidson (1994, Theorem 2.26), though the result also holds in $[-\infty, +\infty]$ when $a = \pm\infty$). *Proof*: Fix $\epsilon > 0$; since $a_{i} \to a$, there exists $N \ge 1$ such that $|a_{i} - a| \le \epsilon/2$ for all $i > N$. Set $M := \sum_{i=1}^{N} |a_{i} - a| < \infty$ and choose $N^{\prime} \ge N$ with $M/N^{\prime} \le \epsilon/2$. For all $n \ge N^{\prime}$, splitting the sum at $N$ gives $|n^{-1}\sum_{i=1}^{n} a_{i} - a| = |n^{-1}\sum_{i=1}^{n} (a_{i} - a)| \le n^{-1}\sum_{i=1}^{N} |a_{i} - a| + n^{-1}\sum_{i=N+1}^{n} |a_{i} - a| \le M/n + ((n - N)/n)(\epsilon/2) \le \epsilon/2 + \epsilon/2 = \epsilon$. (This is the uniform-weight $w_{ni} = 1/n$ specialization of `Theorem A.5`; its converse fails for bounded oscillating sequences such as $a_{i} = (-1)^{i}$, where $n^{-1}\sum_{i=1}^{n} a_{i} \to 0$ while $(a_{i})$ diverges.)

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 43-43; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L191-L196). Also: [`theorem_A_4_Icc`](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L198-L205)

---

### Theorem A.5

**Depends on:** Definition A.1, Definition A.5

**Regime.** deterministic; triangular weights w_{ni} with w_{ni} -> 0 for each i, unit row sums, and bounded absolute row sums; sequence a_n -> a

**Delivers.** convergence of weighted averages sum_{i=1}^n w_{ni} a_i to a as n -> infinity

**Statement.**
**Theorem A.5** **Toeplitz Lemma**. Suppose $w_{n i}$ satisfies $w_{n i} \rightarrow 0$ as $n \rightarrow \infty$ for all $i, \sum_{i=1}^{n} w_{n i}=1$, and $\sum_{i=1}^{n}\left|w_{n i}\right|<\infty$. If $a_{n} \rightarrow a$ then $\sum_{i=1}^{n} w_{n i} a_{i} \rightarrow a$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** The third weight condition prints '$\sum_{i=1}^{n} |w_{ni}| < \infty$', which holds automatically for every fixed finite $n$ and does not suffice for the conclusion (for instance, $w_{n,n-1} = -n$, $w_{n,n} = n+1$, $w_{n,i} = 0$ for $i \leq n-2$, and $a_n = (-1)^n n^{-1/2} \rightarrow 0$). The Toeplitz Lemma requires the absolute row sums $\sum_{i=1}^{n} |w_{ni}|$ to be bounded uniformly in $n$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.5): Because $\sum_{i=1}^{n} |w_{ni}| < \infty$ holds trivially for every fixed finite $n$, the third hypothesis must be read as the *uniform* row-sum bound $C := \sup_{n \ge 1} \sum_{i=1}^{n} |w_{ni}| < \infty$ (see addendum; cf. Davidson (1994, Lemma 2.34), where row normalization also relaxes from $\sum_{i=1}^{n} w_{ni} = 1$ to $\lim_{n \to \infty} \sum_{i=1}^{n} w_{ni} = 1$), and assume $a_{n} \to a \in \mathbb{R}$ finite. *Proof*: Write $\sum_{i=1}^{n} w_{ni} a_{i} - a = \sum_{i=1}^{n} w_{ni}(a_{i} - a) + a(\sum_{i=1}^{n} w_{ni} - 1)$, where the second term vanishes identically when $\sum_{i=1}^{n} w_{ni} = 1$ (and tends to $0$ whenever $\sum_{i=1}^{n} w_{ni} \to 1$). Given $\epsilon > 0$, choose $N \ge 1$ such that $|a_{i} - a| \le \epsilon / (2(C + 1))$ for all $i > N$, set $B := \max_{1 \le i \le N} |a_{i} - a| \ge 0$, and use $\lim_{n \to \infty} w_{ni} = 0$ ($1 \le i \le N$) to choose $N^{\prime} \ge N$ such that $|w_{ni}| \le \epsilon / (2N(B + 1))$ for all $n \ge N^{\prime}$ and $1 \le i \le N$. Then for all $n \ge N^{\prime}$, $|\sum_{i=1}^{n} w_{ni}(a_{i} - a)| \le \sum_{i=1}^{N} |w_{ni}|\,|a_{i} - a| + \sum_{i=N+1}^{n} |w_{ni}|\,|a_{i} - a| \le N \cdot \frac{\epsilon B}{2N(B + 1)} + \frac{\epsilon}{2(C + 1)} \sum_{i=N+1}^{n} |w_{ni}| < \frac{\epsilon}{2} + \frac{\epsilon C}{2(C + 1)} < \epsilon$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 45-45; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L273-L285). Also: [`theorem_A_5_eventually`](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L207-L271)

---

### Theorem A.6

**Depends on:** Definition A.1, Definition A.5, Definition A.6

**Regime.** deterministic; sequence a_i such that sum_{i=1}^n i^{-1} a_i converges to a finite limit a as n -> infinity

**Delivers.** convergence n^{-1} sum_{i=1}^n a_i -> 0 as n -> infinity

**Statement.**
**Theorem A.6** **Kronecker Lemma**. If $\sum_{i=1}^{n} i^{-1} a_{i} \rightarrow a<\infty$ as $n \rightarrow \infty$ then $n^{-1} \sum_{i=1}^{n} a_{i} \rightarrow 0$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.6): Here \"$a < \infty$\" requires $a \in \mathbb{R}$ to be a *finite* real limit ($|a| < \infty$; for $a_{i} = -i$, $\sum_{i=1}^{n} i^{-1} a_{i} = -n \to -\infty$, while $n^{-1}\sum_{i=1}^{n} a_{i} = -(n + 1)/2 \not\to 0$), with arbitrary signed real terms $a_{i} \in \mathbb{R}$ (cf. Davidson (1994, Lemma 2.35), which states $x_{t} > 0$ although the Abel summation proof requires no sign restriction on $a_{i}$). *Proof*: Set $s_{0} := 0$ and $s_{i} := \sum_{j=1}^{i} j^{-1} a_{j}$ for $i \ge 1$, so $a_{i} = i(s_{i} - s_{i-1})$ and $s_{n} \to a \in \mathbb{R}$. Summation by parts (Abel's transformation) yields $\sum_{i=1}^{n} a_{i} = \sum_{i=1}^{n} i s_{i} - \sum_{i=1}^{n} i s_{i-1} = n s_{n} + \sum_{i=1}^{n-1} i s_{i} - \sum_{i=1}^{n-1} (i + 1) s_{i} = n s_{n} - \sum_{i=1}^{n-1} s_{i}$. Dividing by $n$ (for $n \ge 2$) gives $n^{-1}\sum_{i=1}^{n} a_{i} = s_{n} - \frac{n-1}{n}((n - 1)^{-1}\sum_{i=1}^{n-1} s_{i}) \to a - 1 \cdot a = 0$ by `Theorem A.4` (Cesàro Means). More generally (Davidson (1994, Lemma 2.35), fundamental to Kolmogorov's Strong Law of Large Numbers), for any positive non-decreasing sequence $0 < b_{1} \le b_{2} \le \cdots \uparrow \infty$ (positivity and monotonicity to $+\infty$ are essential: if $b_{i} \equiv 1$, $b_{n}^{-1}\sum_{i=1}^{n} a_{i} \to a \ne 0$ when $a \ne 0$), convergence of $s_{n} := \sum_{i=1}^{n} b_{i}^{-1} a_{i}$ to $a \in \mathbb{R}$ gives $\sum_{i=1}^{n} a_{i} = \sum_{i=1}^{n} b_{i}(s_{i} - s_{i-1}) = b_{n}s_{n} - \sum_{i=1}^{n-1}(b_{i+1} - b_{i})s_{i}$, so $b_{n}^{-1}\sum_{i=1}^{n} a_{i} = s_{n} - \sum_{i=1}^{n-1} w_{ni}s_{i} \to a - a = 0$ by the asymptotic-sum form of `Theorem A.5` applied to $w_{ni} := (b_{i+1} - b_{i})/b_{n} \ge 0$ ($1 \le i \le n - 1$, $w_{nn} := 0$), since $w_{ni} \to 0$ for each $i$ and $\sum_{i=1}^{n} |w_{ni}| = \sum_{i=1}^{n} w_{ni} = (b_{n} - b_{1})/b_{n} \in [0, 1]$ tends to $1$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 47-47; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L300-L330)

---

### Definition A.8

**Depends on:** none

**Statement.**
**Definition A.8** For a positive integer $n$, the **factorial** $n!$ is the product of all integers between 1 and $n$ :

$$
n!=n \times(n-1) \times \cdots \times 1=\prod_{i=1}^{n} i
$$

Furthermore, $0!=1$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 53-59; manuscript p. 373.

---

### Result (A.3 factorial recurrence)

**Depends on:** Definition A.8

**Regime.** deterministic; positive integer n

**Delivers.** factorial recurrence identity

**Statement.**
A simple recurrance property is $n!=n \times(n-1)!$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of factorial recurrence): Holds for every positive integer $n \in \mathbb{Z}_{\ge 1}$ (`Nat.factorial_succ` in `Mathlib`: $(m + 1)! = (m + 1) \cdot m!$ for $m \in \mathbb{N}$; at $n = 0$, $(n - 1)! = (-1)!$ is undefined). *Proof*: By `Definition A.8`, for $n = 1$ we have $1! = \prod_{i=1}^{1} i = 1 = 1 \times 1 = 1 \times 0!$; for any integer $n \ge 2$, splitting off the $i = n$ factor of the finite product gives $n! = \prod_{i=1}^{n} i = n \times \prod_{i=1}^{n-1} i = n \times (n - 1)!$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 61-61; manuscript p. 373.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L334-L338)

---

### Definition A.9

**Depends on:** none

**Statement.**
**Definition A.9** For a positive integer $n$, the **double factorial** $n!!$ is the product of every second positive integer up to $n$ :

$$
n!!=n \times(n-2) \times(n-4) \times \cdots=\prod_{i=0}^{\lceil n / 2\rceil-1}(n-2 i)
$$

Furthermore, $0!!=1$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 63-69; manuscript p. 373.

---

### Result (A.3 double factorial identities)

**Depends on:** Definition A.8, Definition A.9

**Regime.** deterministic; positive integers n and m

**Delivers.** product, recurrence, and factorial representations for even and odd double factorials

**Statement.**
For even $n$

$$
n!!=\prod_{i=1}^{n / 2} 2 i .
$$

For odd $n$

$$
n!!=\prod_{i=1}^{(n+1) / 2}(2 i-1) .
$$

The double factorial satisfies the recurrance property $n!!=n \times(n-2)!!$

The double factorial can be written in terms of the factorial as follows. For even and odd integers we have:

$$
\begin{aligned}
(2 m)!! & =2^{m} m! \\
(2 m-1)!! & =\frac{(2 m)!}{2^{m} m!}
\end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of double factorial identities): Exact integer domains and proofs from `Definition A.8` and `Definition A.9` (`Nat.doubleFactorial` in `Mathlib`; used for even standard normal moments $\mathbb{E}[Z^{2m}] = (2m - 1)!!$ in `Theorem 5.4`): (1) For any even integer $n = 2m$ with $m \ge 1$ (and at $m = 0$ under the empty-product convention $\prod_{i=1}^{0} 2i = 1 = 0!!$), $\lceil n/2 \rceil - 1 = m - 1$, and reindexing $j = m - i$ reverses $(2m)!! = \prod_{i=0}^{m-1}(2m - 2i) = \prod_{j=1}^{m} (2j)$. (2) For any positive odd integer $n = 2m - 1$ with $m \ge 1$, $\lceil (2m - 1)/2 \rceil - 1 = m - 1$, and reindexing $j = m - i$ gives $(2m - 1)!! = \prod_{i=0}^{m-1}(2m - 1 - 2i) = \prod_{j=1}^{m}(2j - 1)$. (3) Under `Definition A.9` (which defines $k!!$ only for integers $k \ge 0$), the recurrence $n!! = n \times (n - 2)!!$ (`Nat.doubleFactorial_add_two` in `Mathlib`) holds for all integers $n \ge 2$: at $n = 2$, $2!! = 2 = 2 \times 0!!$, while for $n \ge 3$ separating $i = 0$ and setting $k = i - 1$ (using $\lceil n/2 \rceil - 1 = \lceil (n - 2)/2 \rceil$) gives $n!! = n \prod_{k=0}^{\lceil (n-2)/2 \rceil - 1}((n - 2) - 2k) = n \times (n - 2)!!$ (extending to $n = 1$ requires adopting the convention $(-1)!! := 1$). (4) For $m \ge 0$, factoring $2$ out of each of the $m$ factors in $(2m)!! = \prod_{j=1}^{m}(2j)$ gives $(2m)!! = 2^{m}\prod_{j=1}^{m} j = 2^{m}m!$ (`Nat.doubleFactorial_two_mul`); for $m \ge 1$, partitioning $\{1, \dots, 2m\}$ into its $m$ even and $m$ odd elements gives $(2m)! = (\prod_{j=1}^{m} 2j)(\prod_{j=1}^{m}(2j - 1)) = 2^{m}m!(2m - 1)!!$, and dividing by $2^{m}m! > 0$ yields $(2m - 1)!! = (2m)!/(2^{m}m!)$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 71-92; manuscript p. 373.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L412-L425)

---

### Definition A.10

**Depends on:** Definition A.5, Definition A.6, Definition A.8

**Statement.**
**Definition A.10** The **exponential function** is $e^{x}=\exp (x)=\sum_{i=0}^{\infty} \frac{x^{i}}{i!}$

**Note (addendum).** Mathematical completion: Well-posedness of $\exp(x) = \sum_{i=0}^{\infty} x^{i}/i!$ for every $x \in \mathbb{R}$ (and $x \in \mathbb{C}$; `NormedSpace.exp` / `Real.exp` in `Mathlib`, Rudin (1976, Equation 8.1)) requires the power-series convention $x^{0} := 1$ at $x = 0$ (so $\exp(0) = 1/0! = 1$) together with global absolute convergence: for $x \ne 0$, setting $c_{i} := |x|^{i}/i! > 0$ gives $\lim_{i \to \infty} (c_{i+1}/c_{i}) = \lim_{i \to \infty} |x|/(i + 1) = 0 < 1$, so $\sum_{i=0}^{\infty} x^{i}/i!$ converges absolutely by item 2 of `Theorem A.3` (and converges uniformly on every compact interval $[-R, R]$ since $|x|^{i}/i! \le R^{i}/i!$ with $\sum_{i=0}^{\infty} R^{i}/i! < \infty$). Also note that $e^{x}$ is introduced here as synonymous notation for $\exp(x)$; once $e := \exp(1)$ and $\log(e) = 1$ are proved in `Theorem A.7` and `Theorem A.8`, this agrees with general real exponentiation $a^{x} := \exp(x \log a)$ (`Real.rpow_def_of_pos`) at $a = e$.

**Note.** The opening paragraph of the section introduces general exponentials $a^{x}$ and notes $e \simeq 2.718\ldots$. Section A.4 Exponential. Source passage: Appendix_A/Appendix_A.md, lines 98-98; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.7

**Depends on:** Definition A.1, Definition A.5, Definition A.6, Definition A.8, Definition A.10

**Regime.** deterministic; real arguments x, a, b in R

**Delivers.** series value of e, limit representation, algebraic laws, positivity, strict monotonicity, and convexity of exp(x)

**Statement.**
**Theorem A.7** **Properties of the exponential function**

1. $e=e^{0}=\exp (0)=\sum_{i=0}^{\infty} \frac{1}{i!}$
2. $\exp (x)=\lim _{n \rightarrow \infty}\left(1+\frac{x}{n}\right)^{n}$
3. $\left(e^{a}\right)^{b}=e^{a b}$
4. $e^{a+b}=e^{a} e^{b}$
5. $\exp (x)$ is strictly increasing on $\mathbb{R}$, everywhere positive, and convex.

**Proof.** Not proved in source.

**Note (printed slip).** Item 1 prints '$e = e^{0} = \exp(0) = \sum_{i=0}^{\infty} \frac{1}{i!}$'; read '$e = e^{1} = \exp(1) = \sum_{i=0}^{\infty} \frac{1}{i!}$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.7): Non-circular proofs of all five properties directly from `Definition A.10` for all $x, a, b \in \mathbb{R}$ (Rudin (1976, Theorem 8.6)): (1) Evaluating `Definition A.10` at $x = 1$ gives the corrected formula $e := e^{1} = \exp(1) = \sum_{i=0}^{\infty} 1/i!$ (see printed-slip note; $x = 0$ gives $\exp(0) = 1$). (4) (`Real.exp_add` in `Mathlib`) Since $\sum_{j=0}^{\infty} |a|^{j}/j!$ and $\sum_{k=0}^{\infty} |b|^{k}/k!$ converge absolutely, Cauchy's product theorem for absolutely convergent series (Rudin (1976, Theorem 3.50)) and the binomial theorem $(a + b)^{m} = \sum_{j=0}^{m} \binom{m}{j} a^{j} b^{m-j}$ give $\exp(a)\exp(b) = \sum_{m=0}^{\infty} (\sum_{j=0}^{m} \frac{a^{j}}{j!}\frac{b^{m-j}}{(m-j)!}) = \sum_{m=0}^{\infty} \frac{1}{m!}\sum_{j=0}^{m} \binom{m}{j} a^{j} b^{m-j} = \sum_{m=0}^{\infty} (a + b)^{m}/m! = \exp(a + b)$. (5) (`Real.exp_pos`, `Real.exp_strictMono`, `strictConvexOn_exp` in `Mathlib`) For $x > 0$, all series terms are positive so $\exp(x) > 1 + x > 1 > 0$; by item 4, $\exp(x)\exp(-x) = \exp(0) = 1$, whence $\exp(-x) = 1/\exp(x) > 0$, proving $\exp(x) > 0$ on $\mathbb{R}$. If $x < y$, then $y - x > 0$ gives $\exp(y) = \exp(x)\exp(y - x) > \exp(x)$ (strictly increasing). Moreover, $|\exp(h) - 1| \le \sum_{i=1}^{\infty} |h|^{i}/i! \le |h|\exp(|h|) \to 0$ as $h \to 0$ gives $|\exp(x + h) - \exp(x)| = \exp(x)|\exp(h) - 1| \to 0$ (continuity on $\mathbb{R}$), and $\frac{1}{2}(\exp(u) + \exp(v)) - \exp((u + v)/2) = \frac{1}{2}(\exp(u/2) - \exp(v/2))^{2} \ge 0$ (strictly $> 0$ for $u \ne v$) gives strict midpoint convexity: induction gives $\exp(\lambda u + (1 - \lambda)v) \le \lambda \exp(u) + (1 - \lambda)\exp(v)$ for dyadic rationals $\lambda = k/2^{m} \in [0, 1]$, continuity extends this to all $\lambda \in [0, 1]$, and for $u \ne v$, $\lambda \in (0, 1)$, choosing $\delta > 0$ with $[\lambda - \delta, \lambda + \delta] \subset [0, 1]$ and $z_{\pm} := (\lambda \pm \delta)u + (1 - \lambda \mp \delta)v$ gives $\exp(\lambda u + (1 - \lambda)v) = \exp((z_{-} + z_{+})/2) < \frac{1}{2}(\exp(z_{-}) + \exp(z_{+})) \le \lambda \exp(u) + (1 - \lambda)\exp(v)$ (strict convexity). (3) (`Real.exp_mul` in `Mathlib`) Induction on item 4 and $\exp(-a) = \exp(a)^{-1}$ give $(\exp(a))^{b} = \exp(ab)$ for $b \in \mathbb{Z}$, unique positive roots extend this to $b \in \mathbb{Q}$, and defining $u^{b} := \exp(b \log u)$ for $u > 0, b \in \mathbb{R}$ via `Definition A.11` gives $(\exp(a))^{b} = \exp(b \log(\exp(a))) = \exp(ab)$. (2) (`Real.tendsto_one_add_div_pow_exp` in `Mathlib`) By the binomial theorem, $(1 + x/n)^{n} = \sum_{i=0}^{n} \frac{x^{i}}{i!} c_{n,i}$ where $c_{n,i} := \prod_{k=0}^{i-1}(1 - k/n)$ satisfies $c_{n,i} \in (0, 1]$ for $0 \le i \le n$ and $\lim_{n \to \infty} c_{n,i} = 1$ for each fixed $i$; for any cutoff $M \ge 1$ and $n > M$, $0 \le 1 - c_{n,i} < 1$ ($0 \le i \le n$) yields $|\exp(x) - (1 + x/n)^{n}| = |\sum_{i=0}^{n} \frac{x^{i}}{i!}(1 - c_{n,i}) + \sum_{i=n+1}^{\infty} \frac{x^{i}}{i!}| \le \sum_{i=0}^{M} \frac{|x|^{i}}{i!}(1 - c_{n,i}) + \sum_{i=M+1}^{\infty} \frac{|x|^{i}}{i!}$, which is made $< \epsilon$ by choosing $M$ with tail $< \epsilon/2$ and then $n$ large so the finite sum is $< \epsilon/2$.

**Note.** Section A.4 Exponential. Source passage: Appendix_A/Appendix_A.md, lines 100-106; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L67-L76). Also: [`theorem_A_7_part1`](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L32-L40), [`theorem_A_7_part5`](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L60-L65)

---

### Definition A.11

**Depends on:** Definition A.10

**Statement.**
**Definition A.11** The **logarithm** is the function on $(0, \infty)$ which satisfies $\exp (\log (x))=x$, or equivalently $\log (\exp (x))=x$.

**Note (addendum).** Mathematical completion: Defining $\log : (0, \infty) \to \mathbb{R}$ as the inverse of $\exp$ (`Real.log` in `Mathlib`; Rudin (1976, Theorem 8.6)) requires verifying that $\exp : \mathbb{R} \to (0, \infty)$ is a bijection. By item 5 of `Theorem A.7`, $\exp$ maps $\mathbb{R}$ into $(0, \infty)$ and is strictly increasing (hence injective) and continuous; for $y > 0$, $\exp(y) > 1 + y \to +\infty$ as $y \to +\infty$ and $\exp(-y) = 1/\exp(y) < 1/(1 + y) \to 0$ as $y \to +\infty$, so for any $x \in (0, \infty)$ choosing $R > \max(x, 1/x)$ gives $\exp(-R) < x < \exp(R)$ and the Intermediate Value Theorem (Rudin (1976, Theorem 4.23)) yields $y \in (-R, R)$ with $\exp(y) = x$. Note also that the two defining identities have distinct domains: $\exp(\log(x)) = x$ (`Real.exp_log`) holds for all $x \in (0, \infty)$, whereas $\log(\exp(y)) = y$ (`Real.log_exp`) holds for all $y \in \mathbb{R}$.

**Note.** Throughout the book, '$\log$' denotes the natural logarithm (the inverse of $\exp$). Section A.5 Logarithm. Source passage: Appendix_A/Appendix_A.md, lines 112-112; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.8

**Depends on:** Definition A.10, Definition A.11

**Regime.** deterministic; positive real arguments a > 0, x > 0, and real exponent b

**Delivers.** product and power identities, values at 1 and e, strict monotonicity, and concavity of log(x)

**Statement.**
**Theorem A.8** **Properties of the logarithm**

1. $\log (a b)=\log (a)+\log (b)$
2. $\log \left(a^{b}\right)=b \log (a)$
3. $\log (1)=0$
4. $\log (e)=1$
5. $\log (x)$ is strictly increasing on $\mathbb{R}_{+}$ and concave.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.8): Implicit domain hypotheses are $a > 0, b > 0$ in item 1 (for $a, b < 0$, $\log(ab)$ is defined while $\log(a), \log(b)$ are not), $a > 0$ and $b \in \mathbb{R}$ in item 2 (with $a^{b} := \exp(b \log a)$), and $\mathbb{R}_{+} := (0, \infty)$ in item 5 (`Real.log_mul`, `Real.log_rpow`, `Real.log_one`, `Real.log_exp`, `Real.strictMonoOn_log`, and `strictConcaveOn_log_Ioi` in `Mathlib`; Rudin (1976, Theorem 8.6)). *Proofs* via `Theorem A.7` and `Definition A.11`: (1) $\exp(\log(a) + \log(b)) = \exp(\log(a))\exp(\log(b)) = ab = \exp(\log(ab))$, and injectivity of $\exp$ gives $\log(ab) = \log(a) + \log(b)$; (2) $\log(a^{b}) = \log(\exp(b \log a)) = b \log(a)$; (3) $\exp(0) = 1$ gives $\log(1) = 0$; (4) $\exp(1) = e$ gives $\log(e) = 1$; (5) if $0 < x < y$, strict monotonicity of $\exp$ prevents $\log(x) \ge \log(y)$ (else $x = \exp(\log x) \ge \exp(\log y) = y$), so $\log(x) < \log(y)$, and for $x, y > 0$ ($x \ne y$) and $\lambda \in (0, 1)$, strict convexity of $\exp$ (`Theorem A.7` item 5) at $u = \log x \ne v = \log y$ gives $\exp(\lambda u + (1 - \lambda)v) < \lambda x + (1 - \lambda)y$, to which applying strictly increasing $\log$ yields strict concavity $\lambda \log(x) + (1 - \lambda)\log(y) < \log(\lambda x + (1 - \lambda)y)$ (with equality at $x = y$ or $\lambda \in \{0, 1\}$). Strict concavity of $\log$ immediately yields the weighted AM–GM and Young inequalities (`hansen_2022_econometrics :: Result (Geometric Mean Inequality B.4)`), namely $uv \le u^{p}/p + v^{q}/q$ for $u, v \ge 0$ and $p, q > 1$ with $1/p + 1/q = 1$ (apply concavity of $\log$ to $u^{p}, v^{q} > 0$ with weights $1/p, 1/q$), while for any convex $\varphi : I \to \mathbb{R}$ on an interval $I$, supporting-line subgradient bounds yield Jensen's inequality (`Theorem 2.12`; `hansen_2022_econometrics :: Result (Jensen's Inequality B.2)` and `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)`).

**Note.** Section A.5 Logarithm. Source passage: Appendix_A/Appendix_A.md, lines 114-120; manuscript p. 374.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L111-L122). Also: [`theorem_A_8_part1`](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L80-L84), [`theorem_A_8_part5`](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L104-L109)

---

### Definition A.12

**Depends on:** none

**Statement.**
**Definition A.12** A function $f(x)$ is **continuous** at $x=c$ if for all $\epsilon>0$ there is some $\delta>0$ such that $\|x-c\| \leq \delta$ implies $\|f(x)-f(c)\| \leq \epsilon$.

**Note (addendum).** Mathematical completion: For a function $f : D \to \mathbb{R}^{m}$ on a subset $D \subseteq \mathbb{R}^{k}$ and a point $c \in D$ (with $\|\cdot\|$ denoting the Euclidean norm on $\mathbb{R}^{k}$ and $\mathbb{R}^{m}$, reducing to $|\cdot|$ when $k = m = 1$; `ContinuousWithinAt f D c` in `Mathlib`, Magnus and Neudecker (2019, Definition 5.1) and Rudin (1976, Definition 4.5)), the implication must be quantified over $x \in D$ satisfying $\|x - c\| \le \delta$; this subspace restriction is essential when $c$ is a boundary point of $D$, such as $c \in \{a, b\}$ for continuity on a closed interval $D = [a, b]$ in `Theorem A.14` and `Theorem A.16` (where continuity on compact $D$ implies boundedness, attainment of extrema, and uniform continuity; Bass (2024, Proposition 1.2) and Davidson (1994, Theorem 2.19)). Replacing the weak inequalities $\|x - c\| \le \delta$ and $\|f(x) - f(c)\| \le \epsilon$ by strict inequalities $<$ yields an equivalent definition.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 124-124; manuscript p. 374.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (4) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.13

**Depends on:** Definition A.1

**Statement.**
**Definition A.13** The **derivative** of $f(x)$, denoted $f^{\prime}(x)$ or $\frac{d}{d x} f(x)$, is

$$
\frac{d}{d x} f(x)=\lim _{h \rightarrow 0} \frac{f(x+h)-f(x)}{h} .
$$

A function $f(x)$ is **differentiable** if the derivative exists and is unique.

**Note (addendum).** Mathematical completion: Differentiability of $f$ at $x \in \mathbb{R}$ (`DifferentiableAt ℝ f x` / `HasDerivAt f L x` in `Mathlib`; Rudin (1976, Definition 5.1)) requires $f$ to be real-valued on an open neighborhood $(x - r, x + r)$ ($r > 0$) and requires the punctured limit $L := \lim_{h \to 0} (f(x + h) - f(x))/h$ to exist as a *finite* real number $L \in \mathbb{R}$: for every $\epsilon > 0$ there exists $\delta \in (0, r)$ such that $0 < |h| \le \delta$ implies $|(f(x + h) - f(x))/h - L| \le \epsilon$ (uniqueness of $L$ in $\mathbb{R}$ is then automatic by `Definition A.1`). Moreover, differentiability at $x$ implies continuity at $x$ (`Definition A.12`; `DifferentiableAt.continuousAt` in `Mathlib`, Rudin (1976, Theorem 5.2)), since $f(x + h) - f(x) = ((f(x + h) - f(x))/h) \cdot h \to f^{\prime}(x) \cdot 0 = 0$ as $h \to 0$ (whereas $f(x) = |x|$ is continuous at $0$ with distinct one-sided slopes $\pm 1$, hence not differentiable at $0$).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 126-132; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.14

**Depends on:** Definition A.1

**Statement.**
**Definition A.14** The **partial derivative** of $f(x, y)$ with respect to $x$ is

$$
\frac{\partial}{\partial x} f(x, y)=\lim _{h \rightarrow 0} \frac{f(x+h, y)-f(x, y)}{h} .
$$

**Note (addendum).** Mathematical completion: Requires $f$ to be defined on $(x - r, x + r) \times \{y\}$ for some $r > 0$ with a finite punctured limit in $\mathbb{R}$. Existence of all first partial derivatives at $(x, y)$ does not imply continuity (`Definition A.12`) or total Fréchet differentiability $f(\boldsymbol{z} + \boldsymbol{h}) - f(\boldsymbol{z}) = \mathrm{D}f(\boldsymbol{z})\boldsymbol{h} + o(\|\boldsymbol{h}\|)$ (`HasFDerivAt` in `Mathlib`; Magnus and Neudecker (2019, Definition 5.2) and Magnus and Neudecker (2019, Theorem 5.4)): for example, $f(x, y) = xy/(x^{2} + y^{2})$ for $(x, y) \ne (0, 0)$ and $f(0, 0) = 0$ has $\partial_{x} f(0, 0) = \partial_{y} f(0, 0) = 0$ yet is discontinuous at $(0, 0)$, whereas continuity of all first partial derivatives on an open neighborhood of $\boldsymbol{z}$ guarantees total Fréchet differentiability at $\boldsymbol{z}$ (Magnus and Neudecker (2019, Theorem 5.7); Rudin (1976, Theorem 9.21)). For $\boldsymbol{x} \in \mathbb{R}^{k}$, stacking partial derivatives into the column gradient $\frac{\partial}{\partial \boldsymbol{x}} h(\boldsymbol{x}) := (\partial h/\partial x_{1}, \dots, \partial h/\partial x_{k})^{\prime}$ (`hansen_2022_econometrics :: Definition (A.20 vector derivative)`) yields the linear and quadratic derivative rules $\frac{\partial}{\partial \boldsymbol{x}}(\boldsymbol{a}^{\prime}\boldsymbol{x}) = \frac{\partial}{\partial \boldsymbol{x}}(\boldsymbol{x}^{\prime}\boldsymbol{a}) = \boldsymbol{a}$ and $\frac{\partial}{\partial \boldsymbol{x}}(\boldsymbol{x}^{\prime}\boldsymbol{A}\boldsymbol{x}) = (\boldsymbol{A} + \boldsymbol{A}^{\prime})\boldsymbol{x}$ for $\boldsymbol{a} \in \mathbb{R}^{k}$ and $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, since $\frac{\partial}{\partial x_{m}}\sum_{i,j=1}^{k} a_{ij}x_{i}x_{j} = \sum_{j=1}^{k}(a_{mj} + a_{jm})x_{j}$ (`hansen_2022_econometrics :: Theorem A.6`; Magnus and Neudecker (2019, Section 9.9) and Magnus and Neudecker (2019, Section 9.10)).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 134-138; manuscript p. 375.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.9

**Depends on:** Definition A.13

**Regime.** deterministic; differentiable real-valued functions f(x) and g(x)

**Delivers.** chain rule formula for the derivative of f(g(x))

**Statement.**
**Theorem A.9** **Chain Rule of Differentiation**. For real-valued functions $f(x)$ and $g(x)$

$$
\frac{d}{d x} f(g(x))=f^{\prime}(g(x)) g^{\prime}(x) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.9): Assume $g : U \to \mathbb{R}$ is differentiable at $x \in U$ ($U \subseteq \mathbb{R}$ open) and $f : V \to \mathbb{R}$ is differentiable at $y := g(x) \in V$ ($V \subseteq \mathbb{R}$ open, with $g(U_{0}) \subseteq V$ on an open neighborhood $U_{0} \subseteq U$ of $x$; `HasDerivAt.comp` in `Mathlib`, Rudin (1976, Theorem 5.5)). *Proof* (avoiding division by $g(x + h) - g(x)$, which may vanish for arbitrarily small $h \ne 0$, e.g. $g(t) = t^{2}\sin(1/t)$ at $x = 0$): define $\varphi : V \to \mathbb{R}$ by $\varphi(t) := (f(t) - f(y))/(t - y) - f^{\prime}(y)$ for $t \ne y$ and $\varphi(y) := 0$. Differentiability of $f$ at $y$ (`Definition A.13`) implies $\lim_{t \to y} \varphi(t) = 0 = \varphi(y)$ ($\varphi$ is continuous at $y$), and $f(t) - f(y) = (f^{\prime}(y) + \varphi(t))(t - y)$ holds identically for every $t \in V$ including $t = y$. Setting $t = g(x + h)$ for small $h \ne 0$ ($x + h \in U_{0}$) gives $(f(g(x + h)) - f(g(x)))/h = (f^{\prime}(g(x)) + \varphi(g(x + h)))(g(x + h) - g(x))/h$; since $g$ is continuous at $x$ (`Definition A.13`), $g(x + h) \to y$ and $\varphi(g(x + h)) \to 0$ as $h \to 0$, yielding $f^{\prime}(g(x))g^{\prime}(x)$. More generally, for Fréchet-differentiable $\boldsymbol{g} : U \subseteq \mathbb{R}^{k} \to V \subseteq \mathbb{R}^{m}$ and $\boldsymbol{f} : V \to \mathbb{R}^{p}$, the Jacobian matrix of $\boldsymbol{f} \circ \boldsymbol{g}$ at $\boldsymbol{x}$ is $\mathrm{D}(\boldsymbol{f} \circ \boldsymbol{g})(\boldsymbol{x}) = \mathrm{D}\boldsymbol{f}(\boldsymbol{g}(\boldsymbol{x}))\,\mathrm{D}\boldsymbol{g}(\boldsymbol{x})$ (`HasFDerivAt.comp`; Magnus and Neudecker (2019, Theorem 5.8), used in the multivariate delta method).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 140-144; manuscript p. 375.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L126-L132)

---

### Theorem A.10

**Depends on:** Definition A.13

**Regime.** deterministic; differentiable real-valued functions u(x) and v(x) with v(x) != 0

**Delivers.** quotient rule formula for the derivative of u(x)/v(x)

**Statement.**
**Theorem A.10** **Derivative Rule of Differentiation**. For real-valued functions $u(x)$ and $v(x)$

$$
\frac{d}{d x} \frac{u(x)}{v(x)}=\frac{v(x) u^{\prime}(x)-u(x) v^{\prime}(x)}{v(x)^{2}} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.10): Despite the printed title \"Derivative Rule\", this is the **Quotient Rule** (`HasDerivAt.div` in `Mathlib`; Rudin (1976, Theorem 5.3)); it requires $u, v : U \to \mathbb{R}$ to be differentiable at $x \in U$ ($U \subseteq \mathbb{R}$ open) and $v(x) \ne 0$. *Proof*: Because $v$ is differentiable at $x$, $v$ is continuous at $x$ (`Definition A.13`), so $v(x) \ne 0$ gives $\delta > 0$ such that $(x - \delta, x + \delta) \subseteq U$ and $|v(x + h)| \ge |v(x)|/2 > 0$ for all $|h| \le \delta$. For $0 < |h| \le \delta$, the exact algebraic identity $\frac{u(x+h)/v(x+h) - u(x)/v(x)}{h} = \frac{v(x)\frac{u(x+h)-u(x)}{h} - u(x)\frac{v(x+h)-v(x)}{h}}{v(x+h)v(x)}$ holds; letting $h \to 0$ sends the numerator to $v(x)u^{\prime}(x) - u(x)v^{\prime}(x)$ and the denominator to $v(x)^{2} \ne 0$. Similarly, the companion **Product Rule** $(uv)^{\prime}(x) = u^{\prime}(x)v(x) + u(x)v^{\prime}(x)$ (`HasDerivAt.mul`, used in `Theorem A.18` and `Theorem A.21`) follows by letting $h \to 0$ in $\frac{u(x+h)v(x+h) - u(x)v(x)}{h} = u(x+h)\frac{v(x+h)-v(x)}{h} + v(x)\frac{u(x+h)-u(x)}{h}$.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 146-150; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L134-L141)

---

### Theorem A.11

**Depends on:** Definition A.13

**Regime.** deterministic; differentiable real-valued functions g(x) and f(x) and constants a, b

**Delivers.** linearity identity for differentiation

**Statement.**
**Theorem A.11** **Linearity of Differentiation**

$$
\frac{d}{d x}(a g(x)+b f(x))=a g^{\prime}(x)+b f^{\prime}(x) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.11): Assume $f, g : U \to \mathbb{R}$ are differentiable at $x \in U$ ($U \subseteq \mathbb{R}$ open) and $a, b \in \mathbb{R}$ are constants (`HasDerivAt.add` and `HasDerivAt.const_mul` in `Mathlib`; Rudin (1976, Theorem 5.3)). *Proof*: For small $h \ne 0$ with $x + h \in U$, $\frac{(ag(x+h) + bf(x+h)) - (ag(x) + bf(x))}{h} = a\frac{g(x+h) - g(x)}{h} + b\frac{f(x+h) - f(x)}{h}$; given $\epsilon > 0$, choosing $\delta > 0$ (`Definition A.13`) so that $0 < |h| \le \delta$ implies $|\frac{g(x+h)-g(x)}{h} - g^{\prime}(x)| \le \frac{\epsilon}{2(|a| + 1)}$ and $|\frac{f(x+h)-f(x)}{h} - f^{\prime}(x)| \le \frac{\epsilon}{2(|b| + 1)}$ yields $|\frac{(ag+bf)(x+h)-(ag+bf)(x)}{h} - (ag^{\prime}(x)+bf^{\prime}(x))| \le \frac{|a|}{|a|+1}\frac{\epsilon}{2} + \frac{|b|}{|b|+1}\frac{\epsilon}{2} < \epsilon$ by the triangle inequality.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 152-156; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L143-L148)

---

### Theorem A.12

**Depends on:** Definition A.1, Definition A.13

**Regime.** deterministic; real-valued functions f(x) and g(x) vanishing as x -> c

**Delivers.** equality of the limit of f(x)/g(x) and the limit of f'(x)/g'(x) as x -> c

**Statement.**
**Theorem A.12** **L'Hôpital's Rule**. For real-valued functions $f(x)$ and $g(x)$ such that $\lim _{x \rightarrow c} f(x)=0, \lim _{x \rightarrow c} g(x)=0$, and $\lim _{x \rightarrow c} \frac{f(x)}{g(x)}$ exists, then

$$
\lim _{x \rightarrow c} \frac{f(x)}{g(x)}=\lim _{x \rightarrow c} \frac{f^{\prime}(x)}{g^{\prime}(x)} .
$$

**Proof.** Not proved in source.

**Note (printed slip).** The hypothesis prints '$\lim_{x \rightarrow c} \frac{f(x)}{g(x)}$ exists'; read '$\lim_{x \rightarrow c} \frac{f^{\prime}(x)}{g^{\prime}(x)}$ exists'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.12): In addition to correcting the hypothesis to existence of $L := \lim_{x \to c} (f^{\prime}(x)/g^{\prime}(x)) \in [-\infty, +\infty]$ (see printed-slip note; the converse fails for $f(x) = x^{2}\sin(1/x)$ and $g(x) = x$ at $c = 0$, where $f(x)/g(x) \to 0$ while $f^{\prime}(x)/g^{\prime}(x) = 2x\sin(1/x) - \cos(1/x)$ has no limit), assume that $f, g$ are differentiable on $I \setminus \{c\}$ for an open interval $I \subseteq \mathbb{R}$ containing $c \in \mathbb{R}$ (or on $(R, \infty)$ / $(-\infty, -R)$ if $c = \pm\infty$) and that $g^{\prime}(x) \ne 0$ for all $x \in I \setminus \{c\}$ (`HasDerivAt.lhopital_zero_nhdsNE` in `Mathlib`; Rudin (1976, Theorem 5.13)). *Proof* for $c \in \mathbb{R}$: define $\tilde{f}, \tilde{g} : I \to \mathbb{R}$ equal to $f, g$ on $I \setminus \{c\}$ and $\tilde{f}(c) := \tilde{g}(c) := 0$; since differentiability implies continuity (`Definition A.13`) and $\lim_{t \to c} f(t) = \lim_{t \to c} g(t) = 0$, $\tilde{f}$ and $\tilde{g}$ are continuous on all of $I$. For any $x \in I$ with $x > c$ (the case $x < c$ is symmetric on $[x, c]$), $\tilde{g}(x) \ne 0$, else `Theorem A.14` on $[c, x] \subset I$ would give $\xi \in (c, x)$ with $g^{\prime}(\xi) = 0$. Applying `Theorem A.14` to $h(t) := \tilde{f}(t)\tilde{g}(x) - \tilde{g}(t)\tilde{f}(x)$ on $[c, x]$ (continuous on $[c, x]$, differentiable on $(c, x)$, with $h(c) = h(x) = 0$) yields $\xi_{x} \in (c, x)$ such that $0 = h^{\prime}(\xi_{x}) = f^{\prime}(\xi_{x})\tilde{g}(x) - g^{\prime}(\xi_{x})\tilde{f}(x)$ (Cauchy's Mean Value Theorem; Rudin (1976, Theorem 5.9)), whence $f(x)/g(x) = f^{\prime}(\xi_{x})/g^{\prime}(\xi_{x})$. As $x \to c$, $\xi_{x} \to c$, so $f(x)/g(x) \to L$. The rule also holds for $c = \pm\infty$ via $t = 1/x$ ($\frac{(f(1/t))^{\prime}}{(g(1/t))^{\prime}} = \frac{-t^{-2}f^{\prime}(1/t)}{-t^{-2}g^{\prime}(1/t)} = \frac{f^{\prime}(1/t)}{g^{\prime}(1/t)}$) and for the $\infty/\infty$ form $\lim_{x \to c} |g(x)| = \infty$ (Rudin (1976, Theorem 5.13)).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 158-162; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L150-L161). Also: [`theorem_A_12_atTop`](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L163-L173), [`theorem_A_12_atBot`](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L175-L185)

---

### Theorem A.13

**Depends on:** Definition A.10, Definition A.11, Definition A.13

**Regime.** deterministic; elementary real functions on their domains of differentiability

**Delivers.** closed-form derivatives of constants, powers, exponentials, and logarithms

**Statement.**
**Theorem A.13** **Common derivatives**

1. $\frac{d}{d x} c=0$
2. $\frac{d}{d x} x^{a}=a x^{a-1}$
3. $\frac{d}{d x} e^{x}=e^{x}$
4. $\frac{d}{d x} \log (x)=\frac{1}{x}$
5. $\frac{d}{d x} a^{x}=a^{x} \log (x)$.

**Proof.** Not proved in source.

**Note (printed slip).** Item 5 prints '$\frac{d}{dx} a^{x} = a^{x} \log(x)$'; read '$\frac{d}{dx} a^{x} = a^{x} \log(a)$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.13): Exact domains and non-circular proofs (`deriv_const`, `Real.hasDerivAt_rpow_const`, `Real.hasDerivAt_exp`, `Real.hasDerivAt_log` in `Mathlib`; Rudin (1976, Theorem 8.6)): (1) On $\mathbb{R}$, $(c - c)/h = 0 \to 0$. (3) On $\mathbb{R}$, item 4 of `Theorem A.7` and `Definition A.10` give $\frac{e^{x+h} - e^{x}}{h} - e^{x} = e^{x}\sum_{i=2}^{\infty} \frac{h^{i-1}}{i!}$ for $0 < |h| \le 1$, and $i! \ge 2(i - 2)!$ ($i \ge 2$) bounds $|\sum_{i=2}^{\infty} \frac{h^{i-1}}{i!}| \le \frac{|h|}{2}\sum_{m=0}^{\infty}\frac{|h|^{m}}{m!} = \frac{|h|}{2}e^{|h|} \le \frac{e}{2}|h| \to 0$. (4) On $(0, \infty)$, for $h \in (-x, \infty) \setminus \{0\}$ set $k(h) := \log(x + h) - \log(x) \ne 0$ (by injectivity in `Definition A.11`), so $e^{k(h)} - 1 = h/x$; for $|h| \le x/2$, $|e^{k(h)} - 1| = |h|/x \le 1/2$, and since $e^{u} - 1 \ge u$ for $u \ge 0$ while $1 - e^{u} \le 1/2 \implies e^{-u} \le 2 \implies |u| \le e^{-u} - 1 = e^{-u}(1 - e^{u}) \le 2|e^{u} - 1|$ for $u < 0$, we obtain $|k(h)| \le 2|h|/x \to 0$ as $h \to 0$, whence $\frac{\log(x+h) - \log(x)}{h} = \frac{1}{x}(\frac{e^{k(h)} - 1}{k(h)})^{-1} \to \frac{1}{x} \cdot 1^{-1} = \frac{1}{x}$ by item 3 at $0$ (moreover, $\frac{d}{dx}\log|x| = \frac{1}{x}$ on $\mathbb{R} \setminus \{0\}$ via `Theorem A.9` on $(-\infty, 0)$). (5) For $a > 0$ and $x \in \mathbb{R}$, writing $a^{x} = \exp(x \log a)$ and applying `Theorem A.9` and item 3 yields the corrected derivative $a^{x}\log(a)$ (see printed-slip note). (2) For general $a \in \mathbb{R}$ and $x > 0$, writing $x^{a} = \exp(a \log x)$ and applying `Theorem A.9` with items 3–4 gives $\exp(a \log x)(a/x) = a x^{a-1}$; for $a \in \mathbb{Z}_{\ge 1}$ the formula holds on all of $\mathbb{R}$ via the binomial expansion of $(x + h)^{a}$, for $a = 0$ on $\mathbb{R} \setminus \{0\}$ ($x^{0} = 1$), and for $a \in \mathbb{Z}_{< 0}$ on $\mathbb{R} \setminus \{0\}$ by `Theorem A.10`.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 164-170; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L218-L227). Also: [`theorem_A_13_part1`](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L187-L191), [`theorem_A_13_part5`](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L211-L216)

---

### Theorem A.14

**Depends on:** Definition A.12, Definition A.13

**Regime.** deterministic; real-valued function f continuous on [a, b] and differentiable on (a, b)

**Delivers.** existence of c in (a, b) with f'(c) = (f(b) - f(a)) / (b - a)

**Statement.**
**Theorem A.14** **Mean Value Theorem**. If $f(x)$ is continuous on $[a, b]$ and differentiable on $(a, b)$ then there exists a point $c \in(a, b)$ such that

$$
f^{\prime}(c)=\frac{f(b)-f(a)}{b-a} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.14): Requires $-\infty < a < b < \infty$ and $f$ to be real-valued (`exists_hasDerivAt_eq_slope` in `Mathlib`; Rudin (1976, Theorem 5.10) — the equality form fails for vector- or complex-valued functions, as $f(t) = (\cos t, \sin t)$ on $[0, 2\pi]$ satisfies $f(2\pi) - f(0) = (0, 0)$ while $\|f^{\prime}(t)\| = 1 \ne 0$ everywhere). *Proof*: Define $g(x) := f(x) - f(a) - \frac{f(b) - f(a)}{b - a}(x - a)$ on $[a, b]$. By `Definition A.12` and `Theorem A.11`, $g$ is continuous on the compact interval $[a, b]$, differentiable on $(a, b)$ with $g^{\prime}(x) = f^{\prime}(x) - \frac{f(b) - f(a)}{b - a}$, and satisfies $g(a) = g(b) = 0$. By Weierstrass's Extreme Value Theorem (Bass (2024, Proposition 1.2); Rudin (1976, Theorem 4.16)), $g$ attains its maximum $M$ and minimum $m$ on $[a, b]$. If $M = m = 0$, then $g \equiv 0$ and $g^{\prime}(c) = 0$ for every $c \in (a, b)$; otherwise either $M > 0$ or $m < 0$, so $g(a) = g(b) = 0$ forces $g$ to attain an extremum at an interior point $c \in (a, b)$. At an interior maximum $c$ (an interior minimum is symmetric), $(g(c + h) - g(c))/h \le 0$ for $h > 0$ and $\ge 0$ for $h < 0$ ($c + h \in (a, b)$), so letting $h \to 0$ gives $g^{\prime}(c) = 0$ (Fermat's theorem; Rudin (1976, Theorem 5.8)), i.e., $f^{\prime}(c) = (f(b) - f(a))/(b - a)$ (note that for $b < a$ with $f$ continuous on $[b, a]$ and differentiable on $(b, a)$, $f(b) = f(a) + f^{\prime}(c)(b - a)$ likewise holds for some $c \in (b, a)$). For multivariate scalar $f : U \subseteq \mathbb{R}^{k} \to \mathbb{R}$ Fréchet-differentiable on an open set containing the segment $\{\boldsymbol{a} + t(\boldsymbol{b} - \boldsymbol{a}) : t \in [0, 1]\}$, applying `Theorem A.14` and the multivariable chain rule (Magnus and Neudecker (2019, Theorem 5.8)) to $\phi(t) := f(\boldsymbol{a} + t(\boldsymbol{b} - \boldsymbol{a}))$ on $[0, 1]$ yields $\theta \in (0, 1)$ such that $f(\boldsymbol{b}) - f(\boldsymbol{a}) = \nabla f(\boldsymbol{a} + \theta(\boldsymbol{b} - \boldsymbol{a}))^{\prime}(\boldsymbol{b} - \boldsymbol{a})$ (Magnus and Neudecker (2019, Theorem 5.10)).

**Note.** The paragraph immediately following rewrites the identity in the additive form $f(b) = f(a) + f^{\prime}(c)(b - a)$. Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 174-178; manuscript p. 375.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L231-L238)

---

### Theorem A.15

**Depends on:** Definition A.1, Definition A.8, Definition A.13

**Regime.** deterministic; positive integer s and function f(x) that is s times differentiable at a

**Delivers.** s-th order Taylor polynomial expansion around a with Peano remainder r(x) = o((x - a)^s)

**Statement.**
**Theorem A.15** **Taylor's Theorem**. Let $s$ be a positive integer. If $f(x)$ is $s$ times differentiable at $a$, then there exists a function $r(x)$ such that

$$
f(x)=f(a)+f^{\prime}(a)(x-a)+\frac{f^{\prime \prime}(a)}{2}(x-a)^{2}+\cdots+\frac{f^{(s)}(a)}{s!}(x-a)^{s}+r(x)
$$

where

$$
\lim _{x \rightarrow a} \frac{r(x)}{(x-a)^{s}}=0 .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.15): Being \"$s$ times differentiable at $a$\" requires $f, f^{\prime}, \dots, f^{(s-1)}$ to exist on an open neighborhood $(a - \delta, a + \delta)$ ($\delta > 0$) while $f^{(s)}(a) \in \mathbb{R}$ need only exist at the single point $a$ (`taylor_isLittleO` in `Mathlib` covers only the stronger hypothesis that $f$ is $C^{s}$ on a convex neighborhood of $a$). *Proof* (Peano remainder): Define $r(x) := f(x) - \sum_{k=0}^{s} \frac{f^{(k)}(a)}{k!}(x - a)^{k}$ on $(a - \delta, a + \delta)$. For $s = 1$, $r(x)/(x - a) = (f(x) - f(a))/(x - a) - f^{\prime}(a) \to 0$ as $x \to a$ by `Definition A.13`. For $s \ge 2$, $r, r^{\prime}, \dots, r^{(s-1)}$ exist on $(a - \delta, a + \delta)$ (so $r, r^{\prime}, \dots, r^{(s-2)}$ are continuous on $(a - \delta, a + \delta)$ by `Definition A.13`), $r(a) = r^{\prime}(a) = \cdots = r^{(s-1)}(a) = 0$, and $r^{(s)}(a) = 0$. Fix $x \in (a - \delta, a + \delta) \setminus \{a\}$; applying `Theorem A.14` successively $(s - 1)$ times to $r, r^{\prime}, \dots, r^{(s-2)}$ between $a$ and the preceding intermediate point produces $x_{1}, \dots, x_{s-1}$ with $0 < |x_{s-1} - a| < \cdots < |x_{1} - a| < |x - a|$ and $|r(x)| = |r^{(s-1)}(x_{s-1})|\,|x_{s-2} - a|\cdots|x_{1} - a|\,|x - a| \le |r^{(s-1)}(x_{s-1})|\,|x - a|^{s-1}$. Dividing by $|x - a|^{s} > 0$ and using $|x_{s-1} - a|/|x - a| < 1$ gives $|r(x)/(x - a)^{s}| \le \frac{|r^{(s-1)}(x_{s-1}) - r^{(s-1)}(a)|}{|x_{s-1} - a|}\frac{|x_{s-1} - a|}{|x - a|} \le |\frac{r^{(s-1)}(x_{s-1}) - r^{(s-1)}(a)}{x_{s-1} - a}| \to |r^{(s)}(a)| = 0$ as $x \to a$. For multivariate $f : U \subseteq \mathbb{R}^{k} \to \mathbb{R}$ twice differentiable at an interior point $\boldsymbol{a} \in U$ (with symmetric Hessian $\nabla^{2}f(\boldsymbol{a})$ when $f$ is $C^{2}$ near $\boldsymbol{a}$ by Young's theorem, Magnus and Neudecker (2019, Theorem 6.4)), the second-order Peano Taylor expansion is $f(\boldsymbol{x}) = f(\boldsymbol{a}) + \nabla f(\boldsymbol{a})^{\prime}(\boldsymbol{x} - \boldsymbol{a}) + \frac{1}{2}(\boldsymbol{x} - \boldsymbol{a})^{\prime}\nabla^{2} f(\boldsymbol{a})(\boldsymbol{x} - \boldsymbol{a}) + o(\|\boldsymbol{x} - \boldsymbol{a}\|^{2})$ as $\boldsymbol{x} \to \boldsymbol{a}$ (Magnus and Neudecker (2019, Theorem 6.7)).

**Note.** The paragraph immediately following calls $r(x)$ the remainder and notes that it is of smaller order than $(x - a)^{s}$. Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 186-196; manuscript p. 376.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L357-L368)

---

### Theorem A.16

**Depends on:** Definition A.8, Definition A.12, Definition A.13

**Regime.** deterministic; positive integer s and function f with f^{(s-1)} continuous on [a, b] and differentiable on (a, b)

**Delivers.** s-th order Taylor expansion of f(b) around a with mean-value remainder evaluated at some c in (a, b)

**Statement.**
**Theorem A.16** **Taylor's Theorem, Mean-Value Form**. Let $s$ be a positive integer. If $f^{(s-1)}(x)$ is continuous on $[a, b]$ and differentiable on $(a, b)$, then there exists a point $c \in(a, b)$ such that

$$
f(b)=f(a)+f^{\prime}(a)(x-a)+\frac{f^{\prime \prime}(a)}{2}(b-a)^{2}+\cdots+\frac{f^{(s)}(c)}{s!}(b-a)^{s} .
$$

**Proof.** Not proved in source.

**Note (printed slip).** The displayed expansion prints '$f^{\prime}(a)(x-a)$' in the first-order term; read '$f^{\prime}(a)(b-a)$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.16): Assume $-\infty < a < b < \infty$ (a symmetric formula holds for $b < a$ with $c$ strictly between $a$ and $b$), $f, f^{\prime}, \dots, f^{(s-1)}$ exist and are continuous on $[a, b]$, and $f^{(s-1)}$ is differentiable on $(a, b)$ with derivative $f^{(s)}$ (`taylor_mean_remainder_lagrange` in `Mathlib`; Rudin (1976, Theorem 5.15)). *Proof* (reading the first-order term as $f^{\prime}(a)(b - a)$; see printed-slip note): define $K \in \mathbb{R}$ uniquely via $f(b) = \sum_{k=0}^{s-1} \frac{f^{(k)}(a)}{k!}(b - a)^{k} + \frac{K}{s!}(b - a)^{s}$ (since $b - a \ne 0$), and set $\varphi(t) := f(b) - \sum_{k=0}^{s-1} \frac{f^{(k)}(t)}{k!}(b - t)^{k} - \frac{K}{s!}(b - t)^{s}$ for $t \in [a, b]$. Then $\varphi$ is continuous on $[a, b]$ with $\varphi(a) = \varphi(b) = 0$, and on $(a, b)$ the product-rule derivatives $-\frac{d}{dt}(\frac{f^{(k)}(t)}{k!}(b - t)^{k}) = -\frac{f^{(k+1)}(t)}{k!}(b - t)^{k} + \frac{f^{(k)}(t)}{(k - 1)!}(b - t)^{k-1}$ ($1 \le k \le s - 1$) telescope with $-f^{\prime}(t)$ to give $\varphi^{\prime}(t) = -\frac{(b - t)^{s-1}}{(s - 1)!}(f^{(s)}(t) - K)$. By `Theorem A.14` applied to $\varphi$ on $[a, b]$, there exists $c \in (a, b)$ with $\varphi^{\prime}(c) = 0$; since $b - c > 0$, this forces $K = f^{(s)}(c)$. When $f^{(s)}$ is integrable on $[a, b]$, repeated integration by parts (`Theorem A.21`) yields the exact integral remainder $\frac{1}{(s - 1)!}\int_{a}^{b} (b - t)^{s-1} f^{(s)}(t)\,dt$ (`taylor_integral_remainder_of_absolutelyContinuous`), while for $f \in C^{2}(U)$ on convex $U \subseteq \mathbb{R}^{k}$, applying the $s = 2$ univariate formula to $t \mapsto f(\boldsymbol{a} + t(\boldsymbol{b} - \boldsymbol{a}))$ on $[0, 1]$ yields the multivariate Lagrange Taylor expansion $f(\boldsymbol{b}) = f(\boldsymbol{a}) + \nabla f(\boldsymbol{a})^{\prime}(\boldsymbol{b} - \boldsymbol{a}) + \frac{1}{2}(\boldsymbol{b} - \boldsymbol{a})^{\prime}\nabla^{2}f(\boldsymbol{a} + \theta(\boldsymbol{b} - \boldsymbol{a}))(\boldsymbol{b} - \boldsymbol{a})$ for some $\theta \in (0, 1)$ (Magnus and Neudecker (2019, Theorem 6.11)).

**Note.** Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 200-204; manuscript p. 376.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L380-L415)

---

### Definition A.15

**Depends on:** Definition A.5, Definition A.8, Definition A.13

**Statement.**
**Definition A.15** The **Taylor series expansion** of $f(x)$ at $a$ is

$$
\sum_{k=0}^{\infty} \frac{f^{(k)}(a)}{k!}(x-a)^{k} .
$$

**Note (addendum).** Mathematical completion: Forming the Taylor series at $a$ requires $f$ to be infinitely differentiable ($C^{\infty}$, `ContDiff ℝ ⊤` in `Mathlib`) on an open neighborhood of $a$, which suffices for the formal series to exist; the prose remark after `Definition A.16` that infinite differentiability is \"not a sufficient condition\" refers to *convergence of the Taylor series to $f(x)$* on a neighborhood of $a$. By `Theorem A.16`, the Taylor series at $a$ converges to $f(x)$ if and only if the remainder $r_{s}(x) = f(x) - \sum_{k=0}^{s} \frac{f^{(k)}(a)}{k!}(x - a)^{k} \to 0$ as $s \to \infty$; Cauchy's flat function $f(x) = \exp(-1/x^{2})$ for $x \ne 0$ and $f(0) = 0$ lies in $C^{\infty}(\mathbb{R})$ with $f^{(k)}(0) = 0$ for all $k \ge 0$ (Rudin (1976, Exercise 8.1)), so its Maclaurin series (`Definition A.16`) converges everywhere to $0$ yet fails to equal $f(x) > 0$ for every $x \ne 0$.

**Note.** Following Definition A.16, the text notes that infinite differentiability of $f(x)$ at $a$ is necessary but not sufficient for a Taylor series expansion to exist. Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 208-212; manuscript p. 376.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.16

**Depends on:** Definition A.15

**Statement.**
**Definition A.16** The **Maclaurin series expansion** of $f(x)$ is the Taylor series at $a=0$, thus

$$
\sum_{k=0}^{\infty} \frac{f^{(k)}(0)}{k!} x^{k} .
$$

**Note.** Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 214-218; manuscript p. 376.

---

### Definition (A.7 analytic function)

**Depends on:** Definition A.6

**Statement.**
A function $f(x)$ which equals a convergent power series over an interval is called **analytic** in this interval.

**Note (addendum).** Mathematical completion: In real analysis and `Mathlib` (`AnalyticOn ℝ f I`), a function $f : I \to \mathbb{R}$ on an open interval $I \subseteq \mathbb{R}$ is called **real analytic** on $I$ if locally around every point $a \in I$ there exist $r_{a} > 0$ and coefficients $(c_{k})_{k \ge 0}$ (necessarily $c_{k} = f^{(k)}(a)/k!$ by termwise differentiation; Rudin (1976, Theorem 8.1)) such that $f(x) = \sum_{k=0}^{\infty} c_{k}(x - a)^{k}$ for all $x \in (a - r_{a}, a + r_{a}) \cap I$. A function that is real analytic on an unbounded or large open interval $I$ need not equal a single global power series over all of $I$: for example, $f(x) = (1 + x^{2})^{-1}$ is real analytic on all of $\mathbb{R}$, whereas its Maclaurin series $\sum_{m=0}^{\infty} (-1)^{m} x^{2m}$ has radius of convergence $1$ and represents $f$ only on $(-1, 1)$ (unlike `Definition A.10`, whose series represents $\exp(x)$ globally on $\mathbb{R}$, and moment generating functions in `Theorem 2.17`, which are real analytic on the interior of their convergence strip).

**Note.** Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 221-221; manuscript p. 376.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.17

**Depends on:** Definition A.1, Definition A.5

**Statement.**
**Definition A.17** The **Riemann integral** of $f(x)$ over the interval $[a, b]$ is

$$
\int_{a}^{b} f(x) d x=\lim _{N \rightarrow \infty} \frac{1}{N} \sum_{i=1}^{N} f\left(a+\frac{i}{N}(b-a)\right) .
$$

The sum on the right is the sum of the areas of the rectangles of width $(b-a) / N$ approximating $f(x)$.

**Note (printed slip).** The displayed formula prints the prefactor '$\frac{1}{N}$' before the sum; read '$\frac{b-a}{N}$', matching the rectangle width $(b-a)/N$ stated in the following sentence.

**Note (addendum).** Mathematical completion: Even after replacing the prefactor $1/N$ with $(b - a)/N$ (see printed-slip note), the displayed limit is only the uniform right-endpoint Riemann sum, whose convergence is strictly weaker than Riemann integrability: Dirichlet's indicator $f = \mathbb{1}_{\mathbb{Q}}$ on $[0, 1]$ satisfies $f(i/N) = 1$ for all $i, N \ge 1$ so $\lim_{N \to \infty} N^{-1}\sum_{i=1}^{N} f(i/N) = 1$, yet $f$ is not Riemann integrable on $[0, 1]$ (its lower and upper Darboux sums are $0$ and $1$, and its Lebesgue integral is $0$; Bass (2024, Example 9.2)). Formally, a bounded function $f : [a, b] \to \mathbb{R}$ ($-\infty < a \le b < \infty$) is Riemann integrable with integral $I \in \mathbb{R}$ (Rudin (1976, Definition 6.1); Bass (2024, Section 9.1)) if for every $\epsilon > 0$ there exists $\delta > 0$ such that $|\sum_{i=1}^{m} f(t_{i})(x_{i} - x_{i-1}) - I| \le \epsilon$ for every tagged partition $a = x_{0} < \cdots < x_{m} = b$ of mesh $\max_{i}(x_{i} - x_{i-1}) \le \delta$ and tags $t_{i} \in [x_{i-1}, x_{i}]$. By Lebesgue's criterion (Bass (2024, Theorem 9.1)), a bounded function $f : [a, b] \to \mathbb{R}$ is Riemann integrable if and only if $f$ is continuous Lebesgue-almost everywhere on $[a, b]$, in which case its Riemann integral coincides with its Lebesgue integral (`intervalIntegral` in `Mathlib`) and the uniform right-endpoint sum $(b - a)N^{-1}\sum_{i=1}^{N} f(a + i(b - a)/N)$ converges to $I$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 225-231; manuscript p. 376.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.18

**Depends on:** Definition A.1, Definition A.5

**Statement.**
**Definition A.18** The **Riemann-Stieltijes** integral of $g(x)$ with respect to $f(x)$ over $[a, b]$ is

$$
\int_{a}^{b} g(x) d f(x)=\lim _{N \rightarrow \infty} \sum_{j=0}^{N-1} g\left(a+\frac{j}{N}(b-a)\right)\left(f\left(a+\frac{j+1}{N}(b-a)\right)-f\left(a+\frac{j}{N}(b-a)\right)\right) .
$$

The sum on the right is a weighted sum of the area of the rectangles weighted by the change in the function $f$.

**Note (addendum).** Mathematical completion: As in `Definition A.17`, true Riemann–Stieltjes integrability on $[a, b]$ (Rudin (1976, Definition 6.1)) requires convergence of $\sum_{j=0}^{m-1} g(t_{j})(f(x_{j+1}) - f(x_{j}))$ to a common finite limit across all tagged partitions $a = x_{0} < \cdots < x_{m} = b$ with $t_{j} \in [x_{j}, x_{j+1}]$ as $\max_{j}(x_{j+1} - x_{j}) \to 0$. Existence fails if $g$ and $f$ share a discontinuity point (for $g = f = \mathbb{1}_{[1/2, 1]}$ on $[0, 1]$, left-endpoint tags $t_{j} = x_{j}$ give $0$ while right-endpoint tags $t_{j} = x_{j+1}$ give $1$); a standard sufficient condition is that $g$ is continuous on $[a, b]$ and $f$ has bounded variation on $[a, b]$ ($\sup \sum_{j} |f(x_{j+1}) - f(x_{j})| < \infty$, decomposing $f = f_{1} - f_{2}$ as a difference of two non-decreasing functions via Jordan's theorem, Bass (2024, Lemma 14.10) and Davidson (1994, Theorem 2.20); Rudin (1976, Theorem 6.8)). In probability theory (`Definition 2.11`), when $f = F$ is a right-continuous non-decreasing cumulative distribution function (`Theorem 2.2`) that may have jump atoms and $g$ is Borel measurable (such as $g = \mathbb{1}_{(-\infty, c]}$), $\int_{-\infty}^{\infty} g(x)\,dF(x)$ is defined as the **Lebesgue–Stieltjes integral** $\int_{\mathbb{R}} g\,d\mu_{F}$ (`StieltjesFunction.measure` in `Mathlib`; Bass (2024, Section 5.3) and Davidson (1994, Example 4.2)) with respect to the unique Borel probability measure $\mu_{F}$ satisfying $\mu_{F}((u, v]) = F(v) - F(u)$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 233-239; manuscript p. 376.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.19

**Depends on:** Definition A.17

**Statement.**
**Definition A.19** The function $f(x)$ is **integrable** on $\mathscr{X}$ if $\int_{\mathscr{X}}|f(x)| d x<\infty$.

**Note (addendum).** Mathematical completion: In measure theory (`Theorem A.23`–`Theorem A.26`) and `Mathlib` (`MeasureTheory.Integrable`), integrability of $f : \mathscr{X} \to \mathbb{R}$ on a measure space $(\mathscr{X}, \mathcal{F}, \mu)$ ($f \in \mathcal{L}^{1}(\mu)$; Bass (2024, Section 7.2) and Davidson (1994, Section 4.1)) requires *both* $(\mathcal{F}, \mathcal{B}(\mathbb{R}))$-measurability (or $\mu$-a.e. strong measurability `AEStronglyMeasurable`) of $f$ *and* $\int_{\mathscr{X}} |f(x)|\,d\mu(x) < \infty$ (matching `Definition 2.23` for expectations): finiteness of $\int |f|$ alone does not imply measurability of $f$ (if $V \subset [0, 1]$ is a non-measurable Vitali set, Bass (2024, Section 5.4), $f = \mathbb{1}_{V} - \mathbb{1}_{[0,1] \setminus V}$ has $|f| \equiv 1 \in \mathcal{L}^{1}([0, 1])$ yet $f$ is neither Riemann nor Lebesgue integrable), and absolute integrability excludes conditionally convergent improper integrals such as $\lim_{R \to \infty} \int_{0}^{R} (\sin x)/x\,dx = \pi/2$ where $\int_{0}^{\infty} |\sin x|/x\,dx = \infty$ (compare the Cauchy distribution in `Result (3.13 Cauchy integer moments)`). Moreover, $|\int_{\mathscr{X}} f\,d\mu| \le \int_{\mathscr{X}} |f|\,d\mu$ (Bass (2024, Proposition 7.7)), and for $1 \le p < \infty$ setting $\|f\|_{p} := (\int_{\mathscr{X}} |f|^{p}\,d\mu)^{1/p}$, integrating Young's inequality (`Theorem A.8`) applied to $|f|/\|f\|_{p}$ and $|g|/\|g\|_{q}$ yields **Hölder's inequality** $\int_{\mathscr{X}} |fg|\,d\mu \le \|f\|_{p}\|g\|_{q}$ ($1/p + 1/q = 1$; Bass (2024, Proposition 15.1), `hansen_2022_econometrics :: Result (Hölder's Inequality B.31)`, with $p = q = 2$ giving Cauchy–Schwarz in `Theorem 2.14` and `hansen_2022_econometrics :: Result (Cauchy-Schwarz Inequality B.32)`), while applying Hölder's inequality to $|f + g|^{p} \le |f|\,|f + g|^{p-1} + |g|\,|f + g|^{p-1}$ yields **Minkowski's inequality** $\|f + g\|_{p} \le \|f\|_{p} + \|g\|_{p}$ (Bass (2024, Proposition 15.3); `Theorem 2.15` and `hansen_2022_econometrics :: Result (Minkowski's Inequality B.34)`).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 241-241; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem A.17

**Depends on:** Definition A.17

**Regime.** deterministic; integrable functions g(x) and f(x) on [a, b] and constants c, d

**Delivers.** linearity identity for definite integrals

**Statement.**
**Theorem A.17** **Linearity of Integration**

$$
\int_{a}^{b}(c g(x)+d f(x)) d x=c \int_{a}^{b} g(x) d x+d \int_{a}^{b} f(x) d x .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.17): Assume $f, g$ are Riemann integrable on $[a, b]$ ($-\infty < a \le b < \infty$; Rudin (1976, Theorem 6.12)) or Lebesgue integrable ($f, g \in \mathcal{L}^{1}(\mu)$ per `Definition A.19`, avoiding $\infty - \infty$; `MeasureTheory.integral_add` and `MeasureTheory.integral_smul` in `Mathlib`, Bass (2024, Theorem 7.4), Bass (2024, Proposition 7.5), and Davidson (1994, Theorem 4.7)), and $c, d \in \mathbb{R}$. *Proof*: (1) *Riemann setting*: For every tagged partition $\{(x_{i-1}, x_{i}, t_{i})\}_{i=1}^{m}$ of $[a, b]$, finite-sum distributivity gives $\sum_{i=1}^{m}(cg(t_{i}) + df(t_{i}))(x_{i} - x_{i-1}) = c\sum_{i=1}^{m} g(t_{i})(x_{i} - x_{i-1}) + d\sum_{i=1}^{m} f(t_{i})(x_{i} - x_{i-1})$, and letting $\max_{i}(x_{i} - x_{i-1}) \to 0$ yields linearity. (2) *Lebesgue setting*: For nonnegative simple functions $s = \sum_{i=1}^{m} \alpha_{i}\mathbb{1}_{A_{i}}$ and $t = \sum_{j=1}^{r} \beta_{j}\mathbb{1}_{B_{j}}$ (with disjoint partitions $\{A_{i}\}, \{B_{j}\}$ of $\mathscr{X}$), writing $s + t = \sum_{i,j}(\alpha_{i} + \beta_{j})\mathbb{1}_{A_{i} \cap B_{j}}$ and using finite additivity of $\mu$ gives $\int (s + t)\,d\mu = \int s\,d\mu + \int t\,d\mu$, and $\int \gamma s\,d\mu = \gamma \int s\,d\mu$ for $\gamma \ge 0$. Approximating nonnegative measurable $u, v \ge 0$ by non-decreasing simple sequences $0 \le s_{n} \uparrow u$, $0 \le t_{n} \uparrow v$ and applying `Theorem A.25` gives $\int (u + v)\,d\mu = \int u\,d\mu + \int v\,d\mu$. Finally, for $f, g \in \mathcal{L}^{1}(\mu)$, setting $h := f + g \in \mathcal{L}^{1}(\mu)$ ($|h| \le |f| + |g|$) gives $h^{+} - h^{-} = f^{+} - f^{-} + g^{+} - g^{-}$, i.e., $h^{+} + f^{-} + g^{-} = h^{-} + f^{+} + g^{+}$; integrating both nonnegative sides and subtracting finite integrals gives $\int (f + g)\,d\mu = \int f\,d\mu + \int g\,d\mu$, while checking $c \ge 0$ and $c < 0$ ($(cf)^{+} = (-c)f^{-}, (cf)^{-} = (-c)f^{+}$) gives $\int cf\,d\mu = c\int f\,d\mu$ (underpinning linearity of expectation in `Theorem 2.1` and `Theorem 2.5`).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 243-247; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L31-L38). Also: [`theorem_A_17_measure`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L40-L45)

---

### Theorem A.18

**Depends on:** Definition A.10, Definition A.11, Definition A.17

**Regime.** deterministic; elementary real functions on their domains

**Delivers.** indefinite antiderivative formulas for power, exponential, reciprocal, and logarithmic functions

**Statement.**
**Theorem A.18** **Common Integrals**

1. $\int x^{a} d x=\frac{1}{a+1} x^{a+1}+C$
2. $\int e^{x} d x=e^{x}+C$
3. $\int \frac{1}{x} d x=\log |x|+C$
4. $\int \log x=x \log x-x+C$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.18): Each indefinite-integral formula $\int h(x)\,dx = H(x) + C$ asserts that on any *connected* open interval $I$ in the domain of $h$, $H^{\prime}(x) = h(x)$ on $I$ and every antiderivative $\widetilde{H}$ on $I$ equals $H(x) + C$ for some constant $C \in \mathbb{R}$ (since $(\widetilde{H} - H)^{\prime} = 0$ on $I$ implies $(\widetilde{H} - H)(x) = (\widetilde{H} - H)(x_{0})$ by `Theorem A.14`). Exact domain restrictions and verifications via `Theorem A.13`: (1) requires $a \ne -1$ (omitted in the printed statement; at $a = -1$, $a + 1 = 0$ and item 3 applies instead) on $(0, \infty)$ for general real $a \ne -1$ (on all of $\mathbb{R}$ for $a \in \mathbb{Z}_{\ge 0}$, and on $(-\infty, 0)$ or $(0, \infty)$ separately for integers $a \le -2$), verified by $\frac{d}{dx}(\frac{1}{a+1}x^{a+1} + C) = \frac{a+1}{a+1}x^{a} = x^{a}$; (2) holds on $\mathbb{R}$ since $\frac{d}{dx}(e^{x} + C) = e^{x}$; (3) holds separately on $(-\infty, 0)$ and on $(0, \infty)$ (on the disconnected union $\mathbb{R} \setminus \{0\}$ the constants $C_{-}$ and $C_{+}$ on the two half-lines may differ), verified by $\frac{d}{dx}\log(x) = 1/x$ for $x > 0$ and $\frac{d}{dx}\log(-x) = (-1)/(-x) = 1/x$ for $x < 0$ via `Theorem A.9`; (4) (reading $\int \log x\,dx$ with differential $dx$) holds on $(0, \infty)$, verified by the product rule (`Theorem A.10`) $\frac{d}{dx}(x\log x - x + C) = 1 \cdot \log x + x(1/x) - 1 = \log x$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 249-254; manuscript p. 377.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L80-L92). Also: [`theorem_A_18_part1`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L47-L57), [`theorem_A_18_part4`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L72-L78)

---

### Theorem A.19

**Depends on:** Definition A.12, Definition A.13, Definition A.17

**Regime.** deterministic; continuous real-valued function f(x) on [a, b]

**Delivers.** differentiability of F(x) = int_a^x f(t) dt on (a, b) with F'(x) = f(x)

**Statement.**
**Theorem A.19** **First Fundamental Theorem of Calculus**. Let $f(x)$ be a continuous real-valued function on $[a, b]$ and define $F(x)=\int_{a}^{x} f(t) d t$. Then $F(x)$ has derivative $F^{\prime}(x)=f(x)$ for all $x \in(a, b)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.19): Assume $-\infty < a < b < \infty$ (`intervalIntegral.integral_hasStrictDerivAt_right` in `Mathlib`; Rudin (1976, Theorem 6.20), where one-sided derivatives $F^{\prime}_{+}(a) = f(a)$ and $F^{\prime}_{-}(b) = f(b)$ also hold at the endpoints). *Proof*: Continuity of $f$ on $[a, b]$ ensures $f$ is bounded and Riemann integrable on $[a, x]$ for every $x \in [a, b]$ (`Definition A.17`; Bass (2024, Theorem 9.1)). Fix $x \in (a, b)$ and $\epsilon > 0$; by `Definition A.12`, choose $\delta > 0$ with $(x - \delta, x + \delta) \subseteq (a, b)$ such that $|f(t) - f(x)| \le \epsilon$ whenever $|t - x| \le \delta$. For $0 < |h| \le \delta$, interval additivity of the integral ($\int_{a}^{x+h} f - \int_{a}^{x} f = \int_{x}^{x+h} f$, oriented so $\int_{x}^{x+h} f := -\int_{x+h}^{x} f$ when $h < 0$) and $\int_{x}^{x+h} 1\,dt = h$ give $\frac{F(x+h) - F(x)}{h} - f(x) = \frac{1}{h}\int_{x}^{x+h}(f(t) - f(x))\,dt$, so $|\frac{F(x+h) - F(x)}{h} - f(x)| \le \frac{1}{|h|}\int_{\min(x, x+h)}^{\max(x, x+h)} |f(t) - f(x)|\,dt \le \frac{1}{|h|} \cdot \epsilon|h| = \epsilon$, proving $F^{\prime}(x) = f(x)$ (justifying `Theorem 2.3` at continuity points of a density). More generally, for any Lebesgue-integrable $f \in \mathcal{L}^{1}([a, b])$, $F(x) = \int_{a}^{x} f(t)\,dt$ is absolutely continuous on $[a, b]$ and $F^{\prime}(x) = f(x)$ holds at every Lebesgue point of $f$, hence Lebesgue-almost everywhere on $(a, b)$ by Lebesgue's Differentiation Theorem (Bass (2024, Theorem 14.5)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 256-256; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L94-L106)

---

### Theorem A.20

**Depends on:** Definition A.13, Definition A.17

**Regime.** deterministic; real-valued function f(x) on [a, b] with antiderivative F'(x) = f(x)

**Delivers.** evaluation identity int_a^b f(x) dx = F(b) - F(a)

**Statement.**
**Theorem A.20** **Second Fundamental Theorem of Calculus**. Let $f(x)$ be a real-valued function on $[a, b]$ and $F(x)$ an antiderivative satisfying $F^{\prime}(x)=f(x)$. Then

$$
\int_{a}^{b} f(x) d x=F(b)-F(a) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.20): The literal statement omits essential integrability and regularity hypotheses without which it is false: (i) $F(x) = x^{2}\sin(1/x^{2})$ ($x \ne 0$), $F(0) = 0$, is differentiable everywhere on $[0, 1]$ with derivative $f = F^{\prime} \notin \mathcal{L}^{1}([0, 1])$ (and Volterra's function has a bounded everywhere-defined derivative $F^{\prime}$ that is discontinuous on a set of positive measure, hence not Riemann integrable by Bass (2024, Theorem 9.1)); (ii) in the Lebesgue setting, if $F^{\prime} = f$ holds only almost everywhere, continuity of $F$ does not suffice (the Cantor–Lebesgue singular function $F$ on $[0, 1]$ is continuous and non-decreasing with $F^{\prime} = 0$ a.e., yet $\int_{0}^{1} 0\,dx = 0 \ne 1 = F(1) - F(0)$; Bass (2024, Theorem 14.8) and Bass (2024, Section 14.3)). Exact valid regimes ($-\infty < a < b < \infty$; `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` in `Mathlib`): (1) *Riemann setting* (Rudin (1976, Theorem 6.21)): Assume $f$ is Riemann integrable on $[a, b]$, $F$ is continuous on $[a, b]$, and $F^{\prime}(x) = f(x)$ for all $x \in (a, b)$. For any partition $a = x_{0} < x_{1} < \cdots < x_{m} = b$, applying `Theorem A.14` to $F$ on each $[x_{i-1}, x_{i}]$ yields $t_{i} \in (x_{i-1}, x_{i})$ with $F(x_{i}) - F(x_{i-1}) = f(t_{i})(x_{i} - x_{i-1})$; summing telescopes to $F(b) - F(a) = \sum_{i=1}^{m} f(t_{i})(x_{i} - x_{i-1})$, and letting $\max_{i}(x_{i} - x_{i-1}) \to 0$ in `Definition A.17` yields $\int_{a}^{b} f(x)\,dx = F(b) - F(a)$. (2) *Lebesgue setting* (Bass (2024, Theorem 14.16)): Assume $F : [a, b] \to \mathbb{R}$ is **absolutely continuous** on $[a, b]$ (for every $\epsilon > 0$ there exists $\delta > 0$ such that $\sum_{j=1}^{m}(b_{j} - a_{j}) < \delta$ on disjoint subintervals implies $\sum_{j=1}^{m}|F(b_{j}) - F(a_{j})| < \epsilon$), so $F^{\prime} =: f \in \mathcal{L}^{1}([a, b])$ exists a.e. and $\int_{a}^{b} f(x)\,dx = F(b) - F(a)$ (which also holds whenever $F$ is differentiable *everywhere* on $[a, b]$ and $F^{\prime} \in \mathcal{L}^{1}([a, b])$; Rudin (1976, Theorem 11.35)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 258-262; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L108-L118)

---

### Theorem A.21

**Depends on:** Definition A.13, Definition A.17, Definition A.18

**Regime.** deterministic; differentiable real-valued functions u(x) and v(x)

**Delivers.** definite and indefinite integration-by-parts identities

**Statement.**
**Theorem A.21** **Integration by Parts**. For real-valued functions $u(x)$ and $v(x)$

$$
\int_{a}^{b} u(x) v^{\prime}(x) d x=u(b) v(b)-u(a) v(a)-\int_{a}^{b} u^{\prime}(x) v(x) d x .
$$

It is often written compactly as

$$
\int u d v=u v-\int v d u .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.21): Assume $-\infty < a < b < \infty$ and either (i) $u, v$ are continuous on $[a, b]$, differentiable on $(a, b)$, and $u^{\prime}, v^{\prime}$ are Riemann integrable on $[a, b]$ (e.g., $u, v \in C^{1}([a, b])$; Rudin (1976, Theorem 6.22)), or (ii) in the Lebesgue setting, $u$ and $v$ are absolutely continuous on $[a, b]$ (`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` in `Mathlib`; Bass (2024, Theorem 14.16), since boundedness of continuous $u, v$ on $[a, b]$ and $u^{\prime}, v^{\prime} \in \mathcal{L}^{1}([a, b])$ make $F := uv$ absolutely continuous with $uv^{\prime}, u^{\prime}v \in \mathcal{L}^{1}([a, b])$). *Proof*: Set $F(x) := u(x)v(x)$; by the product rule (`Theorem A.10`), $F^{\prime}(x) = u^{\prime}(x)v(x) + u(x)v^{\prime}(x)$ on $(a, b)$ (or a.e.), so `Theorem A.20` and `Theorem A.17` give $u(b)v(b) - u(a)v(a) = \int_{a}^{b} u^{\prime}(x)v(x)\,dx + \int_{a}^{b} u(x)v^{\prime}(x)\,dx$, which rearranges to the stated identity. For Riemann–Stieltjes integrals (`Definition A.18`), Abel summation of Riemann–Stieltjes sums yields the companion identity $\int_{a}^{b} u(x)\,dv(x) = u(b)v(b) - u(a)v(a) - \int_{a}^{b} v(x)\,du(x)$ whenever one of the two integrals exists (used in tail-integral expectation identities `Definition (2.26 positive and negative half-line integrals)`). For improper integrals over $(-\infty, \infty)$ or $(0, \infty)$ (as in `Theorem A.28` item 2 and `Theorem 5.4`), one applies the formula on $[A, B]$ and verifies that $\lim_{B \to b^{-}} u(B)v(B)$, $\lim_{A \to a^{+}} u(A)v(A)$, and one of the improper integrals converge finitely.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 264-274; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L120-L130)

---

### Theorem A.22

**Depends on:** Definition A.13, Definition A.14, Definition A.17

**Regime.** deterministic; differentiable limits a(x), b(x) and bivariate function f(x, t) differentiable in x

**Delivers.** Leibniz differentiation under the integral sign with variable or constant limits

**Statement.**
**Theorem A.22** **Leibniz Rule**. For real-valued functions $a(x), b(x)$, and $f(x, t)$

$$
\frac{d}{d x} \int_{a(x)}^{b(x)} f(x, t) d t=f(x, b(x)) \frac{d}{d x} b(x)-f(x, a(x)) \frac{d}{d x} a(x)+\int_{a(x)}^{b(x)} \frac{\partial}{\partial x} f(x, t) d t .
$$

When $a$ and $b$ are constants it simplifies to

$$
\frac{d}{d x} \int_{a}^{b} f(x, t) d t=\int_{a}^{b} \frac{\partial}{\partial x} f(x, t) d t .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.22): Interchanging $\frac{d}{dx}$ and $\int$ fails without domination even on compact intervals: for $f(x, t) = x^{3}t^{-2}e^{-x^{2}/t}$ on $t \in (0, 1]$ and $f(x, 0) = 0$, substituting $u = x^{2}/t$ ($du = -x^{2}t^{-2}\,dt$ for $x \ne 0$) gives $\int_{0}^{1} f(x, t)\,dt = x\int_{x^{2}}^{\infty} e^{-u}\,du = x e^{-x^{2}}$ for all $x \in \mathbb{R}$, whose derivative at $x = 0$ is $1$, whereas $\partial_{x} f(0, t) = 0$ for every $t \in [0, 1]$ gives $\int_{0}^{1} \partial_{x} f(0, t)\,dt = 0 \ne 1$. Exact hypotheses and proofs: (1) *Measure-theoretic differentiation under the integral sign* (`hasDerivAt_integral_of_dominated_loc_of_deriv_le` in `Mathlib`): On any measure space $(\mathscr{T}, \mathcal{F}, \mu)$ (including unbounded intervals in `Theorem 2.17`, `Theorem 2.18`, and `Definition A.20`), let $U \subseteq \mathbb{R}$ be open and $x_{0} \in U$, and assume $t \mapsto f(x, t)$ lies in $\mathcal{L}^{1}(\mu)$ for all $x \in U$, and that for $\mu$-a.e. $t$, for all $x \in U$, $\partial_{x} f(x, t)$ exists and $|\partial_{x} f(x, t)| \le g(t)$, with $g \in \mathcal{L}^{1}(\mu)$ (`Definition A.19`). For any sequence $h_{n} \to 0$ ($h_{n} \ne 0$, $x_{0} + h_{n} \in U$), `Theorem A.14` gives $\xi_{n}(t)$ strictly between $x_{0}$ and $x_{0} + h_{n}$ such that $|\frac{f(x_{0}+h_{n}, t) - f(x_{0}, t)}{h_{n}}| = |\partial_{x} f(\xi_{n}(t), t)| \le g(t) \in \mathcal{L}^{1}(\mu)$; since these measurable difference quotients converge $\mu$-a.e. to $\partial_{x} f(x_{0}, t)$, `Theorem A.26` (Bass (2024, Theorem 7.9)) yields $\partial_{x} f(x_{0}, \cdot) \in \mathcal{L}^{1}(\mu)$ and $\frac{d}{dx}\big|_{x=x_{0}} \int_{\mathscr{T}} f(x, t)\,d\mu(t) = \int_{\mathscr{T}} \partial_{x} f(x_{0}, t)\,d\mu(t)$. (2) *Variable limits* (Rudin (1976, Theorem 9.42)): Assume $a, b : U \to J$ ($U, J \subseteq \mathbb{R}$ open intervals) are differentiable at $x_{0} \in U$ and both $f$ and $\partial_{x} f$ are jointly continuous on $U \times J$. On a compact subrectangle $K_{1} \times K_{2} \subset U \times J$ whose interior contains $\{x_{0}\} \times [\min(a(x_{0}), b(x_{0})), \max(a(x_{0}), b(x_{0}))]$, $\partial_{x} f$ is bounded ($|\partial_{x}f| \le M$ by Bass (2024, Proposition 1.2)), so $G(x, u, v) := \int_{u}^{v} f(x, t)\,dt$ has continuous partial derivatives $\partial_{x} G(x, u, v) = \int_{u}^{v} \partial_{x} f(x, t)\,dt$ (by (1) with constant majorant $M$ on $K_{2}$ and uniform continuity of $\partial_{x}f$ on $K_{1} \times K_{2}$), $\partial_{v} G(x, u, v) = f(x, v)$, and $\partial_{u} G(x, u, v) = -f(x, u)$ (by `Theorem A.19`). By Magnus and Neudecker (2019, Theorem 5.7) and Magnus and Neudecker (2019, Theorem 5.8), $G$ is Fréchet-differentiable and the multivariable chain rule applied to $x \mapsto G(x, a(x), b(x))$ at $x_{0}$ yields $f(x_{0}, b(x_{0}))b^{\prime}(x_{0}) - f(x_{0}, a(x_{0}))a^{\prime}(x_{0}) + \int_{a(x_{0})}^{b(x_{0})} \partial_{x} f(x_{0}, t)\,dt$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 276-286; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L285-L306). Also: [`theorem_A_22_var_limits`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L261-L283), [`theorem_A_22_const_limits`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L151-L166), [`theorem_A_22_const_limits_measure`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L132-L149)

---

### Theorem A.23

**Depends on:** Definition A.17, Definition A.19

**Regime.** deterministic; integrable bivariate function f(x, y) on X x Y

**Delivers.** interchange of order of iterated integration

**Statement.**
**Theorem A.23** **Fubini's Theorem**. If $f(x, y)$ is integrable then

$$
\int_{\mathscr{Y}} \int_{\mathscr{X}} f(x, y) d x d y=\int_{\mathscr{X}} \int_{\mathscr{Y}} f(x, y) d y d x .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.23): Requires $(\mathscr{X}, \mathcal{A}, \mu)$ and $(\mathscr{Y}, \mathcal{B}, \nu)$ to be $\sigma$-finite measure spaces, $f : \mathscr{X} \times \mathscr{Y} \to \mathbb{R}$ to be $(\mathcal{A} \otimes \mathcal{B})$-measurable, and $f$ to be *jointly* integrable on the product space, $\iint_{\mathscr{X} \times \mathscr{Y}} |f(x, y)|\,d(\mu \otimes \nu) < \infty$ (`Definition A.19`; `MeasureTheory.integral_prod` in `Mathlib`, Bass (2024, Theorem 11.3) and Davidson (1994, Theorem 4.22)). Omitting $\sigma$-finiteness fails (on $[0, 1]^{2}$ with Lebesgue measure $\mu$, counting measure $\nu$, and $f = \mathbb{1}_{\{x=y\}}$, the iterated integrals are $0$ and $1$), and omitting joint $\mathcal{L}^{1}(\mu \otimes \nu)$ integrability fails even when both iterated integrals exist finitely (on $(0, 1)^{2}$, $f(x, y) = (x^{2} - y^{2})/(x^{2} + y^{2})^{2} = \partial_{x}(-x/(x^{2} + y^{2}))$ has $\int_{0}^{1}(\int_{0}^{1} f\,dx)\,dy = -\pi/4 \ne +\pi/4 = \int_{0}^{1}(\int_{0}^{1} f\,dy)\,dx$ because $\iint_{(0,1)^{2}} |f|\,dx\,dy = \infty$). Companion **Tonelli's Theorem** (`MeasureTheory.lintegral_prod` in `Mathlib`; Bass (2024, Theorem 11.3) and Davidson (1994, Theorem 4.21)): if $f : \mathscr{X} \times \mathscr{Y} \to [0, \infty]$ is $(\mathcal{A} \otimes \mathcal{B})$-measurable on $\sigma$-finite spaces, then without prior integrability both iterated integrals exist and equal $\iint_{\mathscr{X} \times \mathscr{Y}} f\,d(\mu \otimes \nu) \in [0, \infty]$ (giving the standard criterion $\int_{\mathscr{Y}}(\int_{\mathscr{X}} |f|\,d\mu)\,d\nu < \infty \implies f \in \mathcal{L}^{1}(\mu \otimes \nu)$). *Complete proof*: (1) Assume first $\mu(\mathscr{X}) < \infty$ and $\nu(\mathscr{Y}) < \infty$ (Davidson (1994, Lemma 4.20)). The measurable rectangles $\mathcal{P} := \{A \times B : A \in \mathcal{A}, B \in \mathcal{B}\}$ form a $\pi$-system generating $\mathcal{A} \otimes \mathcal{B}$. Let $\mathcal{L}$ be the collection of $E \in \mathcal{A} \otimes \mathcal{B}$ such that $y \mapsto \mu(E^{y})$ ($E^{y} := \{x : (x, y) \in E\} \in \mathcal{A}$) is $\mathcal{B}$-measurable, $x \mapsto \nu(E_{x})$ ($E_{x} := \{y : (x, y) \in E\} \in \mathcal{B}$) is $\mathcal{A}$-measurable, and $\int_{\mathscr{Y}} \mu(E^{y})\,d\nu(y) = (\mu \otimes \nu)(E) = \int_{\mathscr{X}} \nu(E_{x})\,d\mu(x)$. For $E = A \times B \in \mathcal{P}$, $\mu(E^{y}) = \mu(A)\mathbb{1}_{B}(y)$ and $\nu(E_{x}) = \nu(B)\mathbb{1}_{A}(x)$ give $\mu(A)\nu(B) = (\mu \otimes \nu)(A \times B)$, so $\mathcal{P} \subseteq \mathcal{L}$ and $\mathscr{X} \times \mathscr{Y} \in \mathcal{L}$; for $E \subseteq F$ in $\mathcal{L}$, finiteness of $\mu, \nu$ gives $\mu((F \setminus E)^{y}) = \mu(F^{y}) - \mu(E^{y})$ and closes $\mathcal{L}$ under proper differences by `Theorem A.17`; for $E_{n} \uparrow E$ with $E_{n} \in \mathcal{L}$, continuity of measure from below and `Theorem A.25` close $\mathcal{L}$ under countable increasing unions. By Dynkin's $\pi$-$\lambda$ theorem (Davidson (1994, Theorem 1.27)), $\mathcal{L} = \mathcal{A} \otimes \mathcal{B}$. (2) For $\sigma$-finite $\mu, \nu$, choose $X_{m} \uparrow \mathscr{X}$ ($X_{m} \in \mathcal{A}, \mu(X_{m}) < \infty$) and $Y_{m} \uparrow \mathscr{Y}$ ($Y_{m} \in \mathcal{B}, \nu(Y_{m}) < \infty$), apply (1) to the finite measures $\mu(\cdot \cap X_{m}), \nu(\cdot \cap Y_{m})$, and let $m \to \infty$ via `Theorem A.25` twice to establish the identity on indicators $\mathbb{1}_{E}$ for all $E \in \mathcal{A} \otimes \mathcal{B}$. (3) `Theorem A.17` extends the identity to nonnegative $(\mathcal{A} \otimes \mathcal{B})$-measurable simple functions $s_{n}$, and choosing $0 \le s_{n} \uparrow f$ and applying `Theorem A.25` twice proves Tonelli's theorem for all measurable $f \ge 0$. (4) For $f \in \mathcal{L}^{1}(\mu \otimes \nu)$, decompose $f = f^{+} - f^{-}$ with $0 \le f^{\pm} \le |f|$; by (3), $g^{\pm}(y) := \int_{\mathscr{X}} f^{\pm}(x, y)\,d\mu(x)$ are $\mathcal{B}$-measurable with $\int_{\mathscr{Y}} g^{\pm}\,d\nu = \iint f^{\pm}\,d(\mu \otimes \nu) < \infty$, so $N := \{y : g^{+}(y) = \infty \text{ or } g^{-}(y) = \infty\} \in \mathcal{B}$ has $\nu(N) = 0$. For $y \notin N$, $f(\cdot, y) \in \mathcal{L}^{1}(\mu)$ with $\int_{\mathscr{X}} f(x, y)\,d\mu(x) = g^{+}(y) - g^{-}(y)$ (setting the integrand to $0$ on the $\nu$-null set $N$), and subtracting the finite Tonelli identities for $f^{+}$ and $f^{-}$ via `Theorem A.17` yields $\int_{\mathscr{Y}}(\int_{\mathscr{X}} f\,d\mu)\,d\nu = \iint f\,d(\mu \otimes \nu) = \int_{\mathscr{X}}(\int_{\mathscr{Y}} f\,d\nu)\,d\mu$ (justifying `Theorem 4.1`, `Theorem 4.5`, and `Theorem A.27`).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 288-292; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L308-L315). Also: [`theorem_A_23_tonelli`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L317-L323)

---

### Theorem A.24

**Depends on:** Definition A.3, Definition A.17

**Regime.** deterministic; sequence of non-negative functions f_n

**Delivers.** inequality int liminf f_n(x) dx <= liminf int f_n(x) dx

**Statement.**
**Theorem A.24** **Fatou's Lemma**. If $f_{n}$ is a sequence of non-negative functions then

$$
\int \liminf _{n \rightarrow \infty} f_{n}(x) d x \leq \liminf _{n \rightarrow \infty} \int f_{n}(x) d x .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.24): This is a Lebesgue-integral theorem on a measure space $(\mathscr{X}, \mathcal{F}, \mu)$ (`MeasureTheory.lintegral_liminf_le` in `Mathlib`; Bass (2024, Theorem 7.8) and Davidson (1994, Lemma 4.11)), requiring each $f_{n} : \mathscr{X} \to [0, \infty]$ to be $(\mathcal{F}, \mathcal{B}([0, \infty]))$-measurable and $f_{n} \ge 0$ $\mu$-a.e. (more generally $f_{n} \ge -h$ $\mu$-a.e. for a fixed nonnegative $h \in \mathcal{L}^{1}(\mu)$, proved by applying the nonnegative case to $f_{n} + h \ge 0$ and subtracting $\int h\,d\mu < \infty$). Nonnegativity (or an $\mathcal{L}^{1}(\mu)$ lower bound) cannot be dropped: for $f_{n} = -\mathbb{1}_{[n, n+1]}$ on $\mathbb{R}$, $\int_{-\infty}^{\infty} \liminf_{n \to \infty} f_{n}(x)\,dx = 0 > -1 = \liminf_{n \to \infty} \int_{-\infty}^{\infty} f_{n}(x)\,dx$, while $f_{n} = \mathbb{1}_{[n, n+1]} \ge 0$ shows strict inequality $0 < 1$ can occur. *Proof* via `Theorem A.25`: define $g_{n}(x) := \inf_{m \ge n} f_{m}(x)$; each $g_{n}$ is measurable with $0 \le g_{n} \le g_{n+1}$ and $g_{n}(x) \uparrow \liminf_{n \to \infty} f_{n}(x)$ by `Definition A.3`. For every $m \ge n$, $g_{n} \le f_{m}$ gives $\int g_{n}\,d\mu \le \int f_{m}\,d\mu$ (Bass (2024, Proposition 7.5)), so $\int g_{n}\,d\mu \le \inf_{m \ge n} \int f_{m}\,d\mu$; letting $n \to \infty$ and applying `Theorem A.25` to $(g_{n})$ yields $\int \liminf_{n \to \infty} f_{n}\,d\mu = \lim_{n \to \infty} \int g_{n}\,d\mu \le \liminf_{n \to \infty} \int f_{n}\,d\mu$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 294-298; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L325-L331)

---

### Theorem A.25

**Depends on:** Definition A.1, Definition A.17

**Regime.** deterministic; increasing sequence of functions f_n(x) converging pointwise to f(x)

**Delivers.** convergence of integrals int f_n(x) dx -> int f(x) dx as n -> infinity

**Statement.**
**Theorem A.25** **Monotone Convergence Theorem**. If $f_{n}(x)$ is an increasing sequence of functions which converges pointwise to $f(x)$ then $\int f_{n}(x) d x \rightarrow \int f(x) d x$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.25): The literal statement omits nonnegativity (or an integrable lower bound) and measurability, without which it is false: on $\mathbb{R}$, $f_{n} = -\mathbb{1}_{[n, \infty)}$ (or $f_{n} = -(1/n)\mathbb{1}_{[0, \infty)}$ in Bass (2024, Example 7.2)) satisfies $f_{1} \le f_{2} \le \cdots$ and $f_{n}(x) \uparrow 0$ pointwise everywhere, yet $\int f_{n}(x)\,dx = -\infty \not\to 0 = \int 0\,dx$, while for Riemann integrals on $[0, 1]$ enumerating $\mathbb{Q} \cap [0, 1] = \{q_{1}, q_{2}, \dots\}$ and setting $f_{n} = \mathbb{1}_{\{q_{1}, \dots, q_{n}\}} \uparrow \mathbb{1}_{\mathbb{Q} \cap [0, 1]}$ fails because the pointwise limit is not Riemann integrable (`Definition A.17`; Bass (2024, Example 9.2)). Exact Lebesgue statement and proof (`MeasureTheory.lintegral_iSup` in `Mathlib`; Bass (2024, Theorem 7.1), Davidson (1994, Theorem 4.5), and Davidson (1994, Corollary 4.9)): on a measure space $(\mathscr{X}, \mathcal{F}, \mu)$, let $(f_{n})_{n \ge 1}$ be measurable functions with $0 \le f_{1} \le f_{2} \le \cdots$ $\mu$-a.e. and $f_{n} \uparrow f$ $\mu$-a.e. in $[0, \infty]$ (or $f_{1} \ge -h$ $\mu$-a.e. with $h \in \mathcal{L}^{1}(\mu)$, proved by shifting $f_{n} + h \ge 0$). Modifying $(f_{n})$ and $f$ to $0$ on the $\mu$-null exceptional set leaves all integrals unchanged (Bass (2024, Proposition 7.5)), so assume $0 \le f_{n}(x) \le f_{n+1}(x) \uparrow f(x)$ everywhere. Monotonicity gives $\int f_{n}\,d\mu \le \int f_{n+1}\,d\mu \le \int f\,d\mu$, so $L := \lim_{n \to \infty} \int f_{n}\,d\mu \le \int f\,d\mu$ in $[0, \infty]$. Conversely, for any nonnegative simple measurable function $s = \sum_{j=1}^{m} \alpha_{j}\mathbb{1}_{E_{j}} \le f$ and any $c \in (0, 1)$, the measurable sets $A_{n} := \{x \in \mathscr{X} : f_{n}(x) \ge c s(x)\}$ satisfy $A_{1} \subseteq A_{2} \subseteq \cdots$ and $\bigcup_{n=1}^{\infty} A_{n} = \mathscr{X}$ (since if $s(x) = 0$ then $x \in A_{1}$, while if $s(x) > 0$ then $f(x) \ge s(x) > cs(x)$ implies $f_{n}(x) \ge cs(x)$ for large $n$); continuity of $\mu$ from below gives $L \ge \lim_{n \to \infty} \int_{A_{n}} f_{n}\,d\mu \ge c \lim_{n \to \infty} \sum_{j=1}^{m} \alpha_{j}\mu(E_{j} \cap A_{n}) = c\sum_{j=1}^{m} \alpha_{j}\mu(E_{j}) = c\int s\,d\mu$. Letting $c \uparrow 1$ and taking the supremum over all simple $0 \le s \le f$ gives $L \ge \int f\,d\mu$, hence $\lim_{n \to \infty} \int f_{n}\,d\mu = \int f\,d\mu$ (also yielding termwise series integration $\int \sum_{k=1}^{\infty} u_{k}\,d\mu = \sum_{k=1}^{\infty} \int u_{k}\,d\mu$ for measurable $u_{k} \ge 0$; Bass (2024, Proposition 7.6)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 300-300; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L333-L342). Also: [`theorem_A_25_bochner`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L344-L352)

---

### Theorem A.26

**Depends on:** Definition A.1, Definition A.17, Definition A.19

**Regime.** deterministic; sequence f_n(x) converging pointwise to f(x) with |f_n(x)| <= g(x) for an integrable function g(x)

**Delivers.** integrability of f(x) and convergence int f_n(x) dx -> int f(x) dx as n -> infinity

**Statement.**
**Theorem A.26** **Dominated Convergence Theorem**. If $f_{n}(x)$ is a sequence of functions which converges pointwise to $f(x)$ and $\left|f_{n}(x)\right| \leq g(x)$ where $g(x)$ is integrable, then $f(x)$ is integrable and $\int f_{n}(x) d x \rightarrow \int f(x) d x$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.26): On a measure space $(\mathscr{X}, \mathcal{F}, \mu)$, assume each $f_{n} : \mathscr{X} \to \mathbb{R}$ is $(\mathcal{F}, \mathcal{B}(\mathbb{R}))$-measurable, $g \in \mathcal{L}^{1}(\mu)$ (`Definition A.19`, nonnegative measurable with $\int_{\mathscr{X}} g\,d\mu < \infty$), $|f_{n}| \le g$ $\mu$-a.e. for all $n \ge 1$, and $f_{n} \to f$ $\mu$-a.e. (`MeasureTheory.tendsto_integral_of_dominated_convergence` in `Mathlib`; Bass (2024, Theorem 7.9) and Davidson (1994, Theorem 4.12)). Integrable domination cannot be omitted: both the escaping bump $f_{n} = \mathbb{1}_{[n, n+1]}$ on $\mathbb{R}$ and the concentration spike $f_{n} = n\mathbb{1}_{(0, 1/n)}$ on $(0, 1)$ (Bass (2024, Example 7.3)) satisfy $f_{n}(x) \to 0$ pointwise everywhere while $\int f_{n}(x)\,dx = 1 \not\to 0$. *Proof* via `Theorem A.24` (Bass (2024, Theorem 7.8)): modifying $(f_{n}), f, g$ on a combined $\mu$-null set so $|f_{n}(x)| \le g(x)$ and $f_{n}(x) \to f(x)$ hold everywhere preserves measurability of $f$ and all integrals; taking limits in $|f_{n}(x)| \le g(x)$ gives $|f(x)| \le g(x)$, so $f \in \mathcal{L}^{1}(\mu)$ with $\int |f|\,d\mu \le \int g\,d\mu < \infty$. Moreover, $h_{n} := 2g - |f_{n} - f| \ge 0$ is measurable and satisfies $\liminf_{n \to \infty} h_{n} = 2g$; applying `Theorem A.24` and `Theorem A.17` gives $\int 2g\,d\mu \le \liminf_{n \to \infty} \int (2g - |f_{n} - f|)\,d\mu = \int 2g\,d\mu - \limsup_{n \to \infty} \int |f_{n} - f|\,d\mu$. Subtracting the finite number $\int 2g\,d\mu \in [0, \infty)$ forces $\limsup_{n \to \infty} \int |f_{n} - f|\,d\mu \le 0$, so $\lim_{n \to \infty} \int |f_{n} - f|\,d\mu = 0$ and $|\int f_{n}\,d\mu - \int f\,d\mu| \le \int |f_{n} - f|\,d\mu \to 0$ (Bass (2024, Proposition 7.7)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 302-302; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L354-L371)

---

### Theorem A.27

**Depends on:** Definition A.10, Definition A.17, Theorem A.23

**Regime.** deterministic; improper Gaussian integral over R

**Delivers.** closed-form identity int_{-infinity}^{infinity} exp(-x^2) dx = sqrt(pi)

**Statement.**
**Theorem A.27** $\int_{-\infty}^{\infty} \exp \left(-x^{2}\right) d x=\sqrt{\pi}$.

**Proof.**


$$
\begin{aligned}
\left(\int_{0}^{\infty} \exp \left(-x^{2}\right) d x\right)^{2} & =\int_{0}^{\infty} \exp \left(-x^{2}\right) d x \int_{0}^{\infty} \exp \left(-y^{2}\right) d y \\
& =\int_{0}^{\infty} \int_{0}^{\infty} \exp \left(-\left(x^{2}+y^{2}\right)\right) d x d y \\
& =\int_{0}^{\infty} \int_{0}^{\pi / 2} r \exp \left(-r^{2}\right) d \theta d r \\
& =\frac{\pi}{2} \int_{0}^{\infty} r \exp \left(-r^{2}\right) d r \\
& =\frac{\pi}{4} .
\end{aligned}
$$

The third equality is the key. It makes the change-of-variables to polar coordinates $x=r \cos \theta$ and $y=r \sin \theta$ so that $x^{2}+y^{2}=r^{2}$. The Jacobian of this transformation is $r$. The region of integration in the $(x, y)$ units is the positive orthont (upper-right region), which corresponds to integrating $\theta$ from 0 to $\pi / 2$ in polar coordinates. The final two equalities are simple integration. Taking the square root we obtain

$$
\int_{0}^{\infty} \exp \left(-x^{2}\right) d x=\frac{\sqrt{\pi}}{2} .
$$

Since the integrals over the positive and negative real line are identical we obtain the stated result.

**Note (addendum).** Mathematical completion (valid proof of Theorem A.27): Completing the measure-theoretic and analytical justifications of the printed proof (`integral_gaussian` in `Mathlib`): (1) $I_{+} := \int_{0}^{\infty} e^{-x^{2}}\,dx$ is finite and strictly positive since $e^{-1} \le \int_{0}^{1} e^{-x^{2}}\,dx \le I_{+} \le \int_{0}^{1} 1\,dx + \int_{1}^{\infty} e^{-x}\,dx = 1 + e^{-1} < \infty$ (using $x^{2} \ge x$ for $x \ge 1$ and item 5 of `Theorem A.7`). (2) Combining the product $I_{+}^{2} = (\int_{0}^{\infty} e^{-x^{2}}\,dx)(\int_{0}^{\infty} e^{-y^{2}}\,dy)$ into the double integral $\int_{0}^{\infty}\int_{0}^{\infty} e^{-(x^{2}+y^{2})}\,dx\,dy$ is justified by Tonelli's Theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) because $(x, y) \mapsto e^{-x^{2}}e^{-y^{2}} = e^{-(x^{2}+y^{2})} > 0$ (item 4 of `Theorem A.7`) is continuous and nonnegative on $(0, \infty)^{2}$. (3) The polar coordinate step invokes the multivariate $C^{1}$-diffeomorphism change-of-variables theorem ($\int_{V} h(\boldsymbol{u})\,d\boldsymbol{u} = \int_{U} h(\Phi(\boldsymbol{v}))|\det \mathrm{D}\Phi(\boldsymbol{v})|\,d\boldsymbol{v}$ for open $U, V \subseteq \mathbb{R}^{k}$, a $C^{1}$-diffeomorphism $\Phi : U \to V$, and measurable $h \ge 0$; Davidson (1994, Theorem 8.18) and Rudin (1976, Theorem 10.9)): here $\Phi(r, \theta) := (r\cos\theta, r\sin\theta)$ maps $U = (0, \infty) \times (0, \pi/2)$ bijectively onto the open positive orthant $V = (0, \infty)^{2}$ (with smooth inverse $(x, y) \mapsto (\sqrt{x^{2}+y^{2}}, \arctan(y/x))$) and has Jacobian determinant $\det\bigl[\begin{smallmatrix}\cos\theta & -r\sin\theta \\ \sin\theta & r\cos\theta\end{smallmatrix}\bigr] = r(\cos^{2}\theta + \sin^{2}\theta) = r > 0$. (4) By Tonelli's Theorem and `Theorem A.20` with antiderivative $F(r) = -\frac{1}{2}e^{-r^{2}}$, $\int_{0}^{\infty} r e^{-r^{2}}\,dr = \lim_{R \to \infty} (\frac{1}{2} - \frac{1}{2}e^{-R^{2}}) = \frac{1}{2}$, giving $I_{+}^{2} = \frac{\pi}{2}\cdot\frac{1}{2} = \frac{\pi}{4}$, $I_{+} = \frac{\sqrt{\pi}}{2} > 0$, and $\int_{-\infty}^{\infty} e^{-x^{2}}\,dx = 2I_{+} = \sqrt{\pi}$ via $x \mapsto -x$ on $(-\infty, 0)$ (Davidson (1994, Theorem 8.12)); rescaling $x = (z - \mu)/(\sqrt{2}\sigma)$ for $\sigma > 0$ immediately normalizes the $\mathrm{N}(\mu, \sigma^{2})$ density $\int_{-\infty}^{\infty} \frac{1}{\sqrt{2\pi}\sigma}\exp(-(z - \mu)^{2}/(2\sigma^{2}))\,dz = 1$ in `Theorem 5.1`.

**Note.** Section A.9 Gaussian Integral. Source passage: Appendix_A/Appendix_A.md, lines 306-306; proof lines 308-326; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L375-L379)

---

### Definition A.20

**Depends on:** Definition A.10, Definition A.17

**Statement.**
**Definition A.20** The **gamma function** for $x>0$ is

$$
\Gamma(x)=\int_{0}^{\infty} t^{x-1} e^{-t} d t .
$$

**Note (addendum).** Mathematical completion: Convergence of the improper Lebesgue/Riemann integral $\Gamma(x) = \int_{0}^{\infty} t^{x-1}e^{-t}\,dt$ (`Real.Gamma` in `Mathlib`; Rudin (1976, Definition 8.17), and Gupta and Nagar (1999, Theorem 1.4.1) at $p = 1$) at both $t \to 0^{+}$ and $t \to +\infty$ holds if and only if $x > 0$ (or $\operatorname{Re}(x) > 0$ over $\mathbb{C}$): on $(0, 1]$, $0 < t^{x-1}e^{-t} \le t^{x-1}$ has finite integral $\lim_{\epsilon \downarrow 0} \int_{\epsilon}^{1} t^{x-1}\,dt = 1/x < \infty$ for $x > 0$ (`Theorem A.18` item 1; whereas for $x \le 0$, $t^{x-1}e^{-t} \ge e^{-1}t^{-1}$ on $(0, 1]$ diverges to $+\infty$ by `Theorem A.18` item 3); on $[1, \infty)$, choosing an integer $m \ge \max(1, x + 1)$ gives $e^{t/2} \ge (t/2)^{m}/m!$ from `Definition A.10`, so $t^{x-1}e^{-t} = t^{x-1}e^{-t/2}e^{-t/2} \le 2^{m}m! t^{x-1-m}e^{-t/2} \le 2^{m}m! e^{-t/2} \in \mathcal{L}^{1}([1, \infty))$. Hence $\Gamma(x) \in (0, \infty)$ is well-defined and strictly positive on $(0, \infty)$ (normalizing `Definition (3.17 gamma distribution)` and `Definition (3.16 chi-square distribution)`); moreover, on every compact $[a, b] \subset (0, \infty)$ and integer $k \ge 1$, $|\partial_{x}^{k}(t^{x-1}e^{-t})| = |\log t|^{k}t^{x-1}e^{-t} \le |\log t|^{k}(t^{a-1} + t^{b-1})e^{-t} \in \mathcal{L}^{1}((0, \infty))$, so $\Gamma \in C^{\infty}((0, \infty))$ by `Theorem A.22`.

**Note.** The text notes that the gamma function is not available in closed form and is evaluated numerically. Section A.10 Gamma Function. Source passage: Appendix_A/Appendix_A.md, lines 330-334; manuscript p. 378.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.28

**Depends on:** Definition A.1, Definition A.8, Definition A.10, Definition A.17, Definition A.20, Theorem A.18, Theorem A.21, Theorem A.27

**Regime.** deterministic; positive real argument x > 0 (positive integer n in Item 1, x > 1 in Item 2, scale beta > 0 in Item 3, x -> infinity in Item 8)

**Delivers.** factorial relation, functional equation, scaled exponential integral, values at 1 and 1/2, asymptotic ratio, Legendre's Duplication Formula, and Stirling's Approximation

**Statement.**
**Theorem A.28** **Properties of the gamma function**

1. For positive integer $n$, $\Gamma(n)=(n-1)!$
2. For $x>1$, $\Gamma(x)=(x-1) \Gamma(x-1)$.
3. $\int_{0}^{\infty} t^{x-1} \exp (-\beta t) d t=\beta^{-\alpha} \Gamma(x)$.
4. $\Gamma(1)=1$.
5. $\Gamma(1 / 2)=\sqrt{\pi}$.
6. $\lim _{n \rightarrow \infty} \frac{\Gamma(n+x)}{\Gamma(n) n^{x}}=1$.
7. **Legendre's Duplication Formula**: $\Gamma(x) \Gamma\left(x+\frac{1}{2}\right)=2^{1-2 x} \sqrt{\pi} \Gamma(2 x)$.
8. **Stirling's Approximation**: $\Gamma(x+1)=\sqrt{2 \pi x}\left(\frac{x}{e}\right)^{x}\left(1+O\left(\frac{1}{x}\right)\right)$ as $x \rightarrow \infty$.

**Proof.** Not proved in source. Following the statement, the text outlines proof methods for Parts 1-5 (integration by parts, change of variables, exponential integral, and the Gaussian integral) and states: "Proofs of the remaining properties are advanced and not provided."

**Note (printed slip).** Item 3 prints '$\beta^{-\alpha} \Gamma(x)$' on the right-hand side; read '$\beta^{-x} \Gamma(x)$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.28): Exact parameter domains and complete self-contained proofs of all eight properties (`Real.Gamma_nat_eq_factorial`, `Real.Gamma_add_one`, `Real.Gamma_one`, `Real.Gamma_one_half_eq`, `Real.Gamma_mul_Gamma_add_half`, and `Stirling.tendsto_stirlingSeq_sqrt_pi` in `Mathlib`; Rudin (1976, Theorem 8.18), Rudin (1976, Theorem 8.20), Rudin (1976, Theorem 8.22), and Gupta and Nagar (1999, Theorem 1.4.2) at $p = 1$): (4) $\Gamma(1) = \int_{0}^{\infty} e^{-t}\,dt = \lim_{R \to \infty}(1 - e^{-R}) = 1$ by `Theorem A.20`. (2) For $x > 1$, `Theorem A.21` on $[\epsilon, R]$ gives $\int_{\epsilon}^{R} t^{x-1}e^{-t}\,dt = [-t^{x-1}e^{-t}]_{\epsilon}^{R} + (x - 1)\int_{\epsilon}^{R} t^{x-2}e^{-t}\,dt$; since $x > 1$, $\epsilon^{x-1}e^{-\epsilon} \to 0$ as $\epsilon \downarrow 0$ and $R^{x-1}e^{-R} \to 0$ as $R \to \infty$ (`Definition A.20`), yielding $\Gamma(x) = (x - 1)\Gamma(x - 1)$ (equivalently $\Gamma(y + 1) = y\Gamma(y)$ for all $y > 0$). (1) Induction on $n \in \mathbb{Z}_{\ge 1}$ from items 4 and 2 with `Result (A.3 factorial recurrence)` gives $\Gamma(n) = (n - 1)!$. (3) Requires $x > 0$ and $\beta > 0$ (omitted in the printed statement); substituting $u = \beta t$ ($dt = \beta^{-1}\,du$; Davidson (1994, Theorem 8.12)) yields the corrected formula $\beta^{-x}\Gamma(x)$ (see printed-slip note; normalizing `Definition (3.17 gamma distribution)`). (5) Substituting $t = u^{2}$ ($dt = 2u\,du$ on $(0, \infty)$) gives $\Gamma(1/2) = 2\int_{0}^{\infty} e^{-u^{2}}\,du = \sqrt{\pi}$ by `Theorem A.27`. (6) Holds for every $x \in \mathbb{R}$ ($n > \max(0, -x)$): for $u, v > 0$ and $\lambda \in (0, 1)$, Hölder's inequality (`Definition A.19`; Bass (2024, Proposition 15.1)) with $p = 1/\lambda, q = 1/(1 - \lambda)$ gives $\Gamma(\lambda u + (1 - \lambda)v) = \int_{0}^{\infty} (t^{u-1}e^{-t})^{\lambda}(t^{v-1}e^{-t})^{1-\lambda}\,dt \le \Gamma(u)^{\lambda}\Gamma(v)^{1-\lambda}$, so $g := \log\Gamma$ is convex on $(0, \infty)$ (Bohr–Mollerup property; Rudin (1976, Theorem 8.19)). For $x \in (0, 1)$ and integer $n \ge 2$, monotonicity of secant slopes of convex $g$ across $n - 1 < n < n + x < n + 1$ gives $x(g(n) - g(n - 1)) \le g(n + x) - g(n) \le x(g(n + 1) - g(n))$; since $g(m + 1) - g(m) = \log m$ by item 2, subtracting $x\log n$ and exponentiating gives $((n - 1)/n)^{x} \le \Gamma(n + x)/(\Gamma(n)n^{x}) \le 1$, which squeezes to $1$ as $n \to \infty$, and writing general $x = m + r$ ($m := \lfloor x \rfloor \in \mathbb{Z}, r \in [0, 1)$) gives $\frac{\Gamma(n+x)}{\Gamma(n)n^{x}} = \frac{\Gamma(n+r)}{\Gamma(n)n^{r}} \cdot \frac{\Gamma(n+r+m)}{\Gamma(n+r)n^{m}} \to 1 \cdot 1 = 1$ by repeated item 2. (7) For $u, v > 0$, define the Beta function $B(u, v) := \int_{0}^{1} s^{u-1}(1 - s)^{v-1}\,ds$ (`Definition (3.20 beta distribution and beta function)`); Tonelli's Theorem (`Theorem A.23`) and the $C^{1}$-diffeomorphism $(w, s) \in (0, \infty) \times (0, 1) \mapsto (ws, w(1 - s)) \in (0, \infty)^{2}$ (Jacobian determinant $\det\bigl[\begin{smallmatrix}s & w \\ 1-s & -w\end{smallmatrix}\bigr] = -w$, absolute Jacobian $w$; Davidson (1994, Theorem 8.18)) yield $\Gamma(u)\Gamma(v) = \int_{0}^{\infty}\int_{0}^{1} w^{u+v-1}e^{-w}s^{u-1}(1 - s)^{v-1}\,ds\,dw = \Gamma(u + v)B(u, v)$ (Rudin (1976, Theorem 8.20); Gupta and Nagar (1999, Theorem 1.4.2)). For $x > 0$, symmetry of $s(1 - s)$ around $s = 1/2$ and the substitutions $s = (1 - z)/2$ ($s(1 - s) = (1 - z^{2})/4, ds = -dz/2$) then $z = \sqrt{y}$ ($dz = \frac{1}{2}y^{-1/2}\,dy$) give $B(x, x) = 2\int_{0}^{1/2} (s(1 - s))^{x-1}\,ds = 2^{2-2x}\int_{0}^{1} (1 - z^{2})^{x-1}\,dz = 2^{1-2x}\int_{0}^{1} y^{-1/2}(1 - y)^{x-1}\,dy = 2^{1-2x}B(1/2, x)$, i.e., $\Gamma(x)^{2}/\Gamma(2x) = 2^{1-2x}\sqrt{\pi}\Gamma(x)/\Gamma(x + 1/2)$ by item 5, which rearranges (canceling $\Gamma(x) > 0$) to Legendre's formula. (8) For $x > 0$, set $r(x) := \log\Gamma(x) - (x - 1/2)\log x + x = \log(\Gamma(x + 1)/(x^{1/2}(x/e)^{x}))$ (by item 2). Setting $t := 1/(2x + 1) \in (0, 1)$ so $1 + 1/x = (1 + t)/(1 - t)$ and $\log((1 + t)/(1 - t)) = 2\sum_{k=0}^{\infty} t^{2k+1}/(2k + 1)$ (integrating $2(1 - u^{2})^{-1} = 2\sum_{k=0}^{\infty} u^{2k}$ on $[0, t]$) gives $r(x + 1) - r(x) = 1 - (x + 1/2)\log(1 + 1/x) = -\sum_{k=1}^{\infty} t^{2k}/(2k + 1)$. Since $0 < \sum_{k=1}^{\infty} t^{2k}/(2k + 1) < \sum_{k=1}^{\infty} t^{2k}/3 = t^{2}/(3(1 - t^{2})) = 1/(12x(x + 1)) = 1/(12x) - 1/(12(x + 1))$, telescoping over $x, x + 1, \dots, x + m - 1$ gives $-1/(12x) + 1/(12(x + m)) < r(x + m) - r(x) < 0$. Thus $(r(n))_{n \ge 1}$ is strictly decreasing and bounded below by $r(1) - 1/12$, hence converges to a finite limit $C := \lim_{n \to \infty} r(n) \in \mathbb{R}$; item 6 gives $r(x + m) - r(m) = \log\frac{\Gamma(m+x)}{\Gamma(m)m^{x}} + (m + x - \frac{1}{2})\log\frac{m}{m+x} + x \to 0 - x + x = 0$ as $m \to \infty$ (since $(m + x - 1/2)\log(1 - x/(m + x)) \to -x$), so $\lim_{m \to \infty} r(x + m) = C$ and letting $m \to \infty$ yields $0 < r(x) - C < 1/(12x)$ for all $x > 0$. Finally, taking logarithms of item 7 at $x = n$ and substituting $\log\Gamma(y) = (y - 1/2)\log y - y + C + o(1)$ at $y = n, n + 1/2, 2n$ gives $(2n - 1/2)\log n - 2n + 2C + o(1) = \frac{1}{2}\log(2\pi) + (2n - 1/2)\log n - 2n + C + o(1)$ (using $n\log(1 + 1/(2n)) \to 1/2$), forcing $C = \frac{1}{2}\log(2\pi)$; hence $\Gamma(x + 1) = \sqrt{2\pi x}(x/e)^{x}\exp(\delta(x))$ with $0 < \delta(x) < 1/(12x)$ for all $x > 0$ (Robbins–Stirling bounds; cf. Rudin (1976, Theorem 8.22)), which implies $|\exp(\delta(x)) - 1| \le e^{1/(12x)}\delta(x) = O(1/x)$ as $x \to \infty$.

**Note.** Section A.10 Gamma Function. Source passage: Appendix_A/Appendix_A.md, lines 338-347; manuscript p. 378-379.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (4) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L858-L882). Also: [`theorem_A_28_part1`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L383-L388), [`theorem_A_28_part8`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L844-L856), [`theorem_A_28_part6_real`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L570-L607), [`theorem_A_28_part8_div`](../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L685-L842)

---

### Definition (A.11 scalar)

**Depends on:** none

**Statement.**
A **scalar** $a$ is a single number.

**Note.** The section opens by noting that it is an abbreviated summary and refers to Appendix A of the companion volume *Econometrics* for a more extensive review. Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 355-355; manuscript p. 379.

---

### Definition (A.11 vector)

**Depends on:** Definition (A.11 scalar)

**Statement.**
A **vector** $a$ or $\boldsymbol{a}$ is a $k \times 1$ list of numbers, typically arranged in a column. We write this as

$$
\boldsymbol{a}=\left(\begin{array}{c}
a_{1} \\
a_{2} \\
\vdots \\
a_{k}
\end{array}\right)
$$

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 356-365; manuscript p. 379.

---

### Definition (A.11 matrix)

**Depends on:** Definition (A.11 scalar), Definition (A.11 vector)

**Statement.**
A **matrix** $\boldsymbol{A}$ is a $k \times r$ rectangular array of numbers, written as

$$
\boldsymbol{A}=\left[\begin{array}{cccc}
a_{11} & a_{12} & \cdots & a_{1 r} \\
a_{21} & a_{22} & \cdots & a_{2 r} \\
\vdots & \vdots & & \vdots \\
a_{k 1} & a_{k 2} & \cdots & a_{k r}
\end{array}\right]
$$

By convention $a_{i j}$ refers to the element in the $i^{th}$ row and $j^{th}$ column of $\boldsymbol{A}$. If $r=1$ then $\boldsymbol{A}$ is a column vector. If $k=1$ then $\boldsymbol{A}$ is a row vector. If $r=k=1$, then $\boldsymbol{A}$ is a scalar. Sometimes a matrix $\boldsymbol{A}$ is denoted by the symbol $\left(a_{i j}\right)$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 367-378; manuscript p. 379.

---

### Definition (A.11 transpose)

**Depends on:** Definition (A.11 vector), Definition (A.11 matrix)

**Statement.**
The **transpose** of a matrix $\boldsymbol{A}$, denoted $\boldsymbol{A}^{\prime}, \boldsymbol{A}^{\top}$, or $\boldsymbol{A}^{t}$, is obtained by flipping the matrix on its diagonal. In most of the econometrics literature and this textbook we use $\boldsymbol{A}^{\prime}$. In the mathematics literature $\boldsymbol{A}^{\top}$ is the convention. Thus

$$
\boldsymbol{A}^{\prime}=\left[\begin{array}{cccc}
a_{11} & a_{21} & \cdots & a_{k 1} \\
a_{12} & a_{22} & \cdots & a_{k 2} \\
\vdots & \vdots & & \vdots \\
a_{1 r} & a_{2 r} & \cdots & a_{k r}
\end{array}\right]
$$

Alternatively, letting $\boldsymbol{B}=\boldsymbol{A}^{\prime}$, then $b_{i j}=a_{j i}$. Note that if $\boldsymbol{A}$ is $k \times r$, then $\boldsymbol{A}^{\prime}$ is $r \times k$. If $\boldsymbol{a}$ is a $k \times 1$ vector, then $\boldsymbol{a}^{\prime}$ is a $1 \times k$ row vector.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 380-391; manuscript p. 379.

---

### Definition (A.11 square matrix)

**Depends on:** Definition (A.11 matrix)

**Statement.**
A matrix is **square** if $k=r$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 393-393; manuscript p. 380.

---

### Definition (A.11 symmetric matrix)

**Depends on:** Definition (A.11 transpose), Definition (A.11 square matrix)

**Statement.**
A square matrix is **symmetric** if $\boldsymbol{A}=\boldsymbol{A}^{\prime}$, which requires $a_{i j}=a_{j i}$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 394-394; manuscript p. 380.

---

### Definition (A.11 diagonal matrix)

**Depends on:** Definition (A.11 square matrix)

**Statement.**
A square matrix is **diagonal** if the off-diagonal elements are all zero, so that $a_{i j}=0$ if $i \neq j$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 395-395; manuscript p. 380.

---

### Definition (A.11 identity matrix)

**Depends on:** Definition (A.11 diagonal matrix)

**Statement.**
An important diagonal matrix is the **identity matrix**, which has ones on the diagonal. The $k \times k$ identity matrix is denoted as

$$
\boldsymbol{I}_{k}=\left[\begin{array}{cccc}
1 & 0 & \cdots & 0 \\
0 & 1 & \cdots & 0 \\
\vdots & \vdots & & \vdots \\
0 & 0 & \cdots & 1
\end{array}\right] .
$$

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 397-406; manuscript p. 380.

---

### Definition (A.11 matrix sum and scalar multiplication)

**Depends on:** Definition (A.11 scalar), Definition (A.11 matrix)

**Statement.**
The **matrix sum** of two matrices of the same dimensions is

$$
\boldsymbol{A}+\boldsymbol{B}=\left(a_{i j}+b_{i j}\right) .
$$

The product of a matrix $\boldsymbol{A}$ and scalar $c$ is real is defined as

$$
\boldsymbol{A} c=c \boldsymbol{A}=\left(a_{i j} c\right) .
$$

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 408-418; manuscript p. 380.

---

### Definition (A.11 inner product)

**Depends on:** Definition A.5, Definition (A.11 vector), Definition (A.11 transpose)

**Statement.**
If $\boldsymbol{a}$ and $\boldsymbol{b}$ are both $k \times 1$, then their inner product is

$$
\boldsymbol{a}^{\prime} \boldsymbol{b}=a_{1} b_{1}+a_{2} b_{2}+\cdots+a_{k} b_{k}=\sum_{j=1}^{k} a_{j} b_{j} .
$$

Note that $\boldsymbol{a}^{\prime} \boldsymbol{b}=\boldsymbol{b}^{\prime} \boldsymbol{a}$.

**Note (addendum).** Mathematical completion: Assumes $\boldsymbol{a}, \boldsymbol{b} \in \mathbb{R}^{k}$ ($k \ge 1$; `dotProduct` / `EuclideanSpace` in `Mathlib`, companion `hansen_2022_econometrics :: Definition (A.4 scalar product vector inner product and orthogonality)`); on $\mathbb{C}^{k}$ the Hermitian inner product must use complex conjugation $\boldsymbol{a}^{*}\boldsymbol{b} := \sum_{j=1}^{k} \overline{a_{j}} b_{j}$ (`hansen_2022_econometrics :: Definition (A.2 complex vectors matrices and conjugate transpose)`; Horn and Johnson (2012, Section 0.2.5)). On $\mathbb{R}^{k}$, this symmetric bilinear positive-definite form induces the Euclidean norm $\|\boldsymbol{a}\| = \|\boldsymbol{a}\|_{2} := (\boldsymbol{a}^{\prime}\boldsymbol{a})^{1/2}$ (used earlier in `Definition A.12` and `Definition (4.18 Euclidean norm)`; `hansen_2022_econometrics :: Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)`), which satisfies the **Cauchy–Schwarz inequality** $|\boldsymbol{a}^{\prime}\boldsymbol{b}| \le \|\boldsymbol{a}\|\,\|\boldsymbol{b}\|$ (Horn and Johnson (2012, Theorem 5.1.4) and `hansen_2022_econometrics :: Result (Schwarz Inequality B.12)`: trivially $0 \le 0$ if $\boldsymbol{b} = \boldsymbol{0}$, and for $\boldsymbol{b} \ne \boldsymbol{0}$ from $0 \le \|\boldsymbol{a} - (\boldsymbol{a}^{\prime}\boldsymbol{b}/\|\boldsymbol{b}\|^{2})\boldsymbol{b}\|^{2} = \|\boldsymbol{a}\|^{2} - (\boldsymbol{a}^{\prime}\boldsymbol{b})^{2}/\|\boldsymbol{b}\|^{2}$) and the triangle inequality $\|\boldsymbol{a} + \boldsymbol{b}\| = (\|\boldsymbol{a}\|^{2} + 2\boldsymbol{a}^{\prime}\boldsymbol{b} + \|\boldsymbol{b}\|^{2})^{1/2} \le \|\boldsymbol{a}\| + \|\boldsymbol{b}\|$ (Horn and Johnson (2012, Corollary 5.1.7); `hansen_2022_econometrics :: Result (Minkowski's Inequality B.13)`). Moreover, all norms on finite-dimensional $\mathbb{R}^{k}$ are equivalent (Horn and Johnson (2012, Corollary 5.4.5)): for $\|\boldsymbol{a}\|_{1} := \sum_{j=1}^{k} |a_{j}|$ and $\|\boldsymbol{a}\|_{\infty} := \max_{1 \le j \le k} |a_{j}|$, Cauchy–Schwarz on $\sum_{j=1}^{k} 1 \cdot |a_{j}|$ yields $\|\boldsymbol{a}\|_{\infty} \le \|\boldsymbol{a}\|_{2} \le \|\boldsymbol{a}\|_{1} \le \sqrt{k}\|\boldsymbol{a}\|_{2} \le k\|\boldsymbol{a}\|_{\infty}$ (`hansen_2022_econometrics :: Result (Norm Equivalence B.20)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 420-426; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.11 orthogonal vectors)

**Depends on:** Definition (A.11 inner product)

**Statement.**
We say that two vectors $\boldsymbol{a}$ and $\boldsymbol{b}$ are **orthogonal** if $\boldsymbol{a}^{\prime} \boldsymbol{b}=0$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 427-427; manuscript p. 380.

---

### Definition (A.11 conformable matrices and matrix product)

**Depends on:** Definition (A.11 vector), Definition (A.11 matrix), Definition (A.11 inner product)

**Statement.**
If $\boldsymbol{A}$ is $k \times r$ and $\boldsymbol{B}$ is $r \times s$, so that the number of columns of $\boldsymbol{A}$ equals the number of rows of $\boldsymbol{B}$, we say that $\boldsymbol{A}$ and $\boldsymbol{B}$ are **conformable**. In this event the matrix product $\boldsymbol{A} \boldsymbol{B}$ is defined. Writing $\boldsymbol{A}$ as a set of row vectors and $\boldsymbol{B}$ as a set of column vectors (each of length $r$), then the **matrix product** is defined as

$$
\boldsymbol{A B}=\left[\begin{array}{cccc}
\boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{s} \\
\boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{s} \\
\vdots & \vdots & & \vdots \\
\boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{s}
\end{array}\right] .
$$

**Note (addendum).** Mathematical completion: In the displayed block array, $\boldsymbol{a}_{i} \in \mathbb{R}^{r}$ ($1 \le i \le k$) denotes the column-vector transpose of the $i$-th row of $\boldsymbol{A} \in \mathbb{R}^{k \times r}$ and $\boldsymbol{b}_{j} \in \mathbb{R}^{r}$ ($1 \le j \le s$) denotes the $j$-th column of $\boldsymbol{B} \in \mathbb{R}^{r \times s}$, so $(\boldsymbol{AB})_{ij} = \boldsymbol{a}_{i}^{\prime}\boldsymbol{b}_{j} = \sum_{m=1}^{r} a_{im}b_{mj}$ defines $\boldsymbol{AB} \in \mathbb{R}^{k \times s}$ (`Matrix.mul_apply` in `Mathlib`; companion `hansen_2022_econometrics :: Definition (A.4 matrix multiplication)`). Exchanging finite sums establishes associativity $((\boldsymbol{AB})\boldsymbol{C})_{iq} = \sum_{\ell=1}^{s}(\sum_{m=1}^{r} a_{im}b_{m\ell})c_{\ell q} = \sum_{m=1}^{r} a_{im}(\sum_{\ell=1}^{s} b_{m\ell}c_{\ell q}) = (\boldsymbol{A}(\boldsymbol{BC}))_{iq}$ for $\boldsymbol{C} \in \mathbb{R}^{s \times p}$ (`Matrix.mul_assoc`), left/right distributivity (`Matrix.mul_add`, `Matrix.add_mul`), and reverse-order transposition $((\boldsymbol{AB})^{\prime})_{ji} = \sum_{m=1}^{r} b_{mj}a_{im} = (\boldsymbol{B}^{\prime}\boldsymbol{A}^{\prime})_{ji}$ (`Matrix.transpose_mul`), whereas matrix multiplication is non-commutative in general even when $k = r = s \ge 2$. Furthermore, the rank of $\boldsymbol{AB}$ satisfies **Sylvester's rank inequality** $\operatorname{rank}(\boldsymbol{A}) + \operatorname{rank}(\boldsymbol{B}) - r \le \operatorname{rank}(\boldsymbol{AB}) \le \min(\operatorname{rank}(\boldsymbol{A}), \operatorname{rank}(\boldsymbol{B}))$ (Horn and Johnson (2012, Section 0.4.5), by applying Rank–Nullity to $\boldsymbol{A}|_{\operatorname{col}(\boldsymbol{B})}$), and both the spectral norm $\|\boldsymbol{A}\|_{2} := \sup_{\|\boldsymbol{x}\|_{2}=1} \|\boldsymbol{Ax}\|_{2} = (\lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}))^{1/2}$ (`hansen_2022_econometrics :: Definition (A.23 spectral norm)`) and the Frobenius norm $\|\boldsymbol{A}\|_{F} := (\sum_{i=1}^{k}\sum_{m=1}^{r} a_{im}^{2})^{1/2}$ (`hansen_2022_econometrics :: Definition (A.23 Frobenius norm)`) are sub-multiplicative: $\|\boldsymbol{AB}\|_{2} \le \|\boldsymbol{A}\|_{2}\|\boldsymbol{B}\|_{2}$ and $\|\boldsymbol{AB}\|_{F} \le \|\boldsymbol{A}\|_{F}\|\boldsymbol{B}\|_{F}$ (Horn and Johnson (2012, Theorem 5.6.2), Horn and Johnson (2012, Example 5.6.6), and `hansen_2022_econometrics :: Result (Schwarz Matrix Inequality B.15)`), with $\|\boldsymbol{A}\|_{2} \le \|\boldsymbol{A}\|_{F} \le \sqrt{\min(k, r)}\|\boldsymbol{A}\|_{2}$ (`hansen_2022_econometrics :: Result (A.23 equivalence of spectral and Frobenius norms)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 429-438; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.11 trace)

**Depends on:** Definition A.5, Definition (A.11 square matrix)

**Statement.**
The **trace** of a $k \times k$ square matrix $\boldsymbol{A}$ is the sum of its diagonal elements

$$
\operatorname{tr}(\boldsymbol{A})=\sum_{i=1}^{k} a_{i i} .
$$

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 440-444; manuscript p. 380.

---

### Result (A.11 cyclic property of trace)

**Depends on:** Definition (A.11 conformable matrices and matrix product), Definition (A.11 trace)

**Regime.** deterministic; conformable matrices A (k x r) and B (r x k)

**Delivers.** cyclic trace identity tr(AB) = tr(BA)

**Statement.**
A useful property is

$$
\operatorname{tr}(\boldsymbol{A B})=\operatorname{tr}(\boldsymbol{B} \boldsymbol{A}) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of trace cyclicity): Neither $\boldsymbol{A}$ nor $\boldsymbol{B}$ need be square: it suffices that $\boldsymbol{A} \in \mathbb{R}^{k \times r}$ and $\boldsymbol{B} \in \mathbb{R}^{r \times k}$ ($k, r \ge 1$), so that $\boldsymbol{AB} \in \mathbb{R}^{k \times k}$ and $\boldsymbol{BA} \in \mathbb{R}^{r \times r}$ are square (`Matrix.trace_mul_comm` in `Mathlib`; Horn and Johnson (2012, Section 0.2.4), Magnus and Neudecker (2019, Section 1.7), and companion `hansen_2022_econometrics :: Result (A.5 trace of a matrix product)`). *Proof*: By `Definition (A.11 conformable matrices and matrix product)` and `Definition (A.11 trace)`, $(\boldsymbol{AB})_{ii} = \sum_{j=1}^{r} a_{ij}b_{ji}$ ($1 \le i \le k$) and $(\boldsymbol{BA})_{jj} = \sum_{i=1}^{k} b_{ji}a_{ij}$ ($1 \le j \le r$); interchanging the two finite sums gives $\operatorname{tr}(\boldsymbol{AB}) = \sum_{i=1}^{k}\sum_{j=1}^{r} a_{ij}b_{ji} = \sum_{j=1}^{r}\sum_{i=1}^{k} b_{ji}a_{ij} = \operatorname{tr}(\boldsymbol{BA})$. The trace is also linear ($\operatorname{tr}(c\boldsymbol{X} + d\boldsymbol{Y}) = c\operatorname{tr}(\boldsymbol{X}) + d\operatorname{tr}(\boldsymbol{Y})$ for $\boldsymbol{X}, \boldsymbol{Y} \in \mathbb{R}^{k \times k}$), transpose-invariant ($\operatorname{tr}(\boldsymbol{X}^{\prime}) = \operatorname{tr}(\boldsymbol{X})$; `hansen_2022_econometrics :: Definition (A.5 trace)`), satisfies $\operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \sum_{i=1}^{k}\sum_{j=1}^{r} a_{ij}^{2} = \|\boldsymbol{A}\|_{F}^{2}$, and is invariant under cyclic permutations $\operatorname{tr}(\boldsymbol{ABC}) = \operatorname{tr}(\boldsymbol{A}(\boldsymbol{BC})) = \operatorname{tr}((\boldsymbol{BC})\boldsymbol{A}) = \operatorname{tr}(\boldsymbol{BCA}) = \operatorname{tr}(\boldsymbol{CAB})$ for conformable products, whereas non-cyclic permutations fail in general ($\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & 1\\ 0 & 0\end{smallmatrix}\bigr], \boldsymbol{B} = \bigl[\begin{smallmatrix}0 & 0\\ 1 & 0\end{smallmatrix}\bigr], \boldsymbol{C} = \bigl[\begin{smallmatrix}1 & 0\\ 0 & 0\end{smallmatrix}\bigr]$ give $\operatorname{tr}(\boldsymbol{ABC}) = 1 \ne 0 = \operatorname{tr}(\boldsymbol{ACB})$).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 446-450; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L33-L39)

---

### Definition (A.11 nonsingular matrix)

**Depends on:** Definition (A.11 vector), Definition (A.11 square matrix), Definition (A.11 conformable matrices and matrix product)

**Statement.**
A square $k \times k$ matrix $\boldsymbol{A}$ is said to be **nonsingular** if there is no $k \times 1$ $\boldsymbol{c} \neq 0$ such that $\boldsymbol{A} \boldsymbol{c}=0$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 452-452; manuscript p. 380.

---

### Definition (A.11 matrix inverse)

**Depends on:** Definition (A.11 identity matrix), Definition (A.11 conformable matrices and matrix product), Definition (A.11 nonsingular matrix)

**Statement.**
If a square $k \times k$ matrix $\boldsymbol{A}$ is nonsingular then there exists a unique $k \times k$ matrix $\boldsymbol{A}^{-1}$ called the **inverse** of $\boldsymbol{A}$ which satisfies

$$
\boldsymbol{A} \boldsymbol{A}^{-1}=\boldsymbol{A}^{-1} \boldsymbol{A}=\boldsymbol{I}_{k} .
$$

**Note (addendum).** Mathematical completion: Existence and uniqueness of a two-sided inverse from trivial kernel ($\ker(\boldsymbol{A}) = \{\boldsymbol{0}\}$ in `Definition (A.11 nonsingular matrix)`, equivalently $\operatorname{rank}(\boldsymbol{A}) = k$; `Matrix.inv` with `Matrix.mul_nonsing_inv` and `Matrix.nonsing_inv_mul` in `Mathlib`, Horn and Johnson (2012, Section 0.5), and companion `hansen_2022_econometrics :: Definition (A.6 matrix rank nonsingularity and inverse)`) is a finite-dimensional theorem (on infinite-dimensional $\ell^{2}(\mathbb{N})$, the right shift has trivial kernel without being surjective): because $\boldsymbol{x} \mapsto \boldsymbol{Ax}$ is linear from $\mathbb{R}^{k}$ to $\mathbb{R}^{k}$ with $\dim \ker(\boldsymbol{A}) = 0$, the Rank–Nullity Theorem gives $\dim \operatorname{im}(\boldsymbol{A}) = k - 0 = k$, so $\boldsymbol{x} \mapsto \boldsymbol{Ax}$ is surjective; solving $\boldsymbol{Ab}_{j} = \boldsymbol{e}_{j}$ for the $k$ standard basis vectors and setting $\boldsymbol{B} := [\boldsymbol{b}_{1} \cdots \boldsymbol{b}_{k}] \in \mathbb{R}^{k \times k}$ yields $\boldsymbol{AB} = \boldsymbol{I}_{k}$. Then $\boldsymbol{A}(\boldsymbol{BA} - \boldsymbol{I}_{k}) = (\boldsymbol{AB})\boldsymbol{A} - \boldsymbol{A} = \boldsymbol{0}$, and $\ker(\boldsymbol{A}) = \{\boldsymbol{0}\}$ column-by-column forces $\boldsymbol{BA} = \boldsymbol{I}_{k}$; if $\widetilde{\boldsymbol{B}}\boldsymbol{A} = \boldsymbol{I}_{k}$ as well, then $\widetilde{\boldsymbol{B}} = \widetilde{\boldsymbol{B}}(\boldsymbol{AB}) = (\widetilde{\boldsymbol{B}}\boldsymbol{A})\boldsymbol{B} = \boldsymbol{B}$, proving uniqueness of $\boldsymbol{A}^{-1} := \boldsymbol{B}$. For a $2 \times 2$ block matrix $\boldsymbol{M} = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11} & \boldsymbol{A}_{12} \\ \boldsymbol{A}_{21} & \boldsymbol{A}_{22}\end{smallmatrix}\bigr]$ with nonsingular pivot $\boldsymbol{A}_{11}$ and nonsingular Schur complement $\boldsymbol{S} := \boldsymbol{A}_{22} - \boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}$, direct block multiplication verifies the **partitioned inverse** $\boldsymbol{M}^{-1} = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11}^{-1} + \boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\boldsymbol{S}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1} & -\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\boldsymbol{S}^{-1} \\ -\boldsymbol{S}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1} & \boldsymbol{S}^{-1}\end{smallmatrix}\bigr]$ (Horn and Johnson (2012, Section 0.7.3); `hansen_2022_econometrics :: Result (A.6 partitioned matrix inverse)`, used in conditional normal distributions `Theorem 5.14`) and the **Sherman–Morrison–Woodbury identity** $(\boldsymbol{A} + \boldsymbol{U}\boldsymbol{C}\boldsymbol{V}^{\prime})^{-1} = \boldsymbol{A}^{-1} - \boldsymbol{A}^{-1}\boldsymbol{U}(\boldsymbol{C}^{-1} + \boldsymbol{V}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{U})^{-1}\boldsymbol{V}^{\prime}\boldsymbol{A}^{-1}$ whenever $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, $\boldsymbol{C} \in \mathbb{R}^{m \times m}$, and $\boldsymbol{C}^{-1} + \boldsymbol{V}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{U} \in \mathbb{R}^{m \times m}$ are nonsingular (Horn and Johnson (2012, Section 0.7.4); `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)` and `hansen_2022_econometrics :: Result (A.6 Sherman-Morrison formula)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 454-458; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.11 matrix inverse properties)

**Depends on:** Definition (A.11 transpose), Definition (A.11 conformable matrices and matrix product), Definition (A.11 nonsingular matrix), Definition (A.11 matrix inverse)

**Regime.** deterministic; non-singular k x k matrices A and C

**Delivers.** transpose-inverse commutation and reverse-order product inverse identities

**Statement.**
For non-singular $\boldsymbol{A}$ and $\boldsymbol{C}$, some useful properties include

$$
\begin{aligned}
\left(\boldsymbol{A}^{-1}\right)^{\prime} & =\left(\boldsymbol{A}^{\prime}\right)^{-1} \\
(\boldsymbol{A C})^{-1} & =\boldsymbol{C}^{-1} \boldsymbol{A}^{-1} .
\end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of matrix inverse properties): Assume $\boldsymbol{A}, \boldsymbol{C} \in \mathbb{R}^{k \times k}$ are nonsingular square matrices of the same dimension $k \ge 1$ (`Matrix.transpose_nonsing_inv` and `Matrix.mul_inv_rev` in `Mathlib`; Horn and Johnson (2012, Section 0.5) and companion `hansen_2022_econometrics :: Result (A.6 basic properties of matrix inverses)`). *Proof* via uniqueness of the inverse (`Definition (A.11 matrix inverse)`) and associativity/transposition (`Definition (A.11 conformable matrices and matrix product)`): (1) Transposing $\boldsymbol{AA}^{-1} = \boldsymbol{I}_{k} = \boldsymbol{A}^{-1}\boldsymbol{A}$ gives $(\boldsymbol{A}^{-1})^{\prime}\boldsymbol{A}^{\prime} = \boldsymbol{I}_{k}^{\prime} = \boldsymbol{I}_{k} = \boldsymbol{A}^{\prime}(\boldsymbol{A}^{-1})^{\prime}$; hence $\boldsymbol{A}^{\prime}\boldsymbol{c} = \boldsymbol{0} \implies \boldsymbol{c} = (\boldsymbol{A}^{-1})^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{c} = \boldsymbol{0}$, so $\boldsymbol{A}^{\prime}$ is nonsingular (`Definition (A.11 nonsingular matrix)`) with unique inverse $(\boldsymbol{A}^{\prime})^{-1} = (\boldsymbol{A}^{-1})^{\prime}$ (in particular, if $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ is symmetric, then $\boldsymbol{A}^{-1}$ is symmetric). (2) Associativity gives $(\boldsymbol{AC})(\boldsymbol{C}^{-1}\boldsymbol{A}^{-1}) = \boldsymbol{A}(\boldsymbol{CC}^{-1})\boldsymbol{A}^{-1} = \boldsymbol{I}_{k}$ and $(\boldsymbol{C}^{-1}\boldsymbol{A}^{-1})(\boldsymbol{AC}) = \boldsymbol{C}^{-1}(\boldsymbol{A}^{-1}\boldsymbol{A})\boldsymbol{C} = \boldsymbol{I}_{k}$; hence $\boldsymbol{ACx} = \boldsymbol{0} \implies \boldsymbol{x} = \boldsymbol{C}^{-1}\boldsymbol{A}^{-1}\boldsymbol{ACx} = \boldsymbol{0}$, so $\boldsymbol{AC}$ is nonsingular with unique inverse $(\boldsymbol{AC})^{-1} = \boldsymbol{C}^{-1}\boldsymbol{A}^{-1}$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 460-467; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L41-L47)

---

### Definition (A.11 positive semi-definite matrix)

**Depends on:** Definition (A.11 vector), Definition (A.11 transpose), Definition (A.11 symmetric matrix), Definition (A.11 conformable matrices and matrix product)

**Statement.**
A $k \times k$ real symmetric square matrix $\boldsymbol{A}$ is **positive semi-definite** if for all $\boldsymbol{c} \neq 0, \boldsymbol{c}^{\prime} \boldsymbol{A} \boldsymbol{c} \geq 0$. This is written as $\boldsymbol{A} \geq 0$.

**Note (addendum).** Mathematical completion: Symmetry $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ (`Definition (A.11 symmetric matrix)`) is an essential component of this definition (`Matrix.PosSemidef` in `Mathlib` likewise bundles Hermitian symmetry; companion `hansen_2022_econometrics :: Definition (A.10 positive semi-definite and positive definite matrices)`): for an asymmetric matrix $\boldsymbol{M} \in \mathbb{R}^{k \times k}$, $\boldsymbol{c}^{\prime}\boldsymbol{Mc} = (\boldsymbol{c}^{\prime}\boldsymbol{Mc})^{\prime} = \boldsymbol{c}^{\prime}\boldsymbol{M}^{\prime}\boldsymbol{c} = \frac{1}{2}\boldsymbol{c}^{\prime}(\boldsymbol{M} + \boldsymbol{M}^{\prime})\boldsymbol{c}$ ignores the skew-symmetric part $\frac{1}{2}(\boldsymbol{M} - \boldsymbol{M}^{\prime})$ (for instance, $\boldsymbol{M} = \bigl[\begin{smallmatrix}1 & 1\\ -1 & 1\end{smallmatrix}\bigr]$ satisfies $\boldsymbol{c}^{\prime}\boldsymbol{Mc} = \|\boldsymbol{c}\|^{2} > 0$ for all $\boldsymbol{c} \ne \boldsymbol{0}$ yet has non-real eigenvalues $1 \pm \mathrm{i}$ and fails orthogonal diagonalizability). Note also that $\boldsymbol{c}^{\prime}\boldsymbol{Ac} \ge 0$ for all $\boldsymbol{c} \ne \boldsymbol{0}$ is equivalent to $\boldsymbol{c}^{\prime}\boldsymbol{Ac} \ge 0$ for all $\boldsymbol{c} \in \mathbb{R}^{k}$ since $\boldsymbol{0}^{\prime}\boldsymbol{A}\boldsymbol{0} = 0$, and that for symmetric $\boldsymbol{A} \ge 0$ one has $\boldsymbol{c}^{\prime}\boldsymbol{Ac} = 0 \iff \boldsymbol{Ac} = \boldsymbol{0}$ (Horn and Johnson (2012, Observation 7.1.6): $0 \le (t\boldsymbol{c} + \boldsymbol{Ac})^{\prime}\boldsymbol{A}(t\boldsymbol{c} + \boldsymbol{Ac}) = 2t\|\boldsymbol{Ac}\|^{2} + \boldsymbol{c}^{\prime}\boldsymbol{A}^{3}\boldsymbol{c}$ for all $t \in \mathbb{R}$ forces $\|\boldsymbol{Ac}\| = 0$; compare covariance matrices $\boldsymbol{\Sigma} = \mathbb{E}[(\boldsymbol{X} - \boldsymbol{\mu})(\boldsymbol{X} - \boldsymbol{\mu})^{\prime}] \ge 0$ in `Theorem 4.21`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 469-469; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.11 positive definite matrix and matrix ordering)

**Depends on:** Definition (A.11 matrix sum and scalar multiplication), Definition (A.11 positive semi-definite matrix)

**Statement.**
A $k \times k$ real symmetric square matrix $\boldsymbol{A}$ is **positive definite** if for all $\boldsymbol{c} \neq 0, \boldsymbol{c}^{\prime} \boldsymbol{A} \boldsymbol{c}>0$. This is written as $\boldsymbol{A}>0$.
If $\boldsymbol{A}$ and $\boldsymbol{B}$ are each $k \times k$, we write $\boldsymbol{A} \geq \boldsymbol{B}$ if $\boldsymbol{A}-\boldsymbol{B} \geq 0$. This means that the difference between $\boldsymbol{A}$ and $\boldsymbol{B}$ is positive semi-definite. Similarly we write $\boldsymbol{A}>\boldsymbol{B}$ if $\boldsymbol{A}-\boldsymbol{B}>0$.

**Note (addendum).** Mathematical completion: Writing $\boldsymbol{A} \ge \boldsymbol{B}$ or $\boldsymbol{A} > \boldsymbol{B}$ requires both $\boldsymbol{A}$ and $\boldsymbol{B}$ to be $k \times k$ *real symmetric* matrices so that $\boldsymbol{A} - \boldsymbol{B}$ is symmetric as required by `Definition (A.11 positive semi-definite matrix)` (`Matrix.PosDef` in `Mathlib`; Horn and Johnson (2012, Definition 7.7.1) and companion `hansen_2022_econometrics :: Definition (A.10 positive semi-definite and positive definite matrices)`). On the space of $k \times k$ real symmetric matrices, $\ge$ is the **Loewner partial order**: it is reflexive ($\boldsymbol{A} - \boldsymbol{A} = \boldsymbol{0} \ge 0$), antisymmetric (if $\boldsymbol{A} \ge \boldsymbol{B}$ and $\boldsymbol{B} \ge \boldsymbol{A}$, then $\boldsymbol{c}^{\prime}(\boldsymbol{A} - \boldsymbol{B})\boldsymbol{c} = 0$ for all $\boldsymbol{c} \in \mathbb{R}^{k}$, so $0 = (\boldsymbol{u} + \boldsymbol{v})^{\prime}(\boldsymbol{A} - \boldsymbol{B})(\boldsymbol{u} + \boldsymbol{v}) = 2\boldsymbol{u}^{\prime}(\boldsymbol{A} - \boldsymbol{B})\boldsymbol{v}$ for all $\boldsymbol{u}, \boldsymbol{v} \in \mathbb{R}^{k}$, forcing $\boldsymbol{A} = \boldsymbol{B}$), and transitive ($\boldsymbol{c}^{\prime}(\boldsymbol{A} - \boldsymbol{C})\boldsymbol{c} = \boldsymbol{c}^{\prime}(\boldsymbol{A} - \boldsymbol{B})\boldsymbol{c} + \boldsymbol{c}^{\prime}(\boldsymbol{B} - \boldsymbol{C})\boldsymbol{c} \ge 0$), but is *not* a total order whenever $k \ge 2$ (e.g., $\operatorname{diag}(1, 0)$ and $\operatorname{diag}(0, 1)$ are incomparable since $\operatorname{diag}(1, -1)$ is indefinite). By Rayleigh–Ritz (Horn and Johnson (2012, Theorem 4.2.2); `hansen_2022_econometrics :: Result (Quadratic Inequality B.18)`), any symmetric $\boldsymbol{A}$ satisfies $\lambda_{\min}(\boldsymbol{A})\|\boldsymbol{c}\|^{2} \le \boldsymbol{c}^{\prime}\boldsymbol{Ac} \le \lambda_{\max}(\boldsymbol{A})\|\boldsymbol{c}\|^{2}$, and for symmetric $\boldsymbol{A} \ge \boldsymbol{B} > 0$, inversion reverses the Loewner order to $\boldsymbol{B}^{-1} \ge \boldsymbol{A}^{-1} > 0$ (Horn and Johnson (2012, Corollary 7.7.4): congruence by $\boldsymbol{B}^{-1/2}$ from `Result (A.11 positive definite matrix properties)` gives $\boldsymbol{M} := \boldsymbol{B}^{-1/2}\boldsymbol{A}\boldsymbol{B}^{-1/2} \ge \boldsymbol{I}_{k}$ with eigenvalues $\ge 1$, so $\boldsymbol{M}^{-1} = \boldsymbol{B}^{1/2}\boldsymbol{A}^{-1}\boldsymbol{B}^{1/2} \le \boldsymbol{I}_{k}$, and congruence by $\boldsymbol{B}^{-1/2}$ yields $\boldsymbol{A}^{-1} \le \boldsymbol{B}^{-1}$).

**Note.** The paragraph immediately following cautions that $\boldsymbol{A} > 0$ means positive definiteness rather than elementwise non-zero entries. Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 470-471; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.11 positive definite matrix properties)

**Depends on:** Definition (A.11 transpose), Definition (A.11 conformable matrices and matrix product), Definition (A.11 nonsingular matrix), Definition (A.11 matrix inverse), Definition (A.11 positive semi-definite matrix), Definition (A.11 positive definite matrix and matrix ordering)

**Regime.** deterministic; real symmetric positive semi-definite matrix B >= 0 or positive definite matrix A > 0

**Delivers.** preservation of positive semi-definiteness under congruence G'BG, non-singularity and positive definiteness of A^{-1}, and factorization A = CC' with non-singular C

**Statement.**
Some properties include the following:

1. If $\boldsymbol{A}=\boldsymbol{G}^{\prime} \boldsymbol{B} \boldsymbol{G}$ with $\boldsymbol{B} \geq 0$ then $\boldsymbol{A} \geq 0$.
2. If $\boldsymbol{A}>0$ then $\boldsymbol{A}$ is non-singular, $\boldsymbol{A}^{-1}$ exists, and $\boldsymbol{A}^{-1}>0$.
3. If $\boldsymbol{A}>0$ then $\boldsymbol{A}=\boldsymbol{C} \boldsymbol{C}^{\prime}$ where $\boldsymbol{C}$ is non-singular.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of positive definite matrix properties): Exact dimensions and self-contained proofs (Horn and Johnson (2012, Observation 7.1.8), Horn and Johnson (2012, Theorem 4.1.5), Horn and Johnson (2012, Theorem 7.2.6), Horn and Johnson (2012, Corollary 7.2.9), Magnus and Neudecker (2019, Theorem 1.8), Magnus and Neudecker (2019, Theorem 1.13), and companion `hansen_2022_econometrics :: Theorem A.3`, `hansen_2022_econometrics :: Theorem A.4`, `hansen_2022_econometrics :: Definition (A.13 matrix square root)`, and `hansen_2022_econometrics :: Definition (A.16 Cholesky decomposition)`): (1) Let $\boldsymbol{B} \in \mathbb{R}^{m \times m}$ satisfy $\boldsymbol{B} \ge 0$ and let $\boldsymbol{G} \in \mathbb{R}^{m \times k}$ be arbitrary; then $\boldsymbol{A} := \boldsymbol{G}^{\prime}\boldsymbol{BG} \in \mathbb{R}^{k \times k}$ is symmetric ($\boldsymbol{A}^{\prime} = \boldsymbol{G}^{\prime}\boldsymbol{B}^{\prime}\boldsymbol{G} = \boldsymbol{A}$) and $\boldsymbol{c}^{\prime}\boldsymbol{Ac} = (\boldsymbol{Gc})^{\prime}\boldsymbol{B}(\boldsymbol{Gc}) \ge 0$ for all $\boldsymbol{c} \in \mathbb{R}^{k}$, so $\boldsymbol{A} \ge 0$ (`Matrix.PosSemidef`; and if $\boldsymbol{B} > 0$, then $\boldsymbol{G}^{\prime}\boldsymbol{BG} > 0$ if and only if $\ker(\boldsymbol{G}) = \{\boldsymbol{0}\}$, i.e., $\operatorname{rank}(\boldsymbol{G}) = k$; compare `Theorem 4.23` and `Theorem 5.10`). (2) Let $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ satisfy $\boldsymbol{A} > 0$. If $\boldsymbol{Ac} = \boldsymbol{0}$ with $\boldsymbol{c} \ne \boldsymbol{0}$, then $0 = \boldsymbol{c}^{\prime}\boldsymbol{Ac} > 0$, a contradiction; hence $\boldsymbol{A}$ is nonsingular (`Definition (A.11 nonsingular matrix)`) and $\boldsymbol{A}^{-1}$ exists (`Definition (A.11 matrix inverse)`). By `Result (A.11 matrix inverse properties)`, $(\boldsymbol{A}^{-1})^{\prime} = (\boldsymbol{A}^{\prime})^{-1} = \boldsymbol{A}^{-1}$, and for every $\boldsymbol{d} \in \mathbb{R}^{k} \setminus \{\boldsymbol{0}\}$, $\boldsymbol{c} := \boldsymbol{A}^{-1}\boldsymbol{d} \ne \boldsymbol{0}$ satisfies $\boldsymbol{d}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{d} = (\boldsymbol{Ac})^{\prime}\boldsymbol{A}^{-1}(\boldsymbol{Ac}) = \boldsymbol{c}^{\prime}\boldsymbol{Ac} > 0$, so $\boldsymbol{A}^{-1} > 0$. (3a) *Cholesky factorization*: By induction on $k \ge 1$ there exists a unique lower-triangular $\boldsymbol{C} \in \mathbb{R}^{k \times k}$ with $C_{ii} > 0$ (hence nonsingular) such that $\boldsymbol{A} = \boldsymbol{CC}^{\prime}$: for $k = 1$, $C = [\sqrt{a_{11}}]$ ($a_{11} = \boldsymbol{e}_{1}^{\prime}\boldsymbol{Ae}_{1} > 0$); for $k \ge 2$, partitioning $\boldsymbol{A} = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11} & \boldsymbol{a}_{12} \\ \boldsymbol{a}_{12}^{\prime} & a_{kk}\end{smallmatrix}\bigr]$ gives $\boldsymbol{A}_{11} > 0$ (so $\boldsymbol{A}_{11} = \boldsymbol{C}_{11}\boldsymbol{C}_{11}^{\prime}$) and positive Schur complement $s := a_{kk} - \boldsymbol{a}_{12}^{\prime}\boldsymbol{A}_{11}^{-1}\boldsymbol{a}_{12} = (-\boldsymbol{a}_{12}^{\prime}\boldsymbol{A}_{11}^{-1}, 1)\boldsymbol{A}(-\boldsymbol{a}_{12}^{\prime}\boldsymbol{A}_{11}^{-1}, 1)^{\prime} > 0$, whence $\boldsymbol{C} := \bigl[\begin{smallmatrix}\boldsymbol{C}_{11} & \boldsymbol{0} \\ \boldsymbol{a}_{12}^{\prime}(\boldsymbol{C}_{11}^{\prime})^{-1} & \sqrt{s}\end{smallmatrix}\bigr]$ is uniquely determined, nonsingular ($\boldsymbol{C}\boldsymbol{x} = \boldsymbol{0} \implies \boldsymbol{x} = \boldsymbol{0}$ by forward substitution), and satisfies $\boldsymbol{CC}^{\prime} = \boldsymbol{A}$. (3b) *Real Spectral Theorem and symmetric square root* (`Matrix.IsHermitian.spectral_theorem` in `Mathlib`): For any real symmetric $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, induction on $k$ yields an orthogonal matrix $\boldsymbol{Q} \in \mathbb{R}^{k \times k}$ ($\boldsymbol{Q}^{\prime}\boldsymbol{Q} = \boldsymbol{QQ}^{\prime} = \boldsymbol{I}_{k}$) and real diagonal $\boldsymbol{\Lambda} = \operatorname{diag}(\lambda_{1}, \dots, \lambda_{k})$ with $\boldsymbol{A} = \boldsymbol{Q}\boldsymbol{\Lambda}\boldsymbol{Q}^{\prime}$: any root $\lambda_{1} \in \mathbb{C}$ of $\det(\lambda\boldsymbol{I}_{k} - \boldsymbol{A}) = 0$ with $\boldsymbol{Az} = \lambda_{1}\boldsymbol{z}$ ($\boldsymbol{z} \in \mathbb{C}^{k} \setminus \{\boldsymbol{0}\}$) satisfies $\lambda_{1}\boldsymbol{z}^{*}\boldsymbol{z} = \boldsymbol{z}^{*}\boldsymbol{Az} = (\boldsymbol{Az})^{*}\boldsymbol{z} = \overline{\lambda_{1}}\boldsymbol{z}^{*}\boldsymbol{z}$ so $\lambda_{1} \in \mathbb{R}$, taking real or imaginary part of $\boldsymbol{z}$ and normalizing gives $\boldsymbol{q}_{1} \in \mathbb{R}^{k}$ ($\|\boldsymbol{q}_{1}\| = 1, \boldsymbol{Aq}_{1} = \lambda_{1}\boldsymbol{q}_{1}$), extending $\boldsymbol{q}_{1}$ via Gram–Schmidt to $[\boldsymbol{q}_{1}\;\boldsymbol{Q}_{2}]$ ($\boldsymbol{Q}_{2}^{\prime}\boldsymbol{q}_{1} = \boldsymbol{0}, \boldsymbol{Q}_{2}^{\prime}\boldsymbol{Q}_{2} = \boldsymbol{I}_{k-1}$) block-diagonalizes $[\boldsymbol{q}_{1}\;\boldsymbol{Q}_{2}]^{\prime}\boldsymbol{A}[\boldsymbol{q}_{1}\;\boldsymbol{Q}_{2}] = \operatorname{diag}(\lambda_{1}, \boldsymbol{Q}_{2}^{\prime}\boldsymbol{AQ}_{2})$, and applying the induction hypothesis to symmetric $\boldsymbol{Q}_{2}^{\prime}\boldsymbol{AQ}_{2} \in \mathbb{R}^{(k-1)\times(k-1)}$ completes the decomposition. Consequently, symmetric $\boldsymbol{A} \ge 0 \iff$ all $\lambda_{j} \ge 0$, $\boldsymbol{A} > 0 \iff$ all $\lambda_{j} > 0$, symmetric idempotents $\boldsymbol{P} = \boldsymbol{P}^{\prime} = \boldsymbol{P}^{2}$ have $\lambda_{j} \in \{0, 1\}$ and $\operatorname{rank}(\boldsymbol{P}) = \operatorname{tr}(\boldsymbol{P})$ (`hansen_2022_econometrics :: Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`), and for $\boldsymbol{A} > 0$ setting $\boldsymbol{C} = \boldsymbol{A}^{1/2} := \boldsymbol{Q}\operatorname{diag}(\sqrt{\lambda_{1}}, \dots, \sqrt{\lambda_{k}})\boldsymbol{Q}^{\prime} > 0$ gives the unique symmetric positive-definite square root satisfying $(\boldsymbol{A}^{1/2})^{2} = \boldsymbol{A}$ (unique because any $\boldsymbol{S} > 0$ with $\boldsymbol{S}^{2} = \boldsymbol{A}$ maps each $\mu$-eigenvector of $\boldsymbol{S}$, $\mu > 0$, into the $\mu^{2}$-eigenspace of $\boldsymbol{A}$, forcing $\mu = \sqrt{\lambda_{j}}$ on each eigenspace).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 475-479; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L101-L112)

---

### Definition (A.11 determinant)

**Depends on:** Definition (A.11 scalar), Definition (A.11 vector), Definition (A.11 square matrix), Definition (A.11 conformable matrices and matrix product)

**Statement.**
The **determinant**, written $\operatorname{det} \boldsymbol{A}$ or $|\boldsymbol{A}|$, of a square matrix $\boldsymbol{A}$ is a scalar measure of the transformation $\boldsymbol{Ax}$. The precise definition is technical. See Appendix A of *Econometrics* for details.

**Note (addendum).** Mathematical completion: Explicitly, for $\boldsymbol{A} = (a_{ij}) \in \mathbb{R}^{k \times k}$, the determinant (`Matrix.det_apply` in `Mathlib`; Horn and Johnson (2012, Section 0.3), Magnus and Neudecker (2019, Section 1.9), and companion `hansen_2022_econometrics :: Definition (A.8 determinant)`) is defined by the **Leibniz permutation formula** $\det \boldsymbol{A} := \sum_{\sigma \in S_{k}} \operatorname{sgn}(\sigma)\prod_{i=1}^{k} a_{i,\sigma(i)}$, where $S_{k}$ is the symmetric group of permutations of $\{1, \dots, k\}$ and $\operatorname{sgn}(\sigma) \in \{+1, -1\}$ is the parity signature; equivalently, $\det : \mathbb{R}^{k \times k} \to \mathbb{R}$ is the unique function that is multilinear and alternating in the columns (or rows) of $\boldsymbol{A}$ with $\det \boldsymbol{I}_{k} = 1$, and satisfies **Laplace's cofactor expansion** $\det \boldsymbol{A} = \sum_{j=1}^{k} a_{ij}C_{ij}$ along any row $i$, where $C_{ij} := (-1)^{i+j}\det \boldsymbol{A}_{-i,-j}$ (`hansen_2022_econometrics :: Definition (A.8 minor cofactor and Laplace expansion)`). From this definition follow $\det \boldsymbol{A}^{\prime} = \det \boldsymbol{A}$ (reindexing $\sigma \mapsto \sigma^{-1}$ with $\operatorname{sgn}(\sigma^{-1}) = \operatorname{sgn}(\sigma)$), the triangular product formula $\det \boldsymbol{A} = \prod_{i=1}^{k} a_{ii}$ (only $\sigma = \mathrm{id}$ avoids a zero entry), multiplicativity $\det(\boldsymbol{AB}) = (\det \boldsymbol{A})(\det \boldsymbol{B})$ (`hansen_2022_econometrics :: Theorem A.1`), Lebesgue volume scaling $\operatorname{vol}_{k}(\boldsymbol{A}(E)) = |\det \boldsymbol{A}|\,\operatorname{vol}_{k}(E)$ for measurable $E \subseteq \mathbb{R}^{k}$ (normalizing the multivariate normal density in `Theorem 4.27` and `Theorem 5.12`; Davidson (1994, Theorem 8.18)), and **Jacobi's derivative formula** $\frac{\partial}{\partial \boldsymbol{A}}\log|\det \boldsymbol{A}| = (\det \boldsymbol{A})^{-1}(C_{ij}) = (\boldsymbol{A}^{\prime})^{-1}$ for unconstrained $\boldsymbol{A}$ on the open set $\{\det \boldsymbol{A} \ne 0\}$ (`hansen_2022_econometrics :: Theorem A.6`; Magnus and Neudecker (2019, Theorem 8.2), noting that if $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ is constrained to be symmetric with free coordinates $a_{ij}$ for $i \le j$, chain-rule differentiation doubles off-diagonal partials to $2(\boldsymbol{A}^{-1})_{ij}$ for $i < j$ while diagonal partials remain $(\boldsymbol{A}^{-1})_{ii}$; Magnus and Neudecker (2019, Section 15.4)).

**Note.** The text states that the precise definition is technical and refers to Appendix A of the companion volume *Econometrics* for details. Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 481-481; manuscript p. 381.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (A.11 determinant properties)

**Depends on:** Definition (A.11 square matrix), Definition (A.11 nonsingular matrix), Definition (A.11 matrix inverse), Definition (A.11 determinant)

**Regime.** deterministic; square matrix A (non-singular in Item 2)

**Delivers.** singularity characterization det A = 0 and inverse determinant identity det A^{-1} = 1 / det A

**Statement.**
Useful properties are:

1. $\operatorname{det} \boldsymbol{A}=0$ if and only if $\boldsymbol{A}$ is singular.
2. $\operatorname{det} \boldsymbol{A}^{-1}=\frac{1}{\operatorname{det} \boldsymbol{A}}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of determinant properties): In item 1, $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ is any square matrix (\"singular\" means not nonsingular in `Definition (A.11 nonsingular matrix)`, i.e., $\exists \boldsymbol{c} \in \mathbb{R}^{k} \setminus \{\boldsymbol{0}\}$ with $\boldsymbol{Ac} = \boldsymbol{0}$); item 2 implicitly requires $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ to be nonsingular so $\boldsymbol{A}^{-1}$ exists and $\det \boldsymbol{A} \ne 0$ (`Matrix.det_mul`, `Matrix.isUnit_iff_isUnit_det`, and `Matrix.det_nonsing_inv` in `Mathlib`; Horn and Johnson (2012, Section 0.3) and companion `hansen_2022_econometrics :: Theorem A.1`). *Self-contained proofs* from `Definition (A.11 determinant)`: First establish multiplicativity $\det(\boldsymbol{AB}) = (\det \boldsymbol{A})(\det \boldsymbol{B})$ for $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{k \times k}$: writing column $j$ of $\boldsymbol{AB}$ as $\boldsymbol{Ab}_{j} = \sum_{\ell_{j}=1}^{k} b_{\ell_{j},j}\boldsymbol{a}_{\ell_{j}}$ and expanding by column multilinearity gives $\det[\boldsymbol{Ab}_{1}, \dots, \boldsymbol{Ab}_{k}] = \sum_{\ell_{1}, \dots, \ell_{k}=1}^{k}(\prod_{j=1}^{k} b_{\ell_{j},j})\det[\boldsymbol{a}_{\ell_{1}}, \dots, \boldsymbol{a}_{\ell_{k}}]$; by alternatingness every tuple with a repeated index vanishes, leaving permutations $\sigma : j \mapsto \ell_{j}$ in $S_{k}$ for which $\det[\boldsymbol{a}_{\sigma(1)}, \dots, \boldsymbol{a}_{\sigma(k)}] = \operatorname{sgn}(\sigma)\det \boldsymbol{A}$, so $\det(\boldsymbol{AB}) = (\det \boldsymbol{A})\sum_{\sigma \in S_{k}} \operatorname{sgn}(\sigma)\prod_{j=1}^{k} b_{\sigma(j),j} = (\det \boldsymbol{A})(\det \boldsymbol{B}^{\prime}) = (\det \boldsymbol{A})(\det \boldsymbol{B})$. (1) If $\boldsymbol{A}$ is singular, $\sum_{j=1}^{k} c_{j}\boldsymbol{a}_{j} = \boldsymbol{0}$ with some $c_{m} \ne 0$; substituting $\boldsymbol{a}_{m} = -\sum_{j \ne m}(c_{j}/c_{m})\boldsymbol{a}_{j}$ into column $m$ expands into determinants with repeated columns, each equal to $0$, so $\det \boldsymbol{A} = 0$. Conversely, if $\boldsymbol{A}$ is nonsingular, $\boldsymbol{A}^{-1}$ exists (`Definition (A.11 matrix inverse)`) and multiplicativity on $\boldsymbol{AA}^{-1} = \boldsymbol{I}_{k}$ gives $(\det \boldsymbol{A})(\det \boldsymbol{A}^{-1}) = \det \boldsymbol{I}_{k} = 1$, forcing $\det \boldsymbol{A} \ne 0$. (2) Dividing $(\det \boldsymbol{A})(\det \boldsymbol{A}^{-1}) = 1$ by $\det \boldsymbol{A} \ne 0$ immediately gives $\det \boldsymbol{A}^{-1} = 1/\det \boldsymbol{A}$. Furthermore, for a $2 \times 2$ block matrix $\boldsymbol{M} = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11} & \boldsymbol{A}_{12} \\ \boldsymbol{A}_{21} & \boldsymbol{A}_{22}\end{smallmatrix}\bigr]$ with nonsingular pivot $\boldsymbol{A}_{11}$, factoring $\boldsymbol{M} = \bigl[\begin{smallmatrix}\boldsymbol{I} & \boldsymbol{0} \\ \boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1} & \boldsymbol{I}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{A}_{11} & \boldsymbol{A}_{12} \\ \boldsymbol{0} & \boldsymbol{A}_{22} - \boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\end{smallmatrix}\bigr]$ and applying multiplicativity and block-triangularity (`Matrix.det_fromBlocks_one₁₁`; Horn and Johnson (2012, Section 0.8.5)) yields the **Schur block-determinant identity** $\det \boldsymbol{M} = (\det \boldsymbol{A}_{11})\det(\boldsymbol{A}_{22} - \boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12})$ (and at $\boldsymbol{M} = \bigl[\begin{smallmatrix}\boldsymbol{I}_{k} & -\boldsymbol{U} \\ \boldsymbol{V}^{\prime} & \boldsymbol{I}_{r}\end{smallmatrix}\bigr]$ yields Sylvester's determinant identity $\det(\boldsymbol{I}_{k} + \boldsymbol{UV}^{\prime}) = \det(\boldsymbol{I}_{r} + \boldsymbol{V}^{\prime}\boldsymbol{U})$).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 482-485; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L132-L138)
