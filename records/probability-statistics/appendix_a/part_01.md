[Probability and Statistics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 1 of 4

### Definition A.1

**Depends on:** none

**Statement.**
**Definition A.1** A sequence $a _ {n}$ has the **limit** $a$, written $a _ {n} \rightarrow a$ as $n \rightarrow \infty$, or alternatively as $\lim _ {n \rightarrow \infty} a _ {n}=a$, if for all ${\delta\gt0}$ there is some $n _ {\delta}\lt\infty$ such that for all $n \geq n _ {\delta},\left\vert a _ {n}-a\right\vert \leq \delta$.

**Note (addendum).** Mathematical completion: For a sequence $(a _ {n}) _ {n \ge 1}$ in $ℝ$ (or $ℂ$) and a finite limit $a \in ℝ$ (or $ℂ$; `Filter.Tendsto a Filter.atTop (nhds a)` in `Mathlib`, Rudin (1976, Definition 3.1)), the weak inequality $\vert a _ {n} - a\vert \le \delta$ for all ${\delta \gt 0}$ is equivalent to the strict condition $\vert a _ {n} - a\vert \lt \delta$ (apply the definition to $\delta/2$), and any limit that exists is unique: if $a _ {n} \to a$ and $a _ {n} \to b$, then $\vert a - b\vert \le \vert a - a _ {n}\vert + \vert a _ {n} - b\vert \le 2\delta$ for $n \ge \max(n _ {\delta}^{(a)}, n _ {\delta}^{(b)})$ and all ${\delta \gt 0}$, forcing $a = b$. For extended-real limits $a \in \lbrace-\infty, +\infty\rbrace$ (implicitly permitted by contrast in `Definition A.2`, `Definition A.3`, `Definition A.4`, and `Theorem A.1`; `Filter.atTop` / `Filter.atBot` in `Mathlib`), $\vert a _ {n} - a\vert$ is undefined; instead $a _ {n} \to +\infty$ means that for every $M \in ℝ$ there exists $n _ {M} \lt \infty$ such that $a _ {n} \ge M$ for all $n \ge n _ {M}$, and $a _ {n} \to -\infty$ means $a _ {n} \le M$ for all $n \ge n _ {M}$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 7-7; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.2

**Depends on:** Definition A.1

**Statement.**
**Definition A.2** When $a _ {n}$ has a finite limit $a$ we say that $a _ {n}$ **converges** or is **convergent**.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 9-9; manuscript p. 372.

---

### Definition A.3

**Depends on:** Definition A.1

**Statement.**
**Definition A.3** $\liminf _ {n \rightarrow \infty} a _ {n}=\lim _ {n \rightarrow \infty} \inf _ {m \geq n} a _ {m}$.

**Note (addendum).** Mathematical completion: Requires $(a _ {n}) _ {n \ge 1}$ to take values in $ℝ$ (or $[-\infty, +\infty]$, `EReal` in `Mathlib`, where $\liminf$ is `Filter.liminf`; $\inf$ is inapplicable to $ℂ$). Set $b _ {n} := \inf _ {m \ge n} a _ {m} \in [-\infty, +\infty]$; because $\lbrace m : m \ge n + 1\rbrace \subset \lbrace m : m \ge n\rbrace$, the sequence $(b _ {n}) _ {n \ge 1}$ is monotonically non-decreasing ($b _ {n} \le b _ {n+1}$), so its limit in the extended real line $[-\infty, +\infty]$ always exists unconditionally and equals $\sup _ {n \ge 1} b _ {n} = \sup _ {n \ge 1} \inf _ {m \ge n} a _ {m}$ (by least-upper-bound completeness of $ℝ$, Rudin (1976, Theorem 1.19), whenever $(b _ {n})$ is finite and bounded above). In particular, $\liminf _ {n \to \infty} a _ {n} \in ℝ$ is finite whenever $(a _ {n})$ is bounded in $ℝ$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 11-11; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.4

**Depends on:** Definition A.1

**Statement.**
**Definition A.4** $\limsup _ {n \rightarrow \infty} a _ {n}=\lim _ {n \rightarrow \infty} \sup _ {m \geq n} a _ {m}$.

**Note (addendum).** Mathematical completion: Requires $(a _ {n}) _ {n \ge 1}$ to take values in $ℝ$ (or $[-\infty, +\infty]$, `Filter.limsup` in `Mathlib`; Rudin (1976, Definition 3.16)). Set $c _ {n} := \sup _ {m \ge n} a _ {m} \in [-\infty, +\infty]$; because $\lbrace m : m \ge n + 1\rbrace \subset \lbrace m : m \ge n\rbrace$, the sequence $(c _ {n}) _ {n \ge 1}$ is monotonically non-increasing ($c _ {n+1} \le c _ {n}$), so its limit in $[-\infty, +\infty]$ always exists unconditionally and equals $\inf _ {n \ge 1} c _ {n} = \inf _ {n \ge 1} \sup _ {m \ge n} a _ {m}$ (finite whenever $(a _ {n})$ is bounded in $ℝ$, with $\limsup _ {n \to \infty}(-a _ {n}) = -\liminf _ {n \to \infty} a _ {n}$). Since $\inf _ {m \ge n} a _ {m} \le a _ {n} \le \sup _ {m \ge n} a _ {m}$ for every $n \ge 1$, monotonicity of limits yields $\liminf _ {n \to \infty} a _ {n} \le \limsup _ {n \to \infty} a _ {n}$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 13-13; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.1

**Depends on:** Definition A.1, Definition A.3, Definition A.4

**Regime.** deterministic; real sequence a_n with limit a

**Delivers.** equality of limit inferior, limit, and limit superior

**Statement.**
**Theorem A.1** If $a _ {n}$ has a limit $a$ then $\liminf _ {n \rightarrow \infty} a _ {n}=\lim _ {n \rightarrow \infty} a _ {n}=\limsup _ {n \rightarrow \infty} a _ {n}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.1): Let $(a _ {n}) _ {n \ge 1}$ be a real sequence with limit $a \in [-\infty, +\infty]$ (`Filter.Tendsto.liminf_eq` and `Filter.Tendsto.limsup_eq` in `Mathlib`; Rudin (1976, Theorem 3.17)). If $a \in ℝ$ is finite, then for every ${\delta \gt 0}$ there exists $n _ {\delta} \lt \infty$ (`Definition A.1`) such that $a - \delta \le a _ {m} \le a + \delta$ for all $m \ge n _ {\delta}$; taking the infimum and supremum over $m \ge n$ for any $n \ge n _ {\delta}$ gives $a - \delta \le \inf _ {m \ge n} a _ {m} \le \sup _ {m \ge n} a _ {m} \le a + \delta$, so both $\inf _ {m \ge n} a _ {m}$ and $\sup _ {m \ge n} a _ {m}$ converge to $a$ as $n \to \infty$. If $a = +\infty$, for every $M \in ℝ$ there exists $n _ {M}$ such that $a _ {m} \ge M$ for all $m \ge n _ {M}$, whence $\sup _ {m \ge n} a _ {m} \ge \inf _ {m \ge n} a _ {m} \ge M$ for $n \ge n _ {M}$ and both limits equal $+\infty$ (and symmetrically $-\infty$ when $a = -\infty$). Conversely (`tendsto_of_liminf_eq_limsup` in `Mathlib`), if $\liminf _ {n \to \infty} a _ {n} = \limsup _ {n \to \infty} a _ {n} = a \in [-\infty, +\infty]$, the squeeze inequality $\inf _ {m \ge n} a _ {m} \le a _ {n} \le \sup _ {m \ge n} a _ {m}$ forces $\lim _ {n \to \infty} a _ {n} = a$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 15-15; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L23-L29). Also: [`theorem_A_1_real`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L31-L35)

---

### Theorem A.2

**Depends on:** Definition A.2

**Regime.** deterministic; real sequence a_n satisfying the Cauchy tail condition

**Delivers.** convergence of the sequence a_n to a finite limit

**Statement.**
**Theorem A.2** **Cauchy Criterion**. The sequence $a _ {n}$ converges if for all ${\epsilon\gt0}$

$$
    \inf _ {m} \sup _ {j\gt m}\left\vert a _ {j}-a _ {m}\right\vert \leq \epsilon .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.2): Holds for sequences $(a _ {n}) _ {n \ge 1}$ in $ℝ$ (or any complete metric space such as $ℝ^{k}$ or $ℂ$ via `CompleteSpace.complete` / `cauchySeq_tendsto_of_complete` in `Mathlib`; Rudin (1976, Theorem 3.11) and Davidson (1994, Section 2.2), whereas completeness fails in $ℚ$), and the condition is both necessary and sufficient for convergence (`Definition A.2`). *Proof*: First verify equivalence with the standard two-index Cauchy condition: given ${\epsilon \gt 0}$, applying the displayed hypothesis with $\epsilon/3 \gt 0$ gives $\inf _ {m \ge 1} \sup _ {j \gt m} \vert a _ {j} - a _ {m}\vert \le \epsilon/3 \lt \epsilon/2$, so by definition of the infimum there exists $m _ {0} \ge 1$ with $\sup _ {j \gt m _ {0}} \vert a _ {j} - a _ {m _ {0}}\vert \lt \epsilon/2$; setting $N _ {\epsilon} := m _ {0} + 1$, the triangle inequality gives $\vert a _ {j} - a _ {k}\vert \le \vert a _ {j} - a _ {m _ {0}}\vert + \vert a _ {k} - a _ {m _ {0}}\vert \lt \epsilon$ for all $j, k \ge N _ {\epsilon}$. Taking $\epsilon = 1$ bounds $\vert a _ {n}\vert \le \max _ {1 \le i \le N _ {1}} \vert a _ {i}\vert + 1 \lt \infty$ for all $n \ge 1$, so $L _ {-} := \liminf _ {n \to \infty} a _ {n}$ (`Definition A.3`) and $L _ {+} := \limsup _ {n \to \infty} a _ {n}$ (`Definition A.4`) are finite real numbers with $L _ {-} \le L _ {+}$. For any ${\epsilon \gt 0}$ and all $j, k \ge N _ {\epsilon}$, $a _ {j} \le a _ {k} + \epsilon$; taking $\sup _ {j \ge N _ {\epsilon}}$ and then $\inf _ {k \ge N _ {\epsilon}}$ yields $L _ {+} \le \sup _ {j \ge N _ {\epsilon}} a _ {j} \le \inf _ {k \ge N _ {\epsilon}} a _ {k} + \epsilon \le L _ {-} + \epsilon$. Letting ${\epsilon \downarrow 0}$ gives $L _ {+} \le L _ {-}$, so $L _ {-} = L _ {+} =: a \in ℝ$, and the converse of `Theorem A.1` yields $a _ {n} \to a$. (Necessity: if $a _ {n} \to a \in ℝ$, choosing $N$ with $\vert a _ {n} - a\vert \le \epsilon/2$ for $n \ge N$ gives $\inf _ {m \ge 1} \sup _ {j \gt m} \vert a _ {j} - a _ {m}\vert \le \sup _ {j \gt N} \vert a _ {j} - a _ {N}\vert \le \epsilon$.)

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 17-21; manuscript p. 372.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L37-L51). Also: [`theorem_A_2_inf_sup`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L53-L72)

---

### Definition A.5

**Depends on:** none

**Statement.**
**Definition A.5** **Summation Notation**. The sum of $a _ {1}, \ldots, a _ {n}$ is

$$
    S _ {n}=a _ {1}+\cdots+a _ {n}=\sum _ {i=1}^{n} a _ {i}=\sum\nolimits _ {i=1}^{n} a _ {i}=\sum\nolimits _ {1}^{n} a _ {i}=\sum a _ {i} .
$$

The sequence of sums $S _ {n}$ is called a **series**.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 25-31; manuscript p. 372.

---

### Definition A.6

**Depends on:** Definition A.2, Definition A.5

**Statement.**
**Definition A.6** The series $S _ {n}$ is **convergent** if it has a finite limit as $n \rightarrow \infty$, thus $S _ {n} \rightarrow S\lt\infty$.

**Note (addendum).** Mathematical completion: Here $\text{"}S _ {n} \to S \lt \infty$\" requires the partial sums $S _ {n} = \sum _ {i=1}^{n} a _ {i}$ (`Definition A.5`) to converge to a *finite* real (or complex) limit $S \in ℝ$, i.e., $\vert S\vert \lt \infty$ (`HasSum` / `Summable` in `Mathlib`, excluding $S = -\infty$ as well as $S = +\infty$). A necessary condition for series convergence is $\lim _ {n \to \infty} a _ {n} = 0$ (`Summable.tendsto_atTop_zero` in `Mathlib`; Rudin (1976, Theorem 3.23)), since $a _ {n} = S _ {n} - S _ {n-1} \to S - S = 0$; this condition is not sufficient, as the harmonic series $S _ {n} = \sum _ {i=1}^{n} i^{-1}$ has $i^{-1} \to 0$ yet diverges to $+\infty$ because $S _ {2^{m}} = 1 + \sum _ {k=1}^{m} \sum _ {i=2^{k-1}+1}^{2^{k}} i^{-1} \ge 1 + m/2$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 33-33; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.7

**Depends on:** Definition A.5, Definition A.6

**Statement.**
**Definition A.7** The series $S _ {n}$ is **absolutely convergent** if $\sum _ {i=1}^{n}\left\vert a _ {i}\right\vert$ is convergent.

**Note (addendum).** Mathematical completion: In $ℝ$ (or $ℂ$), every absolutely convergent series is convergent (`Definition A.6`; Davidson (1994, Theorem 2.24), Rudin (1976, Theorem 3.45), and `Summable.of_norm` in `Mathlib`): let $T _ {n} := \sum _ {i=1}^{n} \vert a _ {i}\vert$; if $(T _ {n})$ converges, then for any $j \gt m \ge 1$ the triangle inequality gives $\vert S _ {j} - S _ {m}\vert = \vert\sum _ {i=m+1}^{j} a _ {i}\vert \le \sum _ {i=m+1}^{j} \vert a _ {i}\vert = T _ {j} - T _ {m}$, so $(S _ {n})$ satisfies the Cauchy criterion (`Theorem A.2`) and converges to a finite limit $S = \sum _ {i=1}^{\infty} a _ {i}$ satisfying $\vert\sum _ {i=1}^{\infty} a _ {i}\vert \le \sum _ {i=1}^{\infty} \vert a _ {i}\vert$ (`hansen_2022_econometrics :: Result (Triangle Inequality B.9)`). Moreover, an absolutely convergent series converges to the same sum under every bijection (rearrangement) $\pi : ℕ _ {\ge 1} \to ℕ _ {\ge 1}$ (Rudin (1976, Theorem 3.55); used in discrete expectations `Definition 2.5`), whereas conditionally convergent series such as $\sum _ {i=1}^{n} (-1)^{i-1}i^{-1} \to \log 2$ do not.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 35-35; manuscript p. 372.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.3

**Depends on:** Definition A.1, Definition A.5, Definition A.6, Definition A.7, Definition A.17

**Regime.** deterministic; series S_n with non-negative terms satisfying the Comparison, Ratio, or Integral Test condition

**Delivers.** absolute convergence of the series S_n

**Statement.**
**Theorem A.3** **Tests for Convergence**. The series $S _ {n}$ is absolutely convergent if any of the following hold:

1. **Comparison Test**. If $0 \leq a _ {i} \leq b _ {i}$ and $\sum _ {i=1}^{n} b _ {i}$ converges.
2. **Ratio Test**. If $a _ {i} \geq 0$ and $\lim _ {n \rightarrow \infty} \frac{a _ {n+1}}{a _ {n}}\lt1$.
3. **Integral Test**. If $a _ {i}=f(i)\gt0$ where $f(x)$ is monotonically decreasing and $\int _ {1}^{\infty} f(x) d x\lt\infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.3): In all three tests $a _ {i} \ge 0$, so $\vert a _ {i}\vert = a _ {i}$ and absolute convergence (`Definition A.7`) coincides with ordinary convergence (`Definition A.6`); for general signed or complex terms $a _ {i}$, applying items 1–3 to $\vert a _ {i}\vert$ yields absolute convergence of $\sum _ {i=1}^{n} a _ {i}$ (and in every test it suffices that the hypotheses hold eventually, for all $i \ge N _ {0}$). *Proofs*: (1) *Comparison Test* (`Summable.of_nonneg_of_le` in `Mathlib`; Rudin (1976, Theorem 3.25)): Since $0 \le a _ {i} \le b _ {i}$, $(S _ {n})$ and $B _ {n} := \sum _ {i=1}^{n} b _ {i}$ are non-decreasing with $S _ {n} \le B _ {n} \le \lim _ {m \to \infty} B _ {m} =: B \lt \infty$; being monotonically non-decreasing and bounded above in $ℝ$, $(S _ {n})$ converges to $\sup _ {n \ge 1} S _ {n} \le B$ (Rudin (1976, Theorem 3.14)). (2) *Ratio Test* (`summable_of_ratio_test_tendsto_lt_one` in `Mathlib`; Rudin (1976, Theorem 3.34)): Requires $a _ {n} \gt 0$ eventually so $a _ {n+1}/a _ {n}$ is defined (and weakens to $\limsup _ {n \to \infty} (a _ {n+1}/a _ {n}) = L \lt 1$). Choose $r \in (\max(L, 0), 1)$ and $N \ge 1$ such that $a _ {n+1}/a _ {n} \le r$ for all $n \ge N$; by induction $0 \lt a _ {n} \le a _ {N} r^{n-N}$ for $n \ge N$, and since $\sum _ {n=N}^{M} a _ {N} r^{n-N} = a _ {N}(1 - r^{M-N+1})/(1 - r) \to a _ {N}/(1 - r) \lt \infty$ as $M \to \infty$, item 1 yields convergence. (3) *Integral Test* (`AntitoneOn.sum_le_integral` and `summable_of_sum_range_le` in `Mathlib`): Requires $f : [1, \infty) \to [0, \infty)$ to be monotonically non-increasing (which ensures Riemann integrability on every $[1, n]$; Bass (2024, Proposition 1.6) and Bass (2024, Theorem 9.1)) with finite improper integral $\int _ {1}^{\infty} f(x)\thinspace dx := \lim _ {R \to \infty} \int _ {1}^{R} f(x)\thinspace dx \lt \infty$. For each integer $i \ge 2$ and $x \in [i - 1, i]$, monotonicity gives $a _ {i} = f(i) \le f(x)$, so $a _ {i} \le \int _ {i-1}^{i} f(x)\thinspace dx$; summing over $i = 2, \dots, n$ yields $S _ {n} \le f(1) + \int _ {1}^{n} f(x)\thinspace dx \le f(1) + \int _ {1}^{\infty} f(x)\thinspace dx \lt \infty$, and monotonicity of $(S _ {n})$ yields convergence.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 37-41; manuscript p. 372-373.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L160-L171). Also: [`theorem_A_3_part1`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L76-L82), [`theorem_A_3_part2`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L84-L94), [`theorem_A_3_part3`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L96-L126), [`theorem_A_3_part3_nonneg`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L128-L158)

---

### Theorem A.4

**Depends on:** Definition A.1, Definition A.5

**Regime.** deterministic; sequence a_i converging to a as i -> infinity

**Delivers.** convergence of Cesaro arithmetic means n^{-1} sum\_{i=1}^n a_i to a as n -> infinity

**Statement.**
**Theorem A.4** **Theorem of Cesaro Means**. If $a _ {i} \rightarrow a$ as $i \rightarrow \infty$ then $n^{-1} \sum _ {i=1}^{n} a _ {i} \rightarrow a$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.4): Assume $a \in ℝ$ is finite (`Filter.Tendsto.cesaro` in `Mathlib`; Davidson (1994, Theorem 2.26), though the result also holds in $[-\infty, +\infty]$ when $a = \pm\infty$). *Proof*: Fix ${\epsilon \gt 0}$; since $a _ {i} \to a$, there exists $N \ge 1$ such that $\vert a _ {i} - a\vert \le \epsilon/2$ for all $i \gt N$. Set $M := \sum _ {i=1}^{N} \vert a _ {i} - a\vert \lt \infty$ and choose $N^{\prime} \ge N$ with $M/N^{\prime} \le \epsilon/2$. For all $n \ge N^{\prime}$, splitting the sum at $N$ gives $\vert n^{-1}\sum _ {i=1}^{n} a _ {i} - a\vert$ ${} = \vert n^{-1}\sum _ {i=1}^{n} (a _ {i} - a)\vert$ ${} \le n^{-1}\sum _ {i=1}^{N} \vert a _ {i} - a\vert + n^{-1}\sum _ {i=N+1}^{n} \vert a _ {i} - a\vert$ ${} \le M/n + ((n - N)/n)(\epsilon/2)$ ${} \le \epsilon/2 + \epsilon/2$ ${} = \epsilon$. (This is the uniform-weight $w _ {n i} = 1/n$ specialization of `Theorem A.5`; its converse fails for bounded oscillating sequences such as $a _ {i} = (-1)^{i}$, where $n^{-1}\sum _ {i=1}^{n} a _ {i} \to 0$ while $(a _ {i})$ diverges.)

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 43-43; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L191-L196). Also: [`theorem_A_4_Icc`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L198-L205)

---

### Theorem A.5

**Depends on:** Definition A.1, Definition A.5

**Regime.** deterministic; triangular weights w\_{ni} with w\_{ni} -> 0 for each i, unit row sums, and bounded absolute row sums; sequence a_n -> a

**Delivers.** convergence of weighted averages sum\_{i=1}^n w\_{ni} a_i to a as n -> infinity

**Statement.**
**Theorem A.5** **Toeplitz Lemma**. Suppose $w _ {n i}$ satisfies $w _ {n i} \rightarrow 0$ as $n \rightarrow \infty$ for all $i, \sum _ {i=1}^{n} w _ {n i}=1$, and $\sum _ {i=1}^{n}\left\vert w _ {n i}\right\vert\lt\infty$. If $a _ {n} \rightarrow a$ then $\sum _ {i=1}^{n} w _ {n i} a _ {i} \rightarrow a$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** The third weight condition prints $\text{'}\sum _ {i=1}^{n} \vert w _ {ni}\vert \lt \infty$', which holds automatically for every fixed finite $n$ and does not suffice for the conclusion (for instance, $w _ {n,n-1} = -n$, $w _ {n,n} = n+1$, $w _ {n,i} = 0$ for $i \leq n-2$, and $a _ n = (-1)^n n^{-1/2} \rightarrow 0$). The Toeplitz Lemma requires the absolute row sums $\sum _ {i=1}^{n} \vert w _ {ni}\vert$ to be bounded uniformly in $n$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.5): Because $\sum _ {i=1}^{n} \vert w _ {ni}\vert \lt \infty$ holds trivially for every fixed finite $n$, the third hypothesis must be read as the *uniform* row-sum bound $C := \sup _ {n \ge 1} \sum _ {i=1}^{n} \vert w _ {ni}\vert \lt \infty$ (see addendum; cf. Davidson (1994, Lemma 2.34), where row normalization also relaxes from $\sum _ {i=1}^{n} w _ {ni} = 1$ to $\lim _ {n \to \infty} \sum _ {i=1}^{n} w _ {ni} = 1$), and assume $a _ {n} \to a \in ℝ$ finite. *Proof*: Write $\sum _ {i=1}^{n} w _ {ni} a _ {i} - a = \sum _ {i=1}^{n} w _ {ni}(a _ {i} - a) + a(\sum _ {i=1}^{n} w _ {ni} - 1)$, where the second term vanishes identically when $\sum _ {i=1}^{n} w _ {ni} = 1$ (and tends to ${0}$ whenever $\sum _ {i=1}^{n} w _ {ni} \to 1$). Given ${\epsilon \gt 0}$, choose $N \ge 1$ such that $\vert a _ {i} - a\vert \le \epsilon / (2(C + 1))$ for all $i \gt N$, set $B := \max _ {1 \le i \le N} \vert a _ {i} - a\vert \ge 0$, and use $\lim _ {n \to \infty} w _ {ni} = 0$ ($1 \le i \le N$) to choose $N^{\prime} \ge N$ such that $\vert w _ {ni}\vert \le \epsilon / (2N(B + 1))$ for all $n \ge N^{\prime}$ and $1 \le i \le N$. Then for all $n \ge N^{\prime}$, $\vert\sum _ {i=1}^{n} w _ {ni}(a _ {i} - a)\vert \le \sum _ {i=1}^{N} \vert w _ {ni}\vert\thinspace\vert a _ {i} - a\vert + \sum _ {i=N+1}^{n} \vert w _ {ni}\vert\thinspace\vert a _ {i} - a\vert \le N \cdot \frac{\epsilon B}{2N(B + 1)} + \frac{\epsilon}{2(C + 1)} \sum _ {i=N+1}^{n} \vert w _ {ni}\vert \lt \frac{\epsilon}{2} + \frac{\epsilon C}{2(C + 1)} \lt \epsilon$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 45-45; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L273-L285). Also: [`theorem_A_5_eventually`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L207-L271)

---

### Theorem A.6

**Depends on:** Definition A.1, Definition A.5, Definition A.6

**Regime.** deterministic; sequence a_i such that sum\_{i=1}^n i^{-1} a_i converges to a finite limit a as n -> infinity

**Delivers.** convergence n^{-1} sum\_{i=1}^n a_i -> 0 as n -> infinity

**Statement.**
**Theorem A.6** **Kronecker Lemma**. If $\sum _ {i=1}^{n} i^{-1} a _ {i} \rightarrow a\lt\infty$ as $n \rightarrow \infty$ then $n^{-1} \sum _ {i=1}^{n} a _ {i} \rightarrow 0$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.6): Here $\text{"}a \lt \infty$\" requires $a \in ℝ$ to be a *finite* real limit ($\vert a\vert \lt \infty$; for $a _ {i} = -i$, $\sum _ {i=1}^{n} i^{-1} a _ {i} = -n \to -\infty$, while $n^{-1}\sum _ {i=1}^{n} a _ {i} = -(n + 1)/2 \not\to 0$), with arbitrary signed real terms $a _ {i} \in ℝ$ (cf. Davidson (1994, Lemma 2.35), which states $x _ {t} \gt 0$ although the Abel summation proof requires no sign restriction on $a _ {i}$). *Proof*: Set $s _ {0} := 0$ and $s _ {i} := \sum _ {j=1}^{i} j^{-1} a _ {j}$ for $i \ge 1$, so $a _ {i} = i(s _ {i} - s _ {i-1})$ and $s _ {n} \to a \in ℝ$. Summation by parts (Abel's transformation) yields $\sum _ {i=1}^{n} a _ {i} = \sum _ {i=1}^{n} i s _ {i} - \sum _ {i=1}^{n} i s _ {i-1} = n s _ {n} + \sum _ {i=1}^{n-1} i s _ {i} - \sum _ {i=1}^{n-1} (i + 1) s _ {i} = n s _ {n} - \sum _ {i=1}^{n-1} s _ {i}$. Dividing by $n$ (for $n \ge 2$) gives $n^{-1}\sum _ {i=1}^{n} a _ {i} = s _ {n} - \frac{n-1}{n}((n - 1)^{-1}\sum _ {i=1}^{n-1} s _ {i}) \to a - 1 \cdot a = 0$ by `Theorem A.4` (Cesàro Means). More generally (Davidson (1994, Lemma 2.35), fundamental to Kolmogorov's Strong Law of Large Numbers), for any positive non-decreasing sequence $0 \lt b _ {1} \le b _ {2} \le \cdots \uparrow \infty$ (positivity and monotonicity to $+\infty$ are essential: if $b _ {i} \equiv 1$, $b _ {n}^{-1}\sum _ {i=1}^{n} a _ {i} \to a \ne 0$ when $a \ne 0$), convergence of $s _ {n} := \sum _ {i=1}^{n} b _ {i}^{-1} a _ {i}$ to $a \in ℝ$ gives $\sum _ {i=1}^{n} a _ {i} = \sum _ {i=1}^{n} b _ {i}(s _ {i} - s _ {i-1}) = b _ {n}s _ {n} - \sum _ {i=1}^{n-1}(b _ {i+1} - b _ {i})s _ {i}$, so $b _ {n}^{-1}\sum _ {i=1}^{n} a _ {i} = s _ {n} - \sum _ {i=1}^{n-1} w _ {ni}s _ {i} \to a - a = 0$ by the asymptotic-sum form of `Theorem A.5` applied to $w _ {ni} := (b _ {i+1} - b _ {i})/b _ {n} \ge 0$ ($1 \le i \le n - 1$, $w _ {n n} := 0$), since $w _ {ni} \to 0$ for each $i$ and $\sum _ {i=1}^{n} \vert w _ {ni}\vert = \sum _ {i=1}^{n} w _ {ni} = (b _ {n} - b _ {1})/b _ {n} \in [0, 1]$ tends to ${1}$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 47-47; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L300-L330)

---

### Definition A.8

**Depends on:** none

**Statement.**
**Definition A.8** For a positive integer $n$, the **factorial** $n!$ is the product of all integers between 1 and $n$ :

$$
    n!=n \times(n-1) \times \cdots \times 1=\prod _ {i=1}^{n} i
$$

Furthermore, ${0}!=1$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 53-59; manuscript p. 373.

---

### Result (A.3 factorial recurrence)

**Depends on:** Definition A.8

**Regime.** deterministic; positive integer n

**Delivers.** factorial recurrence identity

**Statement.**
A simple recurrance property is $n!=n \times(n-1)!$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of factorial recurrence): Holds for every positive integer $n \in ℤ _ {\ge 1}$ (`Nat.factorial_succ` in `Mathlib`: $(m + 1)! = (m + 1) \cdot m!$ for $m \in ℕ$; at $n = 0$, $(n - 1)! = (-1)!$ is undefined). *Proof*: By `Definition A.8`, for $n = 1$ we have $1! = \prod _ {i=1}^{1} i = 1 = 1 \times 1 = 1 \times 0!$; for any integer $n \ge 2$, splitting off the $i = n$ factor of the finite product gives $n! = \prod _ {i=1}^{n} i = n \times \prod _ {i=1}^{n-1} i = n \times (n - 1)!$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 61-61; manuscript p. 373.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L334-L338)

---

### Definition A.9

**Depends on:** none

**Statement.**
**Definition A.9** For a positive integer $n$, the **double factorial** $n!!$ is the product of every second positive integer up to $n$ :

$$
    n!!=n \times(n-2) \times(n-4) \times \cdots=\prod _ {i=0}^{\lceil n / 2\rceil-1}(n-2 i)
$$

Furthermore, ${0}!!=1$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 63-69; manuscript p. 373.

---

### Result (A.3 double factorial identities)

**Depends on:** Definition A.8, Definition A.9

**Regime.** deterministic; positive integers n and m

**Delivers.** product, recurrence, and factorial representations for even and odd double factorials

**Statement.**
For even $n$

$$
    n!!=\prod _ {i=1}^{n / 2} 2 i .
$$

For odd $n$

$$
    n!!=\prod _ {i=1}^{(n+1) / 2}(2 i-1) .
$$

The double factorial satisfies the recurrance property $n!!=n \times(n-2)!!$

The double factorial can be written in terms of the factorial as follows. For even and odd integers we have:

$$
    \begin{aligned}
    (2 m)!! & =2^{m} m! \cr
    (2 m-1)!! & =\frac{(2 m)!}{2^{m} m!}
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of double factorial identities): Exact integer domains and proofs from `Definition A.8` and `Definition A.9` (`Nat.doubleFactorial` in `Mathlib`; used for even standard normal moments $𝔼[Z^{2m}] = (2m - 1)!!$ in `Theorem 5.4`): (1) For any even integer $n = 2m$ with $m \ge 1$ (and at $m = 0$ under the empty-product convention $\prod _ {i=1}^{0} 2i = 1 = 0!!$), $\lceil n/2 \rceil - 1 = m - 1$, and reindexing $j = m - i$ reverses $(2m)!! = \prod _ {i=0}^{m-1}(2m - 2i) = \prod _ {j=1}^{m} (2j)$. (2) For any positive odd integer $n = 2m - 1$ with $m \ge 1$, $\lceil (2m - 1)/2 \rceil - 1 = m - 1$, and reindexing $j = m - i$ gives $(2m - 1)!! = \prod _ {i=0}^{m-1}(2m - 1 - 2i) = \prod _ {j=1}^{m}(2j - 1)$. (3) Under `Definition A.9` (which defines $k!!$ only for integers $k \ge 0$), the recurrence $n!! = n \times (n - 2)!!$ (`Nat.doubleFactorial_add_two` in `Mathlib`) holds for all integers $n \ge 2$: at $n = 2$, $2!! = 2 = 2 \times 0!!$, while for $n \ge 3$ separating $i = 0$ and setting $k = i - 1$ (using $\lceil n/2 \rceil - 1 = \lceil (n - 2)/2 \rceil$) gives $n!! = n \prod _ {k=0}^{\lceil (n-2)/2 \rceil - 1}((n - 2) - 2k) = n \times (n - 2)!!$ (extending to $n = 1$ requires adopting the convention $(-1)!! := 1$). (4) For $m \ge 0$, factoring ${2}$ out of each of the $m$ factors in $(2m)!! = \prod _ {j=1}^{m}(2j)$ gives $(2m)!! = 2^{m}\prod _ {j=1}^{m} j = 2^{m}m!$ (`Nat.doubleFactorial_two_mul`); for $m \ge 1$, partitioning $\lbrace1, \dots, 2m\rbrace$ into its $m$ even and $m$ odd elements gives $(2m)! = (\prod _ {j=1}^{m} 2j)(\prod _ {j=1}^{m}(2j - 1)) = 2^{m}m!(2m - 1)!!$, and dividing by $2^{m}m! \gt 0$ yields $(2m - 1)!! = (2m)!/(2^{m}m!)$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 71-92; manuscript p. 373.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L412-L425)

---

### Definition A.10

**Depends on:** Definition A.5, Definition A.6, Definition A.8

**Statement.**
**Definition A.10** The **exponential function** is $e^{x}=\exp (x)=\sum _ {i=0}^{\infty} \frac{x^{i}}{i!}$

**Note (addendum).** Mathematical completion: Well-posedness of $\exp(x) = \sum _ {i=0}^{\infty} x^{i}/i!$ for every $x \in ℝ$ (and $x \in ℂ$; `NormedSpace.exp` / `Real.exp` in `Mathlib`, Rudin (1976, Equation 8.1)) requires the power-series convention $x^{0} := 1$ at $x = 0$ (so $\exp(0) = 1/0! = 1$) together with global absolute convergence: for $x \ne 0$, setting $c _ {i} := \vert x\vert^{i}/i! \gt 0$ gives $\lim _ {i \to \infty} (c _ {i+1}/c _ {i}) = \lim _ {i \to \infty} \vert x\vert/(i + 1) = 0 \lt 1$, so $\sum _ {i=0}^{\infty} x^{i}/i!$ converges absolutely by item 2 of `Theorem A.3` (and converges uniformly on every compact interval $[-R, R]$ since $\vert x\vert^{i}/i! \le R^{i}/i!$ with $\sum _ {i=0}^{\infty} R^{i}/i! \lt \infty$). Also note that $e^{x}$ is introduced here as synonymous notation for $\exp(x)$; once $e := \exp(1)$ and $\log(e) = 1$ are proved in `Theorem A.7` and `Theorem A.8`, this agrees with general real exponentiation $a^{x} := \exp(x \log a)$ (`Real.rpow_def_of_pos`) at $a = e$.

**Note.** The opening paragraph of the section introduces general exponentials $a^{x}$ and notes $e \simeq 2.718\ldots$. Section A.4 Exponential. Source passage: Appendix_A/Appendix_A.md, lines 98-98; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.7

**Depends on:** Definition A.1, Definition A.5, Definition A.6, Definition A.8, Definition A.10

**Regime.** deterministic; real arguments x, a, b in R

**Delivers.** series value of e, limit representation, algebraic laws, positivity, strict monotonicity, and convexity of exp(x)

**Statement.**
**Theorem A.7** **Properties of the exponential function**

1. $e=e^{0}=\exp (0)=\sum _ {i=0}^{\infty} \frac{1}{i!}$
2. $\exp (x)=\lim _ {n \rightarrow \infty}\left(1+\frac{x}{n}\right)^{n}$
3. $\left(e^{a}\right)^{b}=e^{a b}$
4. $e^{a+b}=e^{a} e^{b}$
5. $\exp (x)$ is strictly increasing on $ℝ$, everywhere positive, and convex.

**Proof.** Not proved in source.

**Note (printed slip).** Item 1 prints $\text{'}e = e^{0} = \exp(0) = \sum _ {i=0}^{\infty} \frac{1}{i!}$'; read $\text{'}e = e^{1} = \exp(1) = \sum _ {i=0}^{\infty} \frac{1}{i!}$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.7): Non-circular proofs of all five properties directly from `Definition A.10` for all $x, a, b \in ℝ$ (Rudin (1976, Theorem 8.6)): (1) Evaluating `Definition A.10` at $x = 1$ gives the corrected formula $e := e^{1} = \exp(1) = \sum _ {i=0}^{\infty} 1/i!$ (see printed-slip note; $x = 0$ gives $\exp(0) = 1$). (4) (`Real.exp_add` in `Mathlib`) Since $\sum _ {j=0}^{\infty} \vert a\vert^{j}/j!$ and $\sum _ {k=0}^{\infty} \vert b\vert^{k}/k!$ converge absolutely, Cauchy's product theorem for absolutely convergent series (Rudin (1976, Theorem 3.50)) and the binomial theorem $(a + b)^{m} = \sum _ {j=0}^{m} \binom{m}{j} a^{j} b^{m-j}$ give $\exp(a)\exp(b) = \sum _ {m=0}^{\infty} (\sum _ {j=0}^{m} \frac{a^{j}}{j!}\frac{b^{m-j}}{(m-j)!}) = \sum _ {m=0}^{\infty} \frac{1}{m!}\sum _ {j=0}^{m} \binom{m}{j} a^{j} b^{m-j} = \sum _ {m=0}^{\infty} (a + b)^{m}/m! = \exp(a + b)$. (5) (`Real.exp_pos`, `Real.exp_strictMono`, `strictConvexOn_exp` in `Mathlib`) For $x \gt 0$, all series terms are positive so $\exp(x) \gt 1 + x \gt 1 \gt 0$; by item 4, $\exp(x)\exp(-x) = \exp(0) = 1$, whence $\exp(-x) = 1/\exp(x) \gt 0$, proving $\exp(x) \gt 0$ on $ℝ$. If $x \lt y$, then $y - x \gt 0$ gives $\exp(y) = \exp(x)\exp(y - x) \gt \exp(x)$ (strictly increasing). Moreover, $\vert\exp(h) - 1\vert \le \sum _ {i=1}^{\infty} \vert h\vert^{i}/i! \le \vert h\vert\exp(\vert h\vert) \to 0$ as $h \to 0$ gives $\vert\exp(x + h) - \exp(x)\vert = \exp(x)\vert\exp(h) - 1\vert \to 0$ (continuity on $ℝ$), and $\frac{1}{2}(\exp(u) + \exp(v)) - \exp((u + v)/2) = \frac{1}{2}(\exp(u/2) - \exp(v/2))^{2} \ge 0$ (strictly ${\gt 0}$ for $u \ne v$) gives strict midpoint convexity: induction gives $\exp(\lambda u + (1 - \lambda)v) \le \lambda \exp(u) + (1 - \lambda)\exp(v)$ for dyadic rationals $\lambda = k/2^{m} \in [0, 1]$, continuity extends this to all $\lambda \in [0, 1]$, and for $u \ne v$, $\lambda \in (0, 1)$, choosing ${\delta \gt 0}$ with $[\lambda - \delta, \lambda + \delta] \subset [0, 1]$ and $z _ {\pm} := (\lambda \pm \delta)u + (1 - \lambda \mp \delta)v$ gives $\exp(\lambda u + (1 - \lambda)v) = \exp((z _ {-} + z _ {+})/2) \lt \frac{1}{2}(\exp(z _ {-}) + \exp(z _ {+})) \le \lambda \exp(u) + (1 - \lambda)\exp(v)$ (strict convexity). (3) (`Real.exp_mul` in `Mathlib`) Induction on item 4 and $\exp(-a) = \exp(a)^{-1}$ give $(\exp(a))^{b} = \exp(ab)$ for $b \in ℤ$, unique positive roots extend this to $b \in ℚ$, and defining $u^{b} := \exp(b \log u)$ for $u \gt 0, b \in ℝ$ via `Definition A.11` gives $(\exp(a))^{b} = \exp(b \log(\exp(a))) = \exp(ab)$. (2) (`Real.tendsto_one_add_div_pow_exp` in `Mathlib`) By the binomial theorem, $(1 + x/n)^{n} = \sum _ {i=0}^{n} \frac{x^{i}}{i!} c _ {n,i}$ where $c _ {n,i} := \prod _ {k=0}^{i-1}(1 - k/n)$ satisfies $c _ {n,i} \in (0, 1]$ for $0 \le i \le n$ and $\lim _ {n \to \infty} c _ {n,i} = 1$ for each fixed $i$; for any cutoff $M \ge 1$ and $n \gt M$, $0 \le 1 - c _ {n,i} \lt 1$ ($0 \le i \le n$) yields $\vert\exp(x) - (1 + x/n)^{n}\vert = \vert\sum _ {i=0}^{n} \frac{x^{i}}{i!}(1 - c _ {n,i}) + \sum _ {i=n+1}^{\infty} \frac{x^{i}}{i!}\vert \le \sum _ {i=0}^{M} \frac{\vert x\vert^{i}}{i!}(1 - c _ {n,i}) + \sum _ {i=M+1}^{\infty} \frac{\vert x\vert^{i}}{i!}$, which is made $\lt \epsilon$ by choosing $M$ with tail $\lt \epsilon/2$ and then $n$ large so the finite sum is $\lt \epsilon/2$.

**Note.** Section A.4 Exponential. Source passage: Appendix_A/Appendix_A.md, lines 100-106; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L67-L76). Also: [`theorem_A_7_part1`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L32-L40), [`theorem_A_7_part5`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L60-L65)

---

### Definition A.11

**Depends on:** Definition A.10

**Statement.**
**Definition A.11** The **logarithm** is the function on $(0, \infty)$ which satisfies $\exp (\log (x))=x$, or equivalently $\log (\exp (x))=x$.

**Note (addendum).** Mathematical completion: Defining $\log : (0, \infty) \to ℝ$ as the inverse of $\exp$ (`Real.log` in `Mathlib`; Rudin (1976, Theorem 8.6)) requires verifying that $\exp : ℝ \to (0, \infty)$ is a bijection. By item 5 of `Theorem A.7`, $\exp$ maps $ℝ$ into $(0, \infty)$ and is strictly increasing (hence injective) and continuous; for $y \gt 0$, $\exp(y) \gt 1 + y \to +\infty$ as $y \to +\infty$ and $\exp(-y) = 1/\exp(y) \lt 1/(1 + y) \to 0$ as $y \to +\infty$, so for any $x \in (0, \infty)$ choosing $R \gt \max(x, 1/x)$ gives $\exp(-R) \lt x \lt \exp(R)$ and the Intermediate Value Theorem (Rudin (1976, Theorem 4.23)) yields $y \in (-R, R)$ with $\exp(y) = x$. Note also that the two defining identities have distinct domains: $\exp(\log(x)) = x$ (`Real.exp_log`) holds for all $x \in (0, \infty)$, whereas $\log(\exp(y)) = y$ (`Real.log_exp`) holds for all $y \in ℝ$.

**Note.** Throughout the book, $\text{'}\log$' denotes the natural logarithm (the inverse of $\exp$). Section A.5 Logarithm. Source passage: Appendix_A/Appendix_A.md, lines 112-112; manuscript p. 374.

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
5. $\log (x)$ is strictly increasing on $ℝ _ {+}$ and concave.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.8): Implicit domain hypotheses are $a \gt 0, b \gt 0$ in item 1 (for $a, b \lt 0$, $\log(ab)$ is defined while $\log(a), \log(b)$ are not), $a \gt 0$ and $b \in ℝ$ in item 2 (with $a^{b} := \exp(b \log a){}$), and $ℝ _ {+} := (0, \infty)$ in item 5 (`Real.log_mul`, `Real.log_rpow`, `Real.log_one`, `Real.log_exp`, `Real.strictMonoOn_log`, and `strictConcaveOn_log_Ioi` in `Mathlib`; Rudin (1976, Theorem 8.6)). *Proofs* via `Theorem A.7` and `Definition A.11`: (1) $\exp(\log(a) + \log(b)) = \exp(\log(a))\exp(\log(b)) = ab = \exp(\log(ab))$, and injectivity of $\exp$ gives $\log(ab) = \log(a) + \log(b)$; (2) $\log(a^{b}) = \log(\exp(b \log a)) = b \log(a)$; (3) $\exp(0) = 1$ gives $\log(1) = 0$; (4) $\exp(1) = e$ gives $\log(e) = 1$; (5) if $0 \lt x \lt y$, strict monotonicity of $\exp$ prevents $\log(x) \ge \log(y)$ (else $x = \exp(\log x) \ge \exp(\log y) = y$), so $\log(x) \lt \log(y)$, and for $x, y \gt 0$ ($x \ne y$) and $\lambda \in (0, 1)$, strict convexity of $\exp$ (`Theorem A.7` item 5) at $u = \log x \ne v = \log y$ gives $\exp(\lambda u + (1 - \lambda)v) \lt \lambda x + (1 - \lambda)y$, to which applying strictly increasing $\log$ yields strict concavity $\lambda \log(x) + (1 - \lambda)\log(y) \lt \log(\lambda x + (1 - \lambda)y)$ (with equality at $x = y$ or ${\lambda \in \lbrace0, 1\rbrace}$). Strict concavity of $\log$ immediately yields the weighted AM–GM and Young inequalities (`hansen_2022_econometrics :: Result (Geometric Mean Inequality B.4)`), namely $uv \le u^{p}/p + v^{q}/q$ for $u, v \ge 0$ and $p, q \gt 1$ with ${1}/p + 1/q = 1$ (apply concavity of $\log$ to $u^{p}, v^{q} \gt 0$ with weights ${1}/p, 1/q$), while for any convex $\varphi : I \to ℝ$ on an interval $I$, supporting-line subgradient bounds yield Jensen's inequality (`Theorem 2.12`; `hansen_2022_econometrics :: Result (Jensen's Inequality B.2)` and `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)`).

**Note.** Section A.5 Logarithm. Source passage: Appendix_A/Appendix_A.md, lines 114-120; manuscript p. 374.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L111-L122). Also: [`theorem_A_8_part1`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L80-L84), [`theorem_A_8_part5`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L104-L109)

---

[Next part](part_02.md)
