[Econometrics: records](../README.md) / [`appendix_b`](../appendix_b.md) / part 3 of 5

### Result (Matrix Cauchy-Schwarz Inequality B.33)

**Depends on:** none

**Regime.** random vectors X in R^m and Y in R^ell; second moments left implicit

**Delivers.** Loewner-order matrix Cauchy-Schwarz inequality E[YX'] (E[XX'])^- E[XY'] <= E[YY']

**Statement.**
**Matrix Cauchy-Schwarz Inequality**. Tripathi (1999). For any random $X \in ℝ^{m}$ and $Y \in ℝ^{\ell}$,

$$
    𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-} 𝔼\left[X Y^{\prime}\right] \leq 𝔼\left[Y Y^{\prime}\right] . \qquad (\text{B.33})
$$

**Proof.**
**Proof of Matrix Cauchy-Schwarz Inequality (B.33)**. Define $e=Y-𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-} X$. Note that $𝔼\left[e e^{\prime}\right] \geq 0$ is positive semi-definite. We can calculate that

$$
    𝔼\left[e e^{\prime}\right]=𝔼\left[Y Y^{\prime}\right]-\left(𝔼\left[Y X^{\prime}\right]\right)\left(𝔼\left[X X^{\prime}\right]\right)^{-} 𝔼\left[X Y^{\prime}\right] .
$$

Since the left-hand-side is positive semi-definite, so is the right-hand-side. This means

$$
    𝔼\left[Y Y^{\prime}\right] \geq 𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-} 𝔼\left[X Y^{\prime}\right]
$$

as stated.

**Note (addendum).** Mathematical completion (moment hypotheses, nullspace inclusion, and generalized-inverse invariance): Assume $k, \ell \ge 1$ and $X \in ℝ^{k}$, $Y \in ℝ^{\ell}$ are Borel-measurable random vectors with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert Y\Vert^{2} \lt \infty$, so $\boldsymbol{\Sigma} _ {XX} := 𝔼[XX^{\prime}] \in ℝ^{k \times k}$, $\boldsymbol{\Sigma} _ {YX} := 𝔼[YX^{\prime}] = \boldsymbol{\Sigma} _ {XY}^{\prime} \in ℝ^{\ell \times k}$, and $\boldsymbol{\Sigma} _ {YY} := 𝔼[YY^{\prime}] \in ℝ^{\ell \times \ell}$ are finite by `Result (Cauchy-Schwarz Inequality B.32)` (without second moments $𝔼[YY^{\prime}]$ need not exist; cf. Tripathi (1999) and Horn and Johnson (2012, Theorem 7.7.9)). Two algebraic steps omitted in the printed expansion of $𝔼[ee^{\prime}]$ for $e = Y - \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}X$ verify (B.33) for *any* generalized inverse $\boldsymbol{\Sigma} _ {XX}^{-}$ satisfying $\boldsymbol{\Sigma} _ {XX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX} = \boldsymbol{\Sigma} _ {XX}$ (including the Moore–Penrose inverse of `Definition (A.6 Moore-Penrose generalized inverse)`, where `Theorem A.4` part 7 additionally gives $(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime} = \boldsymbol{\Sigma} _ {XX}^{-}$ and $\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX}\boldsymbol{\Sigma} _ {XX}^{-} = \boldsymbol{\Sigma} _ {XX}^{-}$): first, for any $𝒗 \in ℝ^{k}$ with $\boldsymbol{\Sigma} _ {XX}𝒗 = 𝟎$, $𝔼[(𝒗^{\prime}X)^{2}] = 𝒗^{\prime}\boldsymbol{\Sigma} _ {XX}𝒗 = 0$ implies $𝒗^{\prime}X = 0$ $ℙ$-a.s. and hence $\boldsymbol{\Sigma} _ {YX}𝒗 = 𝔼[Y(X^{\prime}𝒗)] = 𝟎$, proving $\ker(\boldsymbol{\Sigma} _ {XX}) \subseteq \ker(\boldsymbol{\Sigma} _ {YX})$. Since $\boldsymbol{\Sigma} _ {XX}(𝑰 _ {k} - \boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX}) = 𝟎$, every column of $𝑰 _ {k} - \boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX}$ lies in $\ker(\boldsymbol{\Sigma} _ {XX}) \subseteq \ker(\boldsymbol{\Sigma} _ {YX})$, so $\boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX} = \boldsymbol{\Sigma} _ {YX}$ (and by transposition $\boldsymbol{\Sigma} _ {XX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {XY}$). Second, expanding $𝔼[ee^{\prime}] = \boldsymbol{\Sigma} _ {YY} - \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XY} - \boldsymbol{\Sigma} _ {YX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY} + \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}(\boldsymbol{\Sigma} _ {XX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY}) = \boldsymbol{\Sigma} _ {YY} - \boldsymbol{\Sigma} _ {YX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY}$ and noting $\boldsymbol{\Sigma} _ {YX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY} = (\boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX})(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XY}$ shows that $\boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XY}$ is symmetric, invariant to the choice of generalized inverse $\boldsymbol{\Sigma} _ {XX}^{-}$ (for two generalized inverses $𝑮 _ {1}, 𝑮 _ {2}$, the first step gives $\boldsymbol{\Sigma} _ {YX}𝑮 _ {1}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {YX}𝑮 _ {2}\boldsymbol{\Sigma} _ {XX}𝑮 _ {1}\boldsymbol{\Sigma} _ {XX}𝑮 _ {2}^{\prime}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {YX}𝑮 _ {2}\boldsymbol{\Sigma} _ {XX}𝑮 _ {2}^{\prime}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {YX}𝑮 _ {2}\boldsymbol{\Sigma} _ {XY}$), and satisfies $\boldsymbol{\Sigma} _ {YY} - \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XY} = 𝔼[ee^{\prime}] \ge 0$ in Loewner order, with equality iff $Y = \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}X$ $ℙ$-a.s.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 217-221; proof lines 546-558; manuscript p. 982.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Tripathi, Gautam (1999): “A matrix extension of the Cauchy-Schwarz inequality,” *Economics Letters*, 63, 1-3. · [DOI 10.1016/s0165-1765(99)00014-2](https://doi.org/10.1016/s0165-1765%2899%2900014-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1831-L1887). Also: [`result_matrix_cauchy_schwarz_inequality_ginv_invariant`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1889-L1956)

---

### Result (Minkowski's Inequality B.34)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.16

**Regime.** random m x n matrices X and Y; exponent p left unstated in the printed statement (requires p >= 1)

**Delivers.** L^p triangle inequality (E&#124;&#124;X + Y&#124;&#124;^p)^{1/p} <= (E&#124;&#124;X&#124;&#124;^p)^{1/p} + (E&#124;&#124;Y&#124;&#124;^p)^{1/p}

**Statement.**
**Minkowski's Inequality**. For any random $m \times n$ matrices $X$ and $Y$,

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.16."

**Note (addendum).** The statement leaves $p$ unquantified; Minkowski's inequality requires $p \geq 1$ (as in (B.13) and Theorem 4.16 of Probability and Statistics for Economists). For $0 \lt p \lt 1$ the inequality fails (for example, with $p = 1/2$ and $X = \mathbb{1}(A)$, $Y = \mathbb{1}(A^c)$ where $ℙ[A] = 1/2$, the left-hand side is ${1}$ while the right-hand side is $(1/2)^2 + (1/2)^2 = 1/2$).

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{p}$ Minkowski inequality): Complementing the addendum that $p \ge 1$ is required, assume $m, n \ge 1$, $1 \le p \lt \infty$, and $X, Y : (\Omega, ℱ, ℙ) \to ℝ^{m \times n}$ are Borel-measurable random matrices with $𝔼\Vert X\Vert^{p} \lt \infty$ and $𝔼\Vert Y\Vert^{p} \lt \infty$, under either the spectral norm $\Vert\cdot\Vert$ or the Frobenius norm $\Vert\cdot\Vert _ {F}$ (`MeasureTheory.eLpNorm_add_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 4.16` and Davidson (1994, Theorem 9.27)). *Proof*: Set $U := \Vert X\Vert \ge 0$ and $V := \Vert Y\Vert \ge 0$; by `Result (Triangle Inequality B.16)`, $\Vert X + Y\Vert \le U + V$ pointwise, so $(𝔼\Vert X + Y\Vert^{p})^{1/p} \le (𝔼[(U + V)^{p}])^{1/p}$. If $p = 1$, linearity of expectation gives $𝔼[U + V] = 𝔼[U] + 𝔼[V]$, proving (B.34). Suppose $1 \lt p \lt \infty$ and set $q := p/(p - 1) \in (1, \infty)$ ($\frac{1}{p} + \frac{1}{q} = 1$). First, `Result (Loève's cr Inequality B.5)` (display (B.7)) gives $(U + V)^{p} \le 2^{p-1}(U^{p} + V^{p})$, so $s := 𝔼[(U + V)^{p}] \le 2^{p-1}(𝔼[U^{p}] + 𝔼[V^{p}]) \lt \infty$. If $s = 0$, then $s^{1/p} = 0 \le (𝔼[U^{p}])^{1/p} + (𝔼[V^{p}])^{1/p}$ trivially. If $s \in (0, \infty)$, note $(p - 1)q = p$ so $W := (U + V)^{p-1}$ satisfies $𝔼[W^{q}] = s \lt \infty$; applying scalar `Result (Hölder's Inequality B.31)` to $U W$ and $V W$ gives $s = 𝔼[UW] + 𝔼[VW] \le ((𝔼[U^{p}])^{1/p} + (𝔼[V^{p}])^{1/p})s^{1/q}$, and dividing by $s^{1/q} = s^{1 - 1/p} \in (0, \infty)$ yields $s^{1/p} \le (𝔼\Vert X\Vert^{p})^{1/p} + (𝔼\Vert Y\Vert^{p})^{1/p}$, proving (B.34).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 223-227; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1967-L1991)

---

### Result (Lyapunov's Inequality B.35)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.11

**Regime.** random m x n matrix X; exponents 0 < r <= p; no moment condition stated explicitly

**Delivers.** monotonicity of L^r matrix norms (E&#124;&#124;X&#124;&#124;^r)^{1/r} <= (E&#124;&#124;X&#124;&#124;^p)^{1/p}

**Statement.**
**Lyapunov's Inequality**. For any random $m \times n$ matrix $X$ and any $0\lt r \leq p$,

$$
    \left(𝔼\Vert X\Vert^{r}\right)^{1 / r} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p} . \qquad (\text{B.35})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.11."

**Note (addendum).** Mathematical completion (omitted proof of $L^{r}\text{–}L^{p}$ Lyapunov monotonicity): Assume $m, n \ge 1$, $0 \lt r \le p \lt \infty$, and $X : (\Omega, ℱ, ℙ) \to ℝ^{m \times n}$ is a Borel-measurable random matrix under any matrix norm $\Vert\cdot\Vert$ (`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.11` and Davidson (1994, Theorem 9.23)). *Proof*: In $[0, \infty]$, if $𝔼\Vert X\Vert^{p} = \infty$ then $(𝔼\Vert X\Vert^{r})^{1/r} \le \infty = (𝔼\Vert X\Vert^{p})^{1/p}$ holds trivially. Assume $𝔼\Vert X\Vert^{p} \lt \infty$; since $u^{r} \le 1 + u^{p}$ for all $u \ge 0$ when $0 \lt r \le p$ ($u^{r} \le 1$ on $[0, 1]$ and $u^{r} \le u^{p}$ on $(1, \infty){}$), $Z := \Vert X\Vert^{r} \ge 0$ satisfies $𝔼[Z] \le 1 + 𝔼\Vert X\Vert^{p} \lt \infty$. Because $s := p/r \ge 1$, the function $g : ℝ \to ℝ$ defined by $g(z) := \vert z\vert^{s}$ is convex on $ℝ$ and satisfies $g(Z) = Z^{p/r} = \Vert X\Vert^{p} \in L^{1}(ℙ)$; applying `Result (Jensen's Inequality B.27)` gives $(𝔼\Vert X\Vert^{r})^{p/r} = g(𝔼[Z]) \le 𝔼[g(Z)] = 𝔼\Vert X\Vert^{p}$, and raising both nonnegative sides to $1/p \gt 0$ yields $(𝔼\Vert X\Vert^{r})^{1/r} \le (𝔼\Vert X\Vert^{p})^{1/p}$. A finite total measure ($ℙ[\Omega] = 1$) is indispensable: on $((0, \infty), ℬ, \lambda)$ under Lebesgue measure, $f(u) = (1 + u)^{-1}$ has $\Vert f\Vert _ {L^{2}(\lambda)} = 1 \lt \infty = \Vert f\Vert _ {L^{1}(\lambda)}$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 229-233; manuscript p. 983.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L2002-L2020)

---

### Result (Markov's Inequality (standard form) B.36)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.3

**Regime.** random vector X in R^k; non-negative function g(x) >= 0; threshold epsilon > 0

**Delivers.** tail probability bound P[g(X) > epsilon] <= epsilon^{-1} E[g(X)]

**Statement.**
**Markov's Inequality (standard form)**. For any random $X \in ℝ^{k}$, non-negative function $g(x) \geq 0$, and any ${\epsilon\gt0}$,

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.3."

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Let $X : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) and $g : ℝ^{k} \to [0, \infty)$ be Borel measurable, and let ${\epsilon \gt 0}$ (both ${\epsilon \gt 0}$ and nonnegativity $g \ge 0$ are essential: for $g(X) \equiv -2$ and $\epsilon = 1$, $0 \not\le -2$; `MeasureTheory.mul_meas_ge_le_lintegral` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 7.3`). *Proof*: Deduce (B.36) immediately from `Result (Markov's Inequality (strong form) B.37)` via $g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace \le g(X)$, or directly from the everywhere pointwise inequality $\epsilon\thinspace\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace \le \epsilon\thinspace\mathbb{1}\lbrace g(X) \ge \epsilon\rbrace \le g(X)$ (on $\lbrace g(X) \lt \epsilon\rbrace$ the left side is $0 \le g(X)$, and on $\lbrace g(X) \ge \epsilon\rbrace$ it is $\epsilon \le g(X){}$): taking expectations in $[0, \infty]$ gives $\epsilon\thinspace ℙ[g(X) \gt \epsilon] \le \epsilon\thinspace ℙ[g(X) \ge \epsilon] \le 𝔼[g(X)]$, and dividing by ${\epsilon \gt 0}$ yields both (B.36) and the closed-tail strengthening $ℙ[g(X) \ge \epsilon] \le \epsilon^{-1}𝔼[g(X)]$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 235-239; manuscript p. 983.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L49-L86)

---

### Result (Markov's Inequality (strong form) B.37)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.3

**Regime.** random vector X in R^k; non-negative function g(x) >= 0; threshold epsilon > 0

**Delivers.** truncated-moment tail bound P[g(X) > epsilon] <= epsilon^{-1} E[g(X) 1{g(X) > epsilon}]

**Statement.**
**Markov's Inequality (strong form)**. For any random $X \in ℝ^{k}$, non-negative function $g(x) \geq 0$, and any ${\epsilon\gt0}$,

$$
    ℙ[g(X)\gt\epsilon] \leq^{-1} 𝔼[g(X) \mathbb{1}\lbrace g(X)\gt\epsilon\rbrace] . \qquad (\text{B.37})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.3."

**Note (printed slip).** Display (B.37) omits $\epsilon$ before the exponent $-1$, printing $\text{'}\leq^{-1} 𝔼[g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace]$'; read $\text{'}\leq \epsilon^{-1} 𝔼[g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace]$'.

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Complementing the printed slip ($\epsilon^{-1}$), let $X : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) and $g : ℝ^{k} \to [0, \infty)$ be Borel measurable (nonnegativity $g(x) \ge 0$ is needed only on $\lbrace x : g(x) \gt \epsilon\rbrace$, automatic since ${\epsilon \gt 0}$!), and fix ${\epsilon \gt 0}$ (cf. `hansen_2022_probabilitystatistics :: Theorem 7.3` and Davidson (1994, Corollary 9.10)). *Proof*: For every $\omega \in \Omega$, either $g(X(\omega)) \le \epsilon$, in which case $\epsilon\thinspace\mathbb{1}\lbrace g(X(\omega)) \gt \epsilon\rbrace = 0 = g(X(\omega))\mathbb{1}\lbrace g(X(\omega)) \gt \epsilon\rbrace$, or $g(X(\omega)) \gt \epsilon$, in which case $\epsilon\thinspace\mathbb{1}\lbrace g(X(\omega)) \gt \epsilon\rbrace = \epsilon \lt g(X(\omega)) = g(X(\omega))\mathbb{1}\lbrace g(X(\omega)) \gt \epsilon\rbrace$. Integrating the everywhere inequality $\epsilon\thinspace\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace \le g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace$ against $ℙ$ in $[0, \infty]$ and dividing by ${\epsilon \gt 0}$ yields $ℙ[g(X) \gt \epsilon] \le \epsilon^{-1}𝔼[g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace]$ (and similarly $ℙ[g(X) \ge \epsilon] \le \epsilon^{-1}𝔼[g(X)\mathbb{1}\lbrace g(X) \ge \epsilon\rbrace]$), which is strictly tighter than (B.36) whenever $𝔼[g(X)\mathbb{1}\lbrace0 \lt g(X) \le \epsilon\rbrace] \gt 0$ and underpins the Lindeberg truncation arguments of Chapter 6.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 241-245; manuscript p. 983.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L90-L165). Also: [`result_markov_s_inequality_strong_any_sign`](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L167-L211)

---

### Result (Chebyshev's Inequality B.38)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.1

**Regime.** scalar random variable X in R; threshold epsilon > 0; finite variance left implicit

**Delivers.** deviation tail bound P[&#124;X - E[X]&#124; > epsilon] <= epsilon^{-2} var[X]

**Statement.**
**Chebyshev's Inequality**. For any random $X \in ℝ$ and any ${\epsilon\gt0}$,

$$
    ℙ[\vert X-𝔼[X]\vert\gt\epsilon] \leq \epsilon^{-2} \mathop{\mathrm{var}}\nolimits[X] . \qquad (\text{B.38})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.1."

**Note (addendum).** Mathematical completion (moment hypothesis and omitted proof): Let $X : (\Omega, ℱ, ℙ) \to ℝ$ be Borel measurable with $𝔼[X^{2}] \lt \infty$ (so $𝔼\vert X\vert \le (𝔼[X^{2}])^{1/2} \lt \infty$ by `Result (Lyapunov's Inequality B.35)` and $\mu := 𝔼[X] \in ℝ$ exists; if $𝔼\vert X\vert = \infty$, as for $X \sim \mathrm{Cauchy}(0, 1)$, $𝔼[X]$ is undefined, whereas if $𝔼\vert X\vert \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[X] = \infty$, (B.38) holds trivially with $+\infty$ on the right), and let ${\epsilon \gt 0}$ (`ProbabilityTheory.meas_ge_le_variance_div_sq` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 7.1`). *Proof*: Since ${\epsilon \gt 0}$, strict monotonicity of $u \mapsto u^{2}$ on $[0, \infty)$ gives $\lbrace\vert X - \mu\vert \gt \epsilon\rbrace = \lbrace(X - \mu)^{2} \gt \epsilon^{2}\rbrace$ (and $\lbrace\vert X - \mu\vert \ge \epsilon\rbrace = \lbrace(X - \mu)^{2} \ge \epsilon^{2}\rbrace$). Applying `Result (Markov's Inequality (standard form) B.36)` to the nonnegative Borel function $g(x) := (x - \mu)^{2} \ge 0$ at threshold $\epsilon^{2} \gt 0$ yields $ℙ[\vert X - 𝔼[X]\vert \gt \epsilon] \le ℙ[\vert X - 𝔼[X]\vert \ge \epsilon] \le \epsilon^{-2}𝔼[(X - 𝔼[X])^{2}] = \epsilon^{-2}\mathop{\mathrm{var}}\nolimits[X]$ without requiring $X$ to admit a density.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 247-251; manuscript p. 983.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L215-L229)

---

### Result (Gaussian Tail Inequality (Chernoff Bound) B.39)

**Depends on:** Result (Markov's Inequality (standard form) B.36), hansen_2022_probabilitystatistics :: Theorem 5.3

**Regime.** standard normal scalar random variable X ~ N(0, 1); threshold t > 0

**Delivers.** Chernoff upper-tail bound P[X > t] <= exp(-t^2 / 2)

**Statement.**
**Gaussian Tail Inequality (Chernoff Bound)**. If $X \sim \mathrm{\nobreakspace N}(0,1)$, then for any $t\gt0$,

$$
    ℙ[X\gt t] \leq \exp \left(-\frac{t^{2}}{2}\right) . \qquad (\text{B.39})
$$

**Referenced equations:**

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

**Proof.**
**Proof of Gaussian Tail Inequality (B.39)**. Since $t\gt0$, using Markov's inequality (B.36), and the moment generating function of the standard normal (See *Probability and Statistics for Economists*, Theorem 5.3)

$$
    ℙ[X\gt t]=ℙ\left[\exp (t X)\gt\exp \left(t^{2}\right)\right] \leq \frac{𝔼[\exp (t X)]}{\exp \left(t^{2}\right)}=\frac{\exp \left(\frac{t^{2}}{2}\right)}{\exp \left(t^{2}\right)}
$$

which simplies to (B.39).

**Note (addendum).** Mathematical completion: Assume $X \sim \mathrm{N}(0, 1)$ and $t \gt 0$ (at $t = 0$, $ℙ[X \gt 0] = 1/2 \le 1 = \exp(0)$ also holds; Boucheron, Lugosi, and Massart (2013, Section 2.2)). In the printed proof, the set equality $\lbrace X \gt t\rbrace = \lbrace\exp(\lambda X) \gt \exp(\lambda t)\rbrace$ holds for every ${\lambda \gt 0}$ by strict monotonicity of $\exp$, and the Gaussian moment generating function identity $𝔼[\exp(\lambda X)] = \exp(\lambda^{2}/2)$ (`hansen_2022_probabilitystatistics :: Theorem 5.3`) follows directly by completing the square: $(2\pi)^{-1/2}\int _ {-\infty}^{\infty} e^{\lambda x - x^{2}/2}\thinspace dx = e^{\lambda^{2}/2}(2\pi)^{-1/2}\int _ {-\infty}^{\infty} e^{-(x - \lambda)^{2}/2}\thinspace dx = e^{\lambda^{2}/2}$. Minimizing the Chernoff bound $e^{-\lambda t}𝔼[e^{\lambda X}] = \exp(-\lambda t + \lambda^{2}/2)$ over ${\lambda \gt 0}$ attains its unique minimum at $\lambda = t \gt 0$, yielding (B.39), and symmetry $-X \sim \mathrm{N}(0, 1)$ together with `Result (Boole's Inequality (Union Bound) B.24)` gives the two-sided bound $ℙ[\vert X\vert \gt t] \le 2\exp(-t^{2}/2)$ for all $t \ge 0$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 253-257; proof lines 568-574; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L233-L260)

---

### Result (Bernstein's Inequality B.40)

**Depends on:** Result (Markov's Inequality (standard form) B.36)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; &#124;X_i&#124; <= M < infty; bar{sigma}^2 = sum\_{i=1}^n E[X_i^2]; threshold epsilon > 0

**Delivers.** exponential tail bound for sums of bounded independent mean-zero random variables

**Statement.**
**Bernstein's Inequality**. If $X _ {i} \in ℝ$ are independent, $𝔼\left[X _ {i}\right]=0, \bar{\sigma}^{2}=\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right]$, and $\left\vert X _ {i}\right\vert \leq M\lt\infty$, then for all ${\epsilon\gt0}$,

$$
    ℙ\left[\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert\gt\epsilon\right] \leq 2 \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \qquad (\text{B.40})
$$

**Referenced equations:**

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

**Proof.**
**Proof of Bernsteins's Inequality (B.40)**. We first show

$$
    ℙ\left[\sum _ {i=1}^{n} X _ {i}\gt\epsilon\right] \leq \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \qquad (\text{B.54})
$$

Set $\sigma _ {i}^{2}=𝔼\left[X _ {i}^{2}\right]$ and $t=\epsilon /\left(2 \bar{\sigma}^{2}+2 M \epsilon\right)\gt0$. Observe that

$$
    t^{k} \leq \frac{\epsilon}{2 \bar{\sigma}^{2}}\left(\frac{1}{2 M}\right)^{k-2} t \qquad (\text{B.55})
$$

and $\left\vert X _ {i}\right\vert \leq M$ implies

$$
    𝔼\left[X _ {i}^{k}\right] \leq \sigma _ {i}^{2}(2 M)^{k-2} . \qquad (\text{B.56})
$$

Using Markov's inequality (B.36) the left side of (B.54) equals

$$
    ℙ\left[\exp \left(t \sum _ {i=1}^{n} X _ {i}\right)\gt\exp (t \epsilon)\right] \leq e^{-t \epsilon} 𝔼\left[\exp \left(t \sum _ {i=1}^{n _ {i}} X _ {i}\right)\right]=e^{-t \epsilon} \prod _ {i=1}^{n} 𝔼\left[\exp \left(t X _ {i}\right)\right] . \qquad (\text{B.57})
$$

Expanding the exponential function, using the assumption $𝔼\left[X _ {i}\right]=0$, (B.55), and (B.56)

$$
    \begin{aligned}
    𝔼\left[\exp \left(t X _ {i}\right)\right] & =1+t 𝔼\left[x _ {i}\right]+\sum _ {k=2}^{\infty} \frac{t^{k} 𝔼\left[X _ {i}^{k}\right]}{k!} \cr
    & \leq 1+\frac{\sigma _ {i}^{2} \epsilon t}{2 \bar{\sigma}^{2}} \sum _ {k=2}^{\infty} \frac{1}{k!} \cr
    & \leq 1+\frac{\sigma _ {i}^{2} \epsilon t}{2 \bar{\sigma}^{2}} \cr
    & \leq \exp \left(\frac{\sigma _ {i}^{2} \epsilon t}{2 \bar{\sigma}^{2}}\right) .
    \end{aligned}
$$

This means that the right side of (B.57) is less than

$$
    \exp \left(-t \epsilon+\frac{\epsilon t}{2}\right)=\exp \left(-\frac{\epsilon t}{2}\right)=\exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon / 3}\right)
$$

the second equality using the defintion $t=\epsilon /\left(2 \bar{\sigma}^{2}+2 M \epsilon\right)$. This establishes (B.54).

Replacing $X _ {i}$ with $-X _ {i}$ in the above argument we obtain

$$
    ℙ\left[\sum _ {i=1}^{n} X _ {i}\lt-\epsilon\right] \leq \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \qquad (\text{B.58})
$$

Together, (B.54) and (B.58) establish (B.40).

**Note (printed slip).** In the proof, display (B.57) prints upper summation limit $n _ i$ for $n$ in the middle term, the next display prints lowercase $𝔼[x _ i]$ for $𝔼[X _ i]$, and the unnumbered display following it prints $4M\epsilon/3$ for $4M\epsilon$ in the denominator when substituting $t = \epsilon/(2\bar{\sigma}^2 + 2M\epsilon)$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $X _ {1}, \dots, X _ {n}$ are *mutually* independent (pairwise independence does not suffice for $𝔼[\prod _ {i=1}^{n} e^{tX _ {i}}] = \prod _ {i=1}^{n} 𝔼[e^{tX _ {i}}]$) Borel-measurable real random variables with $𝔼[X _ {i}] = 0$ and $\vert X _ {i}\vert \le M$ $ℙ$-a.s. for all $i = 1, \dots, n$, and assume $M \gt 0$ (if $M = 0$, then $X _ {i} = 0$ $ℙ$-a.s. and $\bar{\sigma}^{2} = 0$, so $ℙ[\vert\sum _ {i=1}^{n} X _ {i}\vert \gt \epsilon] = 0$ for ${\epsilon \gt 0}$ while the denominator $4\bar{\sigma}^{2} + 4M\epsilon = 0$ divides by zero; similarly, inside the proof, if $\bar{\sigma}^{2} = 0$ with $M \gt 0$ then $X _ {i} = 0$ $ℙ$-a.s. and $0 \le 2\exp(-\epsilon/(4M))$ holds directly without dividing by $\bar{\sigma}^{2}$ in (B.55)). When $\bar{\sigma}^{2} \gt 0$ and $M \gt 0$: in (B.55), $t = \frac{\epsilon}{2\bar{\sigma}^{2} + 2M\epsilon} \gt 0$ satisfies both $t \le \frac{\epsilon}{2\bar{\sigma}^{2}}$ and $t \le \frac{1}{2M}$, so for every $k \ge 2$, $t^{k} = t \cdot t \cdot t^{k-2} \le \frac{\epsilon}{2\bar{\sigma}^{2}}(2M)^{-(k-2)}t$; in (B.56), $\vert X _ {i}\vert \le M$ $ℙ$-a.s. implies $\vert 𝔼[X _ {i}^{k}]\vert \le 𝔼[X _ {i}^{2}\vert X _ {i}\vert^{k-2}] \le \sigma _ {i}^{2}M^{k-2} \le \sigma _ {i}^{2}(2M)^{k-2}$; and in the Taylor expansion of $𝔼[\exp(tX _ {i})]$, interchanging $𝔼$ and $\sum _ {k=0}^{\infty}$ is justified by dominated convergence since $\sum _ {k=0}^{N} \frac{t^{k}\vert X _ {i}\vert^{k}}{k!} \le e^{tM} \lt \infty$ $ℙ$-a.s., with $\sum _ {k=2}^{\infty} \frac{1}{k!} = e - 2 \lt 1$ and $1 + u \le e^{u}$. Note that retaining $M^{k-2}$ and $\sum _ {k=2}^{\infty} \frac{(tM)^{k-2}}{k!} \le \frac{1}{2(1 - tM/3)}$ yields the classical sharper Bernstein bound $ℙ[\vert\sum _ {i=1}^{n} X _ {i}\vert \gt \epsilon] \le 2\exp(-\frac{\epsilon^{2}}{2\bar{\sigma}^{2} + 2M\epsilon/3})$ (Boucheron, Lugosi, and Massart (2013, Corollary 2.11); van der Vaart and Wellner (1996, Lemma 2.2.10); Billingsley (1999, Theorem M20)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 259-263; proof lines 576-625; manuscript p. 983.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L479-L532)

---

### Result (Bernstein's Inequality for Vectors B.41)

**Depends on:** Result (Triangle Inequality B.9), Result (Boole's Inequality (Union Bound) B.24), Result (Bernstein's Inequality B.40)

**Regime.** independent random vectors X_i in R^m; E[X_i] = 0; &#124;X\_{ji}&#124; <= M < infty; bar{sigma}^2 = max_j sum\_{i=1}^n E[X\_{ji}^2]; threshold epsilon > 0

**Delivers.** exponential tail bound for the Euclidean norm of sums of bounded independent mean-zero random vectors

**Statement.**
**Bernstein's Inequality for Vectors**. If $X _ {i}=\left(X _ {1 i}, \ldots, X _ {m i}\right)^{\prime}$ are independent random vectors, $𝔼\left[X _ {i}\right]=0$, $\bar{\sigma}^{2}=\max _ {j} \sum _ {i=1}^{n} 𝔼\left[X _ {j i}^{2}\right]$, and $\left\vert X _ {j i}\right\vert \leq M\lt\infty$, then for all ${\epsilon\gt0}$,

$$
    ℙ\left[\left\Vert\sum _ {i=1}^{n} X _ {i}\right\Vert\gt\epsilon\right] \leq 2 m \exp \left(-\frac{\epsilon^{2}}{4 m^{2} \bar{\sigma}^{2}+4 m M \epsilon}\right) . \qquad (\text{B.41})
$$

**Referenced equations:**

$$
    \Vert 𝒂\Vert \leq \sum _ {j=1}^{m}\left\vert a _ {j}\right\vert . \qquad (\text{B.9})
$$

$$
    ℙ[A \cup B] \leq ℙ[A]+ℙ[B] . \qquad (\text{B.24})
$$

$$
    ℙ\left[\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert\gt\epsilon\right] \leq 2 \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \qquad (\text{B.40})
$$

**Proof.**
**Proof of Bernsteins's Inequality for Vectors (B.41)**. By the triangle inequality (B.9), Boole's inequality (B.24), and then Bernstein's inequality (B.40)

$$
    \begin{aligned}
    ℙ\left[\left\Vert\sum _ {i=1}^{n} X _ {i}\right\Vert\gt\epsilon\right] & \leq ℙ\left[\sum _ {j=1}^{m}\left\vert\sum _ {i=1}^{n} X _ {j i}\right\vert\gt\epsilon\right] \cr
    & \leq ℙ\left[\bigcup _ {j=1}^{m} \mathbb{1}\left\lbrace\left\vert\sum _ {i=1}^{n} X _ {j i}\right\vert\gt\epsilon / m\right\rbrace\right] \cr
    & \leq \sum _ {j=1}^{m} ℙ\left[\left\vert\sum _ {i=1}^{n} X _ {j i}\right\vert\gt\epsilon / m\right] \cr
    & \leq 2 m \exp \left(-\frac{(\epsilon / m)^{2}}{4 \bar{\sigma}^{2}+4 M(\epsilon / m)}\right)
    \end{aligned}
$$

which is (B.41).

**Note (printed slip).** The second line of the proof's display writes the union of indicator functions $\bigcup _ {j=1}^m \mathbb{1}\lbrace\vert\sum _ {i=1}^n X _ {ji}\vert \gt \epsilon/m\rbrace$ inside $ℙ[\cdot]$; read the union of events $\bigcup _ {j=1}^m \lbrace\vert\sum _ {i=1}^n X _ {ji}\vert \gt \epsilon/m\rbrace$.

**Note (addendum).** Mathematical completion: Assume $m, n \ge 1$, $M \gt 0$, ${\epsilon \gt 0}$, and $X _ {1}, \dots, X _ {n}$ are *mutually* independent $ℝ^{m}$-valued random vectors with $𝔼[X _ {i}] = 𝟎$ and $\vert X _ {ji}\vert \le M$ $ℙ$-a.s. for all $j, i$ (coordinates $(X _ {1i}, \dots, X _ {mi})$ within the same vector $X _ {i}$ may be arbitrarily dependent; only independence across $i = 1, \dots, n$ is used). In the printed proof: $\vert X _ {ji}\vert \le M$ $ℙ$-a.s. gives bounded scalar summands for each coordinate $j$; `Result (Triangle Inequality B.9)` gives $\Vert\sum _ {i=1}^{n} X _ {i}\Vert \le \sum _ {j=1}^{m} \vert\sum _ {i=1}^{n} X _ {ji}\vert$; the inclusion $\lbrace\sum _ {j=1}^{m} \vert\sum _ {i=1}^{n} X _ {ji}\vert \gt \epsilon\rbrace \subseteq \bigcup _ {j=1}^{m} \lbrace\vert\sum _ {i=1}^{n} X _ {ji}\vert \gt \epsilon/m\rbrace$ holds by contraposition (if $\vert\sum _ {i=1}^{n} X _ {ji}\vert \le \epsilon/m$ for all $1 \le j \le m$, summing yields $\sum _ {j=1}^{m} \vert\sum _ {i=1}^{n} X _ {ji}\vert \le \epsilon$); applying the $m$-event union bound (`Result (Boole's Inequality (Union Bound) B.24)`), `Result (Bernstein's Inequality B.40)` at threshold $\epsilon/m$ to each coordinate variance $\sigma _ {(j)}^{2} := \sum _ {i=1}^{n} 𝔼[X _ {ji}^{2}] \le \bar{\sigma}^{2}$, and monotonicity of $v \mapsto 2\exp(-\frac{\epsilon^{2}}{4m^{2}v + 4mM\epsilon})$ on $[0, \infty)$ yields (B.41) (using $\epsilon/\sqrt{m}$ rather than $\epsilon/m$ could tighten $4m^{2}\bar{\sigma}^{2}$ to $4m\bar{\sigma}^{2}$ since $\lbrace\Vert S\Vert \gt \epsilon\rbrace = \lbrace\sum _ {j=1}^{m} S _ {j}^{2} \gt \epsilon^{2}\rbrace \subseteq \bigcup _ {j=1}^{m} \lbrace\vert S _ {j}\vert \gt \epsilon/\sqrt{m}\rbrace$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 265-269; proof lines 627-638; manuscript p. 983.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L546-L706)

---

### Result (Bahr-Esseen Inequality B.42)

**Depends on:** Result (Loève's cr Inequality B.5), Result (Jensen's Inequality B.27)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; exponent 0 < r <= 2

**Delivers.** moment bound E&#124;sum\_{i=1}^n X_i&#124;^r <= 2 sum\_{i=1}^n E&#124;X_i&#124;^r

**Statement.**
**Bahr-Esseen Inequality**. If $X _ {i} \in ℝ$ are independent and $𝔼\left[X _ {i}\right]=0$, then for any $0\lt r \leq 2$,

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq 2 \sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r} . \qquad (\text{B.42})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (\text{B.5})
$$

$$
    g(𝔼[X]) \leq 𝔼[g(X)] . \qquad (\text{B.27})
$$

**Proof.**
**Proof of Bahr-Esseen Inequality (B.42)**. Our proof is taken from von Bahr and Esseen (1965). For $0\lt r \leq 1$ (B.42) holds by the $c _ {r}$ inequality (B.5). For $r=2$, (B.42) holds by independence and direct calculation. We thus focus on the case $1\lt r\lt2$.

We start with a characterization of an absolute moment. Define the generalized cosine integral

$$
    K(r)=\int _ {0}^{\infty} t^{-(r+1)}(1-\cos (t)) d t \qquad (\text{B.59})
$$

which is finite for $0\lt r\lt2$. Making the change of variable $t=s x$ and rearranging we obtain

$$
    \vert x\vert^{r}=K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}(1-\cos (t x)) d t .
$$

Let $C _ {i}(t)$ denote the characteristic function of $X _ {i}$ and let $R _ {i}(t)=𝔼\left[\cos \left(t X _ {i}\right)\right]$ denote its real part. Thus for any $0\lt r\lt2$

$$
    𝔼\left\vert X _ {i}\right\vert^{r}=K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-R _ {i}(t)\right) d t . \qquad (\text{B.60})
$$

Let $Y _ {i}$ be an independent copy of $X _ {i}$. The characteristic function of $X _ {i}-Y _ {i}$ is $C _ {i}(t) C _ {i}(-t)=\left\vert C _ {i}(t)\right\vert^{2}$. The facts $\left\vert C _ {i}(t)\right\vert^{2} \geq\left\vert R _ {i}(t)\right\vert^{2}$ and $\left\vert R _ {i}(t)\right\vert \leq 1$ imply

$$
    1-\left\vert C _ {i}(t)\right\vert^{2} \leq 1-R _ {i}(t)^{2}=\left(1-R _ {i}(t)\right)\left(1+R _ {i}(t)\right) \leq 2\left(1-R _ {i}(t)\right) . \qquad (\text{B.61})
$$

Using the characterization (B.60), (B.61), and (B.60) again we find that for $0\lt r\lt2$

$$
    \begin{aligned}
    𝔼\left\vert X _ {i}-Y _ {i}\right\vert^{r} & =K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-\left\vert C _ {i}(t)\right\vert^{2}\right) d t \cr
    & \leq 2 \sum _ {i=1}^{n} K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-R _ {i}(t)\right) d t \cr
    & =2 𝔼\left\vert X _ {i}\right\vert^{r} . \qquad (\text{B.62})
    \end{aligned}
$$

Let $𝔼 _ {Y}$ denote expectation over $Y _ {i}$. Since $X _ {i}$ and $Y _ {i}$ have the same distribution, $𝔼 _ {Y}\left[Y _ {i}\right]=0$. Using Jensen's inequality (B.27) because $\vert u\vert^{r}$ is convex for $r \geq 1$,

$$
    \begin{aligned}
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} & =𝔼\left\vert 𝔼 _ {Y} \sum _ {i=1}^{n}\left(X _ {i}-Y _ {i}\right)\right\vert^{r} \cr
    & \leq 𝔼\left[𝔼 _ {Y}\left\vert\sum _ {i=1}^{n}\left(X _ {i}-Y _ {i}\right)\right\vert^{r}\right] \cr
    & =𝔼\left\vert\sum _ {i=1}^{n} Z _ {i}\right\vert^{r} \qquad (\text{B.63})
    \end{aligned}
$$

where the final equality sets $Z _ {i}=X _ {i}-Y _ {i}$.

Since the $Z _ {i}$ are mutually independent, the characteristic function of $\sum _ {i=1}^{n} Z _ {i}$ is $\prod _ {i=1}^{n}\left\vert C _ {i}(t)\right\vert^{2}$, which is real. We next employ the following inequality. If $\left\vert a _ {i}\right\vert \leq 1$ then

$$
    1-\prod _ {i=1}^{n} a _ {i} \leq \sum _ {i=1}^{n}\left(1-a _ {i}\right) . \qquad (\text{B.64})
$$

To establish (B.64) first do so for $n=2$ and then apply induction. The inequality follows from $0 \leq \left(1-a _ {1}\right)\left(1-a _ {2}\right)=1-a _ {1}-a _ {2}+a _ {1} a _ {2}$ and rearranging. Since $\left\vert C _ {i}(t)\right\vert \leq 1$ (B.64) implies

$$
    1-\prod _ {i=1}^{n}\left\vert C _ {i}(t)\right\vert^{2} \leq \sum _ {i=1}^{n}\left(1-\left\vert C _ {i}(t)\right\vert^{2}\right) . \qquad (\text{B.65})
$$

Recalling the characterization (B.60) and the fact that the the characteristic function of $\sum _ {i=1}^{n} Z _ {i}$ is $\prod _ {i=1}^{n}\left\vert C _ {i}(t)\right\vert^{2}$, applying (B.65), and then using (B.60) again

$$
    \begin{aligned}
    𝔼\left\vert\sum _ {i=1}^{n} Z _ {i}\right\vert^{r} & =K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-\prod _ {i=1}^{n}\left\vert C _ {i}(t)\right\vert^{2}\right) d t \cr
    & \leq \sum _ {i=1}^{n} K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-\left\vert C _ {i}(t)\right\vert^{2}\right) d t \cr
    & =\sum _ {i=1}^{n} 𝔼\left\vert Z _ {i}\right\vert^{r} \cr
    & =\sum _ {i=1}^{n} 𝔼\left\vert X _ {i}-Y _ {i}\right\vert^{r} \cr
    & \leq 2 \sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r} .
    \end{aligned}
$$

The final inequality is (B.62). Combined with (B.63) this is (B.42).

**Note (printed slip).** The middle line of display (B.62) includes an extraneous $\sum _ {i=1}^n$ in a bound for a single index $i$; read $2 K(r)^{-1} \int _ 0^\infty t^{-(r+1)}(1 - R _ i(t))\thinspace dt$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and Borel-measurable real random variables $X _ {1}, \dots, X _ {n}$ with $𝔼\vert X _ {i}\vert^{r} \lt \infty$ ($1 \le i \le n$; if $\sum _ {i=1}^{n} 𝔼\vert X _ {i}\vert^{r} = \infty$, (B.42) holds trivially). Notice two distinct regimes in $0 \lt r \le 2$: for $0 \lt r \le 1$, `Result (Loève's cr Inequality B.5)` gives $\vert\sum _ {i=1}^{n} X _ {i}\vert^{r} \le \sum _ {i=1}^{n} \vert X _ {i}\vert^{r}$ pointwise and hence $𝔼\vert\sum _ {i=1}^{n} X _ {i}\vert^{r} \le \sum _ {i=1}^{n} 𝔼\vert X _ {i}\vert^{r} \le 2\sum _ {i=1}^{n} 𝔼\vert X _ {i}\vert^{r}$ *without* needing independence or $𝔼[X _ {i}] = 0$ (which need not even exist when $0 \lt r \lt 1$ and $𝔼\vert X _ {i}\vert = \infty$); for $1 \lt r \le 2$, `Result (Lyapunov's Inequality B.35)` ensures $𝔼\vert X _ {i}\vert \le (𝔼\vert X _ {i}\vert^{r})^{1/r} \lt \infty$ so $𝔼[X _ {i}] = 0$ is well-defined, and both mutual independence and $𝔼[X _ {i}] = 0$ are essential (for the independent but uncentred $X _ {i} \equiv 1$ and $r = 3/2$, $n^{3/2} \gt 2n$ for $n \ge 5$; the centred but dependent choice $X _ {i} := \eta$ for a single Rademacher variable $\eta$ gives the same numbers, since $𝔼\vert n\eta\vert^{3/2} = n^{3/2}$). In the $1 \lt r \lt 2$ proof: $K(r) = \int _ {0}^{\infty} u^{-(r+1)}(1 - \cos u)\thinspace du \in (0, \infty)$ converges because $0 \le 1 - \cos u \le u^{2}/2$ on $(0, 1]$ gives $\int _ {0}^{1} \frac{1}{2}u^{1-r}\thinspace du = \frac{1}{2(2-r)} \lt \infty$ ($r \lt 2$) and $0 \le 1 - \cos u \le 2$ on $[1, \infty)$ gives $\int _ {1}^{\infty} 2u^{-(r+1)}\thinspace du = \frac{2}{r} \lt \infty$ ($r \gt 0$); the change of variable in $\vert x\vert^{r} = K(r)^{-1}\int _ {0}^{\infty} t^{-(r+1)}(1 - \cos(tx))\thinspace dt$ holds trivially at $x = 0$ and uses $u = t\vert x\vert$ ($t = u/\vert x\vert$, $dt = \vert x\vert^{-1}\thinspace du$, and $\cos(-u) = \cos u$, rather than the printed $t = s x$) for $x \ne 0$; and Tonelli's theorem justifies interchanging $𝔼$ and $\int _ {0}^{\infty}$ in (B.59)–(B.62) because $t^{-(r+1)}(1 - \cos(tS _ {n})) \ge 0$. By von Bahr and Esseen (1965, Theorem 2) (see also Hall and Heyde (1980, Section 2.6)), (B.42) with the same constant ${2}$ extends from independent summands to any martingale difference sequence $(X _ {i}, ℱ _ {i}) _ {i=1}^{n}$ ($𝔼[X _ {i} \mid ℱ _ {i-1}] = 0$) with $1 \le r \le 2$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 271-275; proof lines 640-712; manuscript p. 983.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) von Bahr, Bengt and Carl-Gustav Esseen (1965): “Inequalities for the $r^{t h}$ absolute moment of a sum of random variables, $1 \le r \le 2$,” *The Annals of Mathematical Statistics*, 36, 299-303. · [DOI 10.1214/aoms/1177700291](https://doi.org/10.1214/aoms/1177700291)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L897-L1049). Also: [`result_bahr_esseen_inequality_b_le_one`](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L1051-L1099)

---

[Previous part](part_02.md) · [Next part](part_04.md)
