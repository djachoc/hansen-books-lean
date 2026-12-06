[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.21 means of truncated distributions)

**Depends on:** Definition (2.21 truncated distribution), Definition 2.11

**Regime.** Continuous distribution with density f truncated above or below at c, no moment condition stated.

**Delivers.** Conditional means for upper and lower truncation.

**Statement.**
The mean of the truncated distribution is

$$
    𝔼[X \mid X \leq c]=\frac{\int _ {-\infty}^{c} x f(x) d x}{F(c)} .
$$

The mean of the truncated distribution is

$$
    𝔼[X \mid X \geq c]=\frac{\int _ {c}^{\infty} x f(x) d x}{1-F(c)} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of truncated mean formulas and one-sided integrability hypotheses): Assume $X$ is absolutely continuous with density $f$ (Definition 2.9). For upper truncation ($X \le c$), assume $F(c) = \int _ {-\infty}^{c}f(x)\thinspace dx \gt 0$ and one-sided integrability $\int _ {-\infty}^{c}\vert x\vert f(x)\thinspace dx \lt \infty$; for lower truncation ($X \ge c$), assume $1 - F(c) = \int _ {c}^{\infty}f(x)\thinspace dx \gt 0$ and $\int _ {c}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$ (full two-sided integrability $𝔼\vert X\vert \lt \infty$ is *not* required: e.g., $f(x) = x^{-2}\mathbb{1} _ {(1, \infty)}(x)$ has $𝔼[X] = \infty$, yet $\int _ {1}^{c}x\cdot x^{-2}\thinspace dx = \log c \lt \infty$ for every $c \gt 1$). Proof: Under upper truncation with $F(c) \gt 0$, for every $x \in ℝ$, $F^{\ast}(x) = ℙ[X \le x \mid X \le c] = \frac{F(\min(x, c))}{F(c)} = \int _ {-\infty}^{x}\frac{f(u)}{F(c)}\mathbb{1} _ {(-\infty, c]}(u)\thinspace du$, so the conditional distribution has PDF $f^{\ast}(u) = \frac{f(u)}{F(c)}\mathbb{1} _ {(-\infty, c]}(u)$ (`MeasureTheory.Measure.restrict` rescaled by $F(c)^{-1}$ in Mathlib). Since $\int _ {-\infty}^{\infty}\vert x\vert f^{\ast}(x)\thinspace dx = \frac{1}{F(c)}\int _ {-\infty}^{c}\vert x\vert f(x)\thinspace dx \lt \infty$, Definition 2.11 gives $𝔼[X \mid X \le c] = \int _ {-\infty}^{\infty}xf^{\ast}(x)\thinspace dx = \frac{\int _ {-\infty}^{c}xf(x)\thinspace dx}{F(c)}$. Under lower truncation with $1 - F(c) \gt 0$, continuity of $F$ gives $ℙ[X \ge c] = 1 - F(c)$ and $F^{\ast}(x) = \frac{\max(F(x) - F(c), 0)}{1 - F(c)} = \int _ {-\infty}^{x}\frac{f(u)}{1 - F(c)}\mathbb{1} _ {[c, \infty)}(u)\thinspace du$, so $f^{\ast}(u) = \frac{f(u)}{1 - F(c)}\mathbb{1} _ {[c, \infty)}(u)$ is the conditional PDF; under $\int _ {c}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$, Definition 2.11 gives $𝔼[X \mid X \ge c] = \int _ {-\infty}^{\infty}xf^{\ast}(x)\thinspace dx = \frac{\int _ {c}^{\infty}xf(x)\thinspace dx}{1 - F(c)}$ (which in the Gaussian case yields the inverse Mills ratio formula in companion `hansen_2022_econometrics :: Definition (27.3 inverse Mills ratio)` and `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)`).

**Note.** Section 2.21 Truncated Distributions. Source passage: Ch_02/Ch_02.md, lines 1059-1063, 1081-1085; manuscript p. 46.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L294-L306). Also: [`result_2_21_means_truncated_distributions_lower`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L308-L320), [`result_2_21_means_truncated_distributions`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L322-L333)
