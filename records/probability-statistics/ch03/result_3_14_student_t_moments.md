[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.14 Student t moments)

**Depends on:** Definition (3.14 Student t distribution)

**Regime.** One Student $t _ r$ variable. The stated mean requires $r\gt1$ and the variance requires $r\gt2$.

**Delivers.** Mean, variance and threshold for finite moments.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =0 \quad \text { if } r\gt1 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{r}{r-2} \quad \text { if } r\gt2 .
    \end{aligned}
$$

The $t$ distribution has the property that moments below $r$ are finite. Moments greater than or equal to $r$ are undefined.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Student $t$ moments and moment threshold): Fix $r \gt 0$ and real $p \in ℝ$. Since $\vert x\vert^{p}f(x \mid r) \sim f(0 \mid r)\vert x\vert^{p}$ as $x \to 0$ and $\vert x\vert^{p}f(x \mid r) \sim c _ {r}\vert x\vert^{p-r-1}$ as $\vert x\vert \to \infty$, $𝔼[\vert X\vert^{p}] \lt \infty$ if and only if $p \gt -1$ and $p - r - 1 \lt -1$, i.e., $-1 \lt p \lt r$. For $-1 \lt p \lt r$, substituting $u = (1 + x^{2}/r)^{-1}$ on $(0, \infty)$ yields $𝔼[\vert X\vert^{p}] = \frac{r^{p/2}\Gamma((r+1)/2)}{\sqrt{\pi}\Gamma(r/2)}\int _ {0}^{1} u^{(r-p)/2-1}(1-u)^{(p+1)/2-1}\thinspace du = \frac{r^{p/2}\Gamma((p+1)/2)\Gamma((r-p)/2)}{\sqrt{\pi}\Gamma(r/2)} \lt \infty$ via `Definition (3.20 beta distribution and beta function)`. When $r \gt 1$, $p = 1 \lt r$ gives $𝔼\vert X\vert = \frac{\sqrt{r}\thinspace\Gamma((r-1)/2)}{\sqrt{\pi}\thinspace\Gamma(r/2)} \lt \infty$, so Theorem 2.16 yields $𝔼[X] = 0$ (whereas for $0 \lt r \le 1$, both half-line integrals in Definition 2.23 equal $+\infty$ and $𝔼[X]$ is undefined). When $r \gt 2$, $p = 2 \lt r$ together with $\Gamma(3/2) = \frac{\sqrt{\pi}}{2}$ and $\Gamma(r/2) = \frac{r-2}{2}\Gamma((r-2)/2)$ (parts 2 and 5 of Theorem A.28) yields $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] = \frac{r(\sqrt{\pi}/2)\Gamma((r-2)/2)}{\sqrt{\pi}((r-2)/2)\Gamma((r-2)/2)} = \frac{r}{r-2}$ (Gupta and Nagar (1999, Theorem 4.3.1); similarly, for $r \gt 4$, $𝔼[X^{4}] = \frac{3r^{2}}{(r-2)(r-4)}$ gives kurtosis $3 + \frac{6}{r-4}$ and excess kurtosis $\frac{6}{r-4}$). For integers $k \ge r$, odd moments $𝔼[X^{k}]$ are undefined ($\infty - \infty$) while even moments $𝔼[X^{k}]$ (including $\mathop{\mathrm{var}}\nolimits[X]$ for $1 \lt r \le 2$) equal $+\infty$; consequently, $M _ {X}(t) = +\infty$ for all $t \ne 0$.

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 319-326; manuscript p. 62.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L489-L500). Also: [`result_3_14_student_t_moments_part1`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L411-L429), [`result_3_14_student_t_moments_part2`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L431-L487), [`result_3_14_student_t_moments_part3`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L279-L409), [`result_3_14_student_t_moments_part3_neg`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L1478-L1487), [`result_3_14_student_t_moments_part3_iff`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L1489-L1499)
