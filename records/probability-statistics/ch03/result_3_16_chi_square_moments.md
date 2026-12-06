[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.16 chi-square moments)

**Depends on:** Definition (3.16 chi-square distribution)

**Regime.** One chi-square variable with $r\gt0$ degrees of freedom.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =r \cr
    \mathop{\mathrm{var}}\nolimits[X] & =2 r .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of chi-square moments): For $X \sim \chi _ {r}^{2}$ ($r \gt 0$) and real $p \in ℝ$, substituting $t = x/2$ ($dx = 2\thinspace dt$) in (3.2) and applying Definition A.20 shows that $𝔼[X^{p}] = \frac{2^{p}}{\Gamma(r/2)}\int _ {0}^{\infty} t^{(r/2 + p) - 1}e^{-t}\thinspace dt$ is finite if and only if $p \gt -r/2$, where $𝔼[X^{p}] = \frac{2^{p}\Gamma(r/2 + p)}{\Gamma(r/2)}$ (part (ii) of Gupta and Nagar (1999, Theorem 3.3.22) at dimension ${1}$ for integer $r$; $𝔼[X^{p}] = +\infty$ for $p \le -r/2$). Applying $\Gamma(y+1) = y\Gamma(y)$ (part 2 of Theorem A.28) at $p = 1$ gives $𝔼[X] = \frac{2\Gamma(r/2 + 1)}{\Gamma(r/2)} = r$, and at $p = 2$ gives $𝔼[X^{2}] = \frac{4\Gamma(r/2 + 2)}{\Gamma(r/2)} = 4(\frac{r}{2} + 1)\frac{r}{2} = r(r+2)$, so $\mathop{\mathrm{var}}\nolimits[X] = r(r+2) - r^{2} = 2r$ (with skewness $\sqrt{8/r}$ and excess kurtosis ${12}/r$).

**Note.** Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 382-387; manuscript p. 63.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L30-L50). Also: [`result_3_16_chi_square_moments_hasLaw`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L52-L59)
