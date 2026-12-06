[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.6 normal-gamma means)

**Depends on:** Definition (16.6 normal-gamma distribution)

**Regime.** Normal-gamma hierarchy for the observation and precision as specified in Section 16.6.

**Delivers.** First moments of both coordinates.

**Statement.**
The distribution has the following moments

$$
    \begin{aligned}
    𝔼[X] & =\mu \cr
    𝔼[\nu] & =\frac{\alpha}{\beta} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of normal-gamma first moments): Assume $\mu \in ℝ$ and ${\lambda, \alpha, \beta \gt 0}$. For $\nu \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta)$, substituting $u = \beta\nu$ and using $\Gamma(\alpha + 1) = \alpha\Gamma(\alpha)$ (`Theorem A.28`) gives $𝔼[\nu] = \int _ {0}^{\infty} \nu \frac{\beta^{\alpha}}{\Gamma(\alpha)}\nu^{\alpha - 1}e^{-\beta\nu}\thinspace d\nu = \frac{1}{\beta\Gamma(\alpha)}\int _ {0}^{\infty} u^{\alpha}e^{-u}\thinspace du = \frac{\Gamma(\alpha + 1)}{\beta\Gamma(\alpha)} = \frac{\alpha}{\beta} \lt \infty$ for all ${\alpha, \beta \gt 0}$ (`Result (3.17 gamma moments)`). By contrast, $𝔼[X] = \mu$ requires the omitted integrability hypothesis $\alpha \gt 1/2$: when $0 \lt \alpha \le 1/2$ (such as $\alpha = 1/2$, where $X - \mu$ has a scaled Cauchy $t _ {1}$ marginal by `Result (16.6 scaled t marginal)`), $𝔼\vert X\vert = +\infty$ (`Result (3.14 Student t moments)`) so $𝔼[X]$ does not exist in $L^{1}$ even though $𝔼[X \mid \nu] = \mu$ for every ${\nu \gt 0}$ (illustrating why Fubini's theorem requires joint integrability; cf. Bass (2024, Example 11.4)). When $\alpha \gt 1/2$, $X - \mu \mid \nu \sim \mathrm{N}(0, (\lambda\nu)^{-1})$ has $𝔼[\vert X - \mu\vert \mid \nu] = \sqrt{2/(\pi\lambda)}\thinspace\nu^{-1/2}$, so Tonelli's theorem (Bass (2024, Theorem 11.3)) gives $𝔼\vert X - \mu\vert = \sqrt{\frac{2}{\pi\lambda}}\frac{\beta^{\alpha}}{\Gamma(\alpha)}\int _ {0}^{\infty} \nu^{\alpha - 3/2}e^{-\beta\nu}\thinspace d\nu = \sqrt{\frac{2\beta}{\pi\lambda}}\frac{\Gamma(\alpha - 1/2)}{\Gamma(\alpha)} \lt \infty$, whence $𝔼\vert X\vert \le \vert\mu\vert + 𝔼\vert X - \mu\vert \lt \infty$; the law of iterated expectations (`Theorem 4.13`; Fubini's part of Bass (2024, Theorem 11.3)) then applies legitimately and yields $𝔼[X] = 𝔼[𝔼[X \mid \nu]] = 𝔼[\mu] = \mu$.

**Note.** Section 16.6 Normal-Gamma Distribution. Source passage: Ch_16/Ch_16.md, lines 174-181; manuscript p. 320.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L532-L577). Also: [`result_16_6_normal_gamma_means_not_integrable`](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L603-L634), [`result_16_6_normal_gamma_means_compProd`](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L579-L601)
