[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.9 marginal posteriors under normal sampling)

**Depends on:** Result (16.9 joint posterior of mean and precision), Result (16.6 scaled t marginal), Definition (16.6 normal-gamma distribution)

**Regime.** Normal sampling with unknown mean and precision and the normal-gamma prior of Section 16.9.

**Delivers.** Scaled t marginal for the mean and scaled chi-square marginal for the precision.

**Statement.**
It is useful to know the marginal posterior densities. By the properties of the NormalGamma distribution, the marginal posterior density for $\mu$ is scaled student t with mean $\widehat{\mu} _ {\text {Bayes }}$, degrees of freedom $n-1+2 \alpha$, and scale parameter $1 /\left((n+\lambda) \widehat{\nu} _ {\text {Bayes }}\right)$.
The marginal posterior for $\nu$ is

$$
    \mathop{\mathrm{gamma}}\nolimits\left((n-1) / 2+\alpha, \frac{1}{2} n \widehat{\sigma} _ {\mathrm{mle}}^{2}+\beta\right)=\chi _ {n-1+2 \alpha}^{2} /\left(n \widehat{\sigma} _ {\mathrm{mle}}^{2}+2 \beta\right) .
$$

**Proof.**
The product of the likelihood and prior is

$$
    \begin{aligned}
    L _ {n}(X \mid \mu, \nu) \pi(\mu, \nu \mid \bar{\mu}, \lambda, \alpha, \beta) & =\mathop{\mathrm{NormalGamma}}\nolimits\left(\bar{X} _ {n}, n, \frac{n+1}{2}, \frac{n \widehat{\sigma} _ {\mathrm{mle}}^{2}}{2}\right) \times \mathop{\mathrm{NormalGamma}}\nolimits(\bar{\mu}, \lambda, \alpha, \beta) \cr
    & \propto \mathop{\mathrm{NormalGamma}}\nolimits\left(\frac{n \bar{X} _ {n}+\lambda \bar{\mu}}{n+\lambda}, n+\lambda, \frac{n-1}{2}+\alpha, \frac{n \widehat{\sigma} _ {\mathrm{mle}}^{2}}{2}+\beta\right) \cr
    & =\pi(\mu, \nu \mid X) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Applying `Definition (16.6 normal-gamma distribution)` and `Result (16.6 scaled t marginal)` to the exact joint posterior $(\mu, \nu) \mid X \sim \mathop{\mathrm{NormalGamma}}\nolimits(\widehat{\mu} _ {\mathrm{Bayes}}, n + \lambda, \alpha _ {n}, \beta _ {n})$ ($n \ge 1$, ${\lambda, \alpha, \beta \gt 0}$, $\alpha _ {n} = n/2 + \alpha$, $\beta _ {n} = \beta + \frac{1}{2}n\widehat{\sigma} _ {\mathrm{mle}}^{2} + \frac{n\lambda}{2(n + \lambda)}(\bar{X} _ {n} - \bar{\mu})^{2}$) via Fubini-Tonelli (Bass (2024, Theorem 11.3)) shows that: (1) integrating out $\mu \in ℝ$ yields $\nu \mid X \sim \mathop{\mathrm{gamma}}\nolimits(\alpha _ {n}, \beta _ {n})$, equivalently $2\beta _ {n}\nu \mid X \sim \chi^{2} _ {n + 2\alpha}$ (`Result (3.17 gamma special cases and rescaling)`), so $\nu \mid X \sim \chi^{2} _ {n + 2\alpha}/(2\beta _ {n})$; and (2) integrating out $\nu \in (0, \infty)$ yields the scaled Student $t$ posterior $\mu \mid X \sim \widehat{\mu} _ {\mathrm{Bayes}} + \sqrt{s _ {n}}\thinspace T _ {n + 2\alpha}$ ($T _ {n + 2\alpha} \sim t _ {n + 2\alpha}$) with $2\alpha _ {n} = n + 2\alpha$ degrees of freedom and squared scale $s _ {n} = \frac{\beta _ {n}}{(n + \lambda)\alpha _ {n}} = \frac{1}{(n + \lambda)𝔼[\nu \mid X]}$ (matching the structural formula $1/((n + \lambda)\widehat{\nu} _ {\mathrm{Bayes}})$ once $\widehat{\nu} _ {\mathrm{Bayes}} = \alpha _ {n}/\beta _ {n}$ uses the exact posterior parameters; in the improper Jeffreys limit $\lambda = \beta = 0$, $\alpha = -1/2$ for $n \ge 2$ with $s^{2} \gt 0$, this reduces to $\mu \mid X \sim \bar{X} _ {n} + (s/\sqrt{n})T _ {n - 1}$, numerically matching the classical Student $t _ {n - 1}$ pivot of `Result (14.4 exact interval for a normal mean)`).

**Note.** The preceding joint update identifies the normal-gamma parameters. The marginal passage applies the family properties from Section 16.6 to those parameters in one sentence. The printed degrees of freedom $n-1+2\alpha$ and gamma parameters $(n-1)/2+\alpha$ and $\frac{1}{2}n\widehat{\sigma} _ {\mathrm{mle}}^2+\beta$ inherit the joint update of Section 16.9; multiplying the likelihood by the $\mathop{\mathrm{NormalGamma}}\nolimits(\bar{\mu},\lambda,\alpha,\beta)$ prior instead gives degrees of freedom $n+2\alpha$, shape $n/2+\alpha$, and rate $\frac{1}{2}n\widehat{\sigma} _ {\mathrm{mle}}^2+\beta+n\lambda(\bar{X} _ n-\bar{\mu})^2/[2(n+\lambda)]$. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 452-457; proof lines 414-422; manuscript p. 326.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L696-L719). Also: [`result_16_9_marginal_posteriors_normal`](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L654-L694)
