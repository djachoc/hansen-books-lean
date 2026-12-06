[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.9 joint posterior of mean and precision)

**Depends on:** Result (16.9 normal likelihood in mean and precision), Example (16.7 Normal-Gamma), Definition (16.4 Bayes estimator and posterior mean), Result (16.6 normal-gamma means)

**Regime.** Normal sampling with both parameters unknown and a normal-gamma prior.

**Delivers.** Joint posterior family and the reported estimators of the mean, precision and variance.

**Statement.**
**Estimation of** $\mu$ **and** $\nu$.
The likelihood (16.2) as a function of $(\mu, \nu)$ is proportional to

$$
    (\mu, \nu) \sim \mathop{\mathrm{NormalGamma}}\nolimits\left(\bar{X} _ {n}, n,(n+1) / 2, n \widehat{\sigma} _ {\mathrm{mle}}^{2} / 2\right) .
$$

It follows that the natural conjugate prior is the NormalGamma distribution.

Let the prior be NormalGamma $(\bar{\mu}, \lambda, \alpha, \beta)$. The parameters $\bar{\mu}$ and $\lambda$ control the location and spread of the prior for the mean $\mu$. The parameters $\alpha$ and $\beta$ control the location and spread of the prior for $\nu$. As discussed in the previous section it is useful to define $\bar{\sigma}^{2}=\beta / \alpha$ as the location of the prior variance. We can interpret $\lambda$ in terms of the number of observations controlled by the prior for estimation of $\mu$, and ${2 \alpha}$ as the number of observations controlled by the prior for estimation of $\nu$.

Thus the posterior density is NormalGamma.

The posterior mean for $\mu$ is

$$
    \widehat{\mu} _ {\mathrm{Bayes}}=\frac{n \bar{X} _ {n}+\lambda \bar{\mu}}{n+\lambda} .
$$

This is a simple weighted average of the sample mean and the prior mean with weights $n$ and $\lambda$, respectively. Thus the prior parameter $\lambda$ can be interpreted in terms of the number of observations controlled by the prior.

The posterior mean for $\nu$ is

$$
    \widehat{\nu} _ {\mathrm{Bayes}}=\frac{n-1+2 \alpha}{n \widehat{\sigma} _ {\mathrm{mle}}^{2}+2 \beta} .
$$

An estimator for the variance $\sigma^{2}$ is

$$
    \widehat{\sigma} _ {\text {Bayes }}^{2}=\frac{(n-1) s^{2}+2 \alpha \bar{\sigma}^{2}}{n-1+2 \alpha} .
$$

where we have used the relationship $\beta=\alpha \bar{\sigma}^{2}$ and set $s^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$. We see that the Bayes estimator is a weighted average of the bias-corrected variance estimator $s^{2}$ and the prior value $\bar{\sigma}^{2}$, with greater weight on $s^{2}$ when $n$ is large and/or $\alpha$ is small.

**Referenced equations:**

$$
    \begin{aligned}
    L(X \mid \mu, \nu) & =\frac{\nu^{n / 2}}{(2 \pi)^{n / 2}} \exp \left(-\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}}{2 / \nu}\right) \cr
    & =\frac{\nu^{n / 2}}{(2 \pi)^{n / 2}} \exp \left(-\nu \frac{n \widehat{\sigma} _ {\mathrm{mle}}^{2}}{2}\right) \exp \left(-n \nu \frac{\left(\bar{X} _ {n}-\mu\right)^{2}}{2}\right) .
    \end{aligned} \qquad (16.2)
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

**Note (addendum).** In the product display for $L _ n(X\mid\mu,\nu)\pi(\mu,\nu\mid\bar{\mu},\lambda,\alpha,\beta)$, the first line prints $=$ where $\propto$ holds in $(\mu,\nu)$: the likelihood $L _ n(X\mid\mu,\nu)$ matches the $\mathop{\mathrm{NormalGamma}}\nolimits(\bar{X} _ n,n,(n+1)/2,n\widehat{\sigma} _ {\mathrm{mle}}^2/2)$ kernel only up to a factor independent of $(\mu,\nu)$.

**Note (addendum).** The printed joint posterior uses gamma shape $(n-1)/2+\alpha$ and rate $n\widehat\sigma^2 _ {\mathrm{mle}}/2+\beta$. Multiplication by the stated prior gives shape $n/2+\alpha$ and adds $n\lambda(\bar X _ n-\bar\mu)^2/[2(n+\lambda)]$ to the printed rate, affecting the subsequent precision, variance and marginal formulas.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $\bar{\mu} \in ℝ$, and ${\lambda, \alpha, \beta \gt 0}$ (with $s^{2} = (n-1)^{-1}n\widehat{\sigma} _ {\mathrm{mle}}^{2}$ additionally requiring $n \ge 2$). Note two subtleties in the printed proof (`Note (addendum)`): first, when $n = 1$ (or $X _ {1} = \dots = X _ {n}$), $\widehat{\sigma} _ {\mathrm{mle}}^{2} = 0$ so the likelihood kernel alone has zero rate and is not a proper $\mathop{\mathrm{NormalGamma}}\nolimits$ density; second, multiplying (16.2) directly by the normalized $\mathop{\mathrm{NormalGamma}}\nolimits(\bar{\mu}, \lambda, \alpha, \beta)$ prior of `Definition (16.6 normal-gamma distribution)` works for *all* $n \ge 1$ and *all* $X \in ℝ^{n}$ and reveals both exact hyperparameters (`Example (16.7 Normal-Gamma)`): completing the square $n(\mu - \bar{X} _ {n})^{2} + \lambda(\mu - \bar{\mu})^{2} = (n + \lambda)(\mu - \widehat{\mu} _ {\mathrm{Bayes}})^{2} + \frac{n\lambda}{n + \lambda}(\bar{X} _ {n} - \bar{\mu})^{2}$ in $L _ {n}(X \mid \mu, \nu)\pi(\mu, \nu)$ ${} \propto \nu^{n/2}\exp(-\frac{\nu}{2}[n\widehat{\sigma} _ {\mathrm{mle}}^{2} + n(\mu - \bar{X} _ {n})^{2}]) \cdot \nu^{\alpha - 1/2}\exp(-\nu[\beta + \frac{\lambda}{2}(\mu - \bar{\mu})^{2}])$ ${} = \nu^{1/2}\exp(-\frac{1}{2}(n + \lambda)\nu(\mu - \widehat{\mu} _ {\mathrm{Bayes}})^{2}) \cdot \nu^{(n/2 + \alpha) - 1}\exp(-\beta _ {n}\nu)$ proves $(\mu, \nu) \mid X \sim \mathop{\mathrm{NormalGamma}}\nolimits(\widehat{\mu} _ {\mathrm{Bayes}}, n + \lambda, \alpha _ {n}, \beta _ {n})$ with exact shape $\alpha _ {n} = \frac{n}{2} + \alpha \gt \frac{1}{2}$ (versus $\frac{n-1}{2} + \alpha$ printed) and exact rate $\beta _ {n} = \beta + \frac{1}{2}n\widehat{\sigma} _ {\mathrm{mle}}^{2} + \frac{n\lambda}{2(n + \lambda)}(\bar{X} _ {n} - \bar{\mu})^{2} \gt 0$ (retaining the prior-sample mean-discrepancy penalty; Robert and Casella (2004, Section 1.2)). Because $\alpha _ {n} \gt 1/2$ holds for all $n \ge 1$ and ${\alpha \gt 0}$, `Result (16.6 normal-gamma means)` guarantees $𝔼[\vert\mu\vert \mid X] \lt \infty$ and $𝔼[\mu \mid X] = \widehat{\mu} _ {\mathrm{Bayes}}$, while $𝔼[\nu \mid X] = \frac{\alpha _ {n}}{\beta _ {n}} = \frac{n + 2\alpha}{n\widehat{\sigma} _ {\mathrm{mle}}^{2} + 2\beta + n\lambda(\bar{X} _ {n} - \bar{\mu})^{2}/(n + \lambda)}$ (and $𝔼[\sigma^{2} \mid X] = \frac{\beta _ {n}}{\alpha _ {n} - 1}$ for $n + 2\alpha \gt 2$). The printed degree-of-freedom loss $(n - 1)/2$ and zero discrepancy term arise instead in the improper Jeffreys limit $\pi(\mu, \nu) \propto \nu^{-1}$ ($\lambda = \beta = 0$, $\alpha = -1/2$) for $n \ge 2$ with $s^{2} \gt 0$ (`Definition (16.3 posterior density)`), where integrating out $\mu$ consumes $\nu^{-1/2}$.

**Note.** The display following the prior specification multiplies the two normal-gamma kernels. The subsequent text reads off the means. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 403-412, 424-446; proof lines 414-422; manuscript p. 325-326.

**Note (references).** (1) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L586-L652)
