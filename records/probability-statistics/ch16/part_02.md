[Probability and Statistics: records](../README.md) / [`ch16`](../ch16.md) / part 2 of 3

### Result (16.9 mean with known precision)

**Depends on:** Definition (16.9 normal precision), Result (16.9 normal likelihood in mean and precision), Example (16.7 Normal), Definition (16.4 Bayes estimator and posterior mean)

**Regime.** Normal sampling with known precision and a normal prior for the unknown mean.

**Delivers.** Normal posterior and a precision-weighted average of the sample and prior means.

**Statement.**
**Estimation of** $\mu$ **with known** $\nu$.
The likelihood as a function of $\mu$ is proportional to $\mathrm{N}\left(\bar{X} _ {n}, 1 /(n \nu)\right)$. It follows that the natural conjugate prior is the Normal distribution. Let the prior be $\pi(\mu)=\mathrm{N}(\bar{\mu}, 1 / \bar{\nu})$. For this prior, $\bar{\mu}$ controls location and $\bar{\nu}$ controls the spread of the prior.

Thus the posterior density is $\mathrm{N}\left(\frac{n \nu \bar{X} _ {n}+\bar{\nu}}{n \nu+\bar{\nu}}, \frac{1}{n \nu+\bar{\nu}}\right)$.
The posterior mean (the Bayes estimator) for the mean $\mu$ is

$$
    \widehat{\mu} _ {\text {Bayes }}=\frac{n \nu \bar{X} _ {n}+\bar{\nu}\bar{\mu}}{n \nu+\bar{\nu}} .
$$

This estimator is a weighted average of the sample mean $\bar{X} _ {n}$ and the prior mean $\bar{\mu}$. Greater weight is placed on the sample mean when $n \nu$ is large (when estimation variance is small) or when $\bar{\nu}$ is small (when the prior variance is large) and vice-versa. For fixed priors as the sample size $n$ increases the posterior mean converges to the sample mean $\bar{X} _ {n}$.

**Proof.**
The product of the likelihood and prior is

$$
    \begin{aligned}
    L _ {n}(X \mid \mu) \pi(\mu \mid \bar{\mu}, \bar{\nu}) & =\mathrm{N}\left(\bar{X} _ {n}, 1 /(n \nu)\right) \times \mathrm{N}(\bar{\mu}, 1 / \bar{\nu}) \cr
    & \propto \mathrm{N}\left(\frac{n \nu \bar{X} _ {n}+\bar{\nu}\bar{\mu}}{n \nu+\bar{\nu}}, \frac{1}{n \nu+\bar{\nu}}\right) \cr
    & =\pi(\mu \mid X) .
    \end{aligned}
$$

**Note (printed slip).** The sentence stating the posterior density prints mean $(n\nu\bar{X} _ n+\bar{\nu})/(n\nu+\bar{\nu})$; read $(n\nu\bar{X} _ n+\bar{\nu}\bar{\mu})/(n\nu+\bar{\nu})$, matching the displays immediately above and below.

**Note (addendum).** In the product display for $L _ n(X\mid\mu)\pi(\mu\mid\bar{\mu},\bar{\nu})$, the first line prints $=$ where $\propto$ holds in $\mu$: the likelihood $L _ n(X\mid\mu)$ equals the $\mathrm{N}(\bar{X} _ n,1/(n\nu))$ density only up to a data-dependent factor independent of $\mu$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, ${\nu \gt 0}$, $\bar{\nu} \gt 0$, and $\bar{\mu} \in ℝ$, so $n\nu + \bar{\nu} \gt 0$. From (16.2), absorbing $(2\pi)^{-n/2}\nu^{n/2}\exp(-\frac{1}{2}n\nu\widehat{\sigma} _ {\mathrm{mle}}^{2}) \gt 0$ into the $\mu$-free proportionality constant and completing the square as in `Example (16.7 Normal)` gives $L _ {n}(X \mid \mu)\pi(\mu \mid \bar{\mu}, \bar{\nu}) \propto \exp(-\frac{1}{2}[n\nu(\mu - \bar{X} _ {n})^{2} + \bar{\nu}(\mu - \bar{\mu})^{2}]) \propto \exp(-\frac{1}{2}(n\nu + \bar{\nu})(\mu - \widehat{\mu} _ {\mathrm{Bayes}})^{2})$, proving $\mu \mid X \sim \mathrm{N}(\widehat{\mu} _ {\mathrm{Bayes}}, (n\nu + \bar{\nu})^{-1})$. More generally, in the multivariate linear Gaussian model $𝒀 \mid 𝑿, \beta \sim \mathrm{N}(𝑿\beta, \boldsymbol{\Sigma} _ {e})$ ($\boldsymbol{\Sigma} _ {e} \gt 0$ of order $n$, $𝑿 \in ℝ^{n \times k}$) with conjugate prior $\beta \sim \mathrm{N}(\bar{\beta}, 𝑽 _ {0})$ ($𝑽 _ {0} \gt 0$ of order $k$), Horn and Johnson (2012, Observation 7.1.3) and Horn and Johnson (2012, Corollary 7.1.7) ensure $𝑽 _ {n}^{-1} := 𝑽 _ {0}^{-1} + 𝑿^{\prime}\boldsymbol{\Sigma} _ {e}^{-1}𝑿 \gt 0$ (even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ or $n \lt k$!), and the Sherman-Morrison-Woodbury identity (Horn and Johnson (2012, Section 0.7.4); companion `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)`) yields both equivalent forms of the posterior $\beta \mid 𝒀, 𝑿 \sim \mathrm{N}(\widehat{\beta} _ {\mathrm{Bayes}}, 𝑽 _ {n})$: $𝑽 _ {n} = (𝑽 _ {0}^{-1} + 𝑿^{\prime}\boldsymbol{\Sigma} _ {e}^{-1}𝑿)^{-1} = 𝑽 _ {0} - 𝑽 _ {0}𝑿^{\prime}(\boldsymbol{\Sigma} _ {e} + 𝑿𝑽 _ {0}𝑿^{\prime})^{-1}𝑿𝑽 _ {0}$ and $\widehat{\beta} _ {\mathrm{Bayes}} = 𝑽 _ {n}(𝑽 _ {0}^{-1}\bar{\beta} + 𝑿^{\prime}\boldsymbol{\Sigma} _ {e}^{-1}𝒀) = \bar{\beta} + 𝑽 _ {0}𝑿^{\prime}(\boldsymbol{\Sigma} _ {e} + 𝑿𝑽 _ {0}𝑿^{\prime})^{-1}(𝒀 - 𝑿\bar{\beta})$; specializing to $\bar{\beta} = 0$, $\boldsymbol{\Sigma} _ {e} = \sigma^{2}𝑰 _ {n}$, and $𝑽 _ {0} = \tau^{2}𝑰 _ {k}$ gives $\widehat{\beta} _ {\mathrm{Bayes}} = (𝑿^{\prime}𝑿 + \lambda 𝑰 _ {k})^{-1}𝑿^{\prime}𝒀$ with $\lambda = \sigma^{2}/\tau^{2}$, recovering ridge regression (`hansen_2022_econometrics :: Definition (29.5 ridge regression estimator)` and `hansen_2022_econometrics :: Result (29.5 full rank of ridge inverse)`). Finally, in the univariate i.i.d. setting, $\widehat{\mu} _ {\mathrm{Bayes}} - \bar{X} _ {n} = \frac{\bar{\nu}}{n\nu + \bar{\nu}}(\bar{\mu} - \bar{X} _ {n}) \to 0$ as $n \to \infty$ holds in probability (respectively, almost surely) whenever $\bar{X} _ {n} = O _ {p}(1)$ (respectively, $\bar{X} _ {n}$ converges a.s., as under $𝔼\vert X _ {1}\vert \lt \infty$ by `Theorem 7.12`).

**Note.** Between the prior specification and the reported posterior, the text multiplies the two normal kernels. The normal product formula is illustrated in Section 16.7, where its derivation is deferred to UNVERIFIED Exercise 16.1. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 344-345, 357-364; proof lines 347-355; manuscript p. 324.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L219-L264)

---

### Result (16.9 precision with zero mean)

**Depends on:** Definition (16.9 normal precision), Example (16.7 Gamma), Definition (16.4 Bayes estimator and posterior mean)

**Regime.** Normal sampling with mean fixed at zero and a gamma prior for precision.

**Delivers.** Gamma posterior, posterior mean of precision and its reciprocal as a variance estimator.

**Statement.**
**Estimation of** $\nu$ **with known** $\mu=0$.
Set $\widetilde{\sigma} _ {\text {mle }}^{2}=n^{-1} \sum _ {i=1}^{n} X _ {i}^{2}$. The likelihood equals

$$
    L _ {n}(X \mid \nu)=\frac{\nu^{n / 2}}{(2 \pi)^{n / 2}} \exp \left(-\nu \frac{n \tilde{\sigma} _ {\mathrm{mle}}^{2}}{2}\right) .
$$

which is proportional to gamma $\left(1+n / 2, \sum _ {i=1}^{n} \mkern0mu X _ {i}^{2} / 2\right)$. It follows that the natural conjugate prior is the gamma distribution. Let the prior be $\pi(\nu)=\mathop{\mathrm{gamma}}\nolimits(\alpha, \beta)$. It is helpful to recall that the mean of this distribution is $\bar{\nu}=\alpha / \beta$, which controls the location. We can alternatively control the location through its inverse $\bar{\sigma}^{2}=1 / \bar{\nu}=\beta / \alpha$. The spread of the prior for $\nu$ increases (and the spread for $\sigma^{2}$ decreases) as $\alpha$ and $\beta$ increase.

Thus the posterior density is gamma $\left(n / 2+\alpha, \frac{1}{2} n \widetilde{\sigma} _ {\text {mle }}^{2}+\beta\right)=\chi _ {n+\alpha}^{2} /\left(n \widetilde{\sigma} _ {\text {mle }}^{2}+2 \beta\right)$. The posterior mean (the Bayes estimator) for the precision $\nu$ is

$$
    \widehat{\nu} _ {\text {Bayes }}=\frac{\frac{n}{2}+\alpha}{\frac{n}{2} \widetilde{\sigma} _ {\mathrm{mle}}^{2}+\beta}=\frac{n+2 \alpha}{n \widetilde{\sigma} _ {\mathrm{mle}}^{2}+2 \alpha \bar{\sigma}^{2}} .
$$

where the second equality uses the relationship $\beta=\alpha \bar{\sigma}^{2}$. An estimator for the variance $\sigma^{2}$ is the inverse of this estimator

$$
    \widehat{\sigma} _ {\text {Bayes }}^{2}=\frac{n \widetilde{\sigma} _ {\mathrm{mle}}^{2}+2 \alpha \bar{\sigma}^{2}}{n+2 \alpha} .
$$

This is a weighted average of the MLE $\widetilde{\sigma} _ {\text {mle }}^{2}$ and prior value $\bar{\sigma}^{2}$, with greater weight on the MLE when $n$ is large and/or $\alpha$ is small, the latter corresponding to a prior which is dispersed in $\sigma^{2}$.

**Proof.**
The product of the likelihood and prior is

$$
    \begin{aligned}
    L _ {n}(X \mid \nu) \pi(\nu \mid \alpha, \beta) & =\mathop{\mathrm{gamma}}\nolimits\left(1+\frac{n}{2}, \frac{n \widetilde{\sigma} _ {\text {mle }}^{2}}{2}\right) \times \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta) \cr
    & \propto \mathop{\mathrm{gamma}}\nolimits\left(\frac{n}{2}+\alpha, \frac{n \widetilde{\sigma} _ {\text {mle }}^{2}}{2}+\beta\right) \cr
    & =\pi(\nu \mid X) .
    \end{aligned}
$$

**Note (printed slip).** The chi-square subscript is $n+\alpha$, although the gamma shape immediately to its left gives $n+2\alpha$ degrees of freedom.

**Note (addendum).** The text says the spread of the gamma prior for precision increases as its two parameters increase. Holding its stated mean $\alpha/\beta$ fixed, its variance $\alpha/\beta^2$ decreases as both increase proportionally.

**Note (addendum).** In the product display for $L _ n(X\mid\nu)\pi(\nu\mid\alpha,\beta)$, the first line prints $=$ where $\propto$ holds in $\nu$: the likelihood $L _ n(X\mid\nu)$ equals the $\mathop{\mathrm{gamma}}\nolimits(1+n/2,n\widetilde{\sigma} _ {\mathrm{mle}}^2/2)$ density only up to a data-dependent factor independent of $\nu$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and strictly positive prior hyperparameters ${\alpha \gt 0, \beta \gt 0}$ (so $\bar{\sigma}^{2} = \beta/\alpha \gt 0$). Proportionality of $L _ {n}(X \mid \nu)$ alone to a proper $\mathop{\mathrm{gamma}}\nolimits(1 + n/2, \frac{1}{2}n\widetilde{\sigma} _ {\mathrm{mle}}^{2})$ density requires $\sum _ {i=1}^{n} X _ {i}^{2} \gt 0$ (which holds with probability ${1}$ under continuous $\mathrm{N}(0, \nu^{-1})$ sampling, failing only at the $ℝ^{n}$-null origin $X = 0$), whereas multiplying $L _ {n}(X \mid \nu)$ directly by $\pi(\nu \mid \alpha, \beta)$ yields the proper $\mathop{\mathrm{gamma}}\nolimits(\frac{n}{2} + \alpha, \frac{1}{2}n\widetilde{\sigma} _ {\mathrm{mle}}^{2} + \beta)$ posterior for *every* $X \in ℝ^{n}$ since $\frac{1}{2}n\widetilde{\sigma} _ {\mathrm{mle}}^{2} + \beta \ge \beta \gt 0$. Importantly, $\widehat{\sigma} _ {\mathrm{Bayes}}^{2} := 1/\widehat{\nu} _ {\mathrm{Bayes}} = \frac{n\widetilde{\sigma} _ {\mathrm{mle}}^{2} + 2\beta}{n + 2\alpha}$ is the plug-in reciprocal of the posterior mean of $\nu$, *not* the quadratic-loss Bayes estimator (posterior mean) of $\sigma^{2} = \nu^{-1}$: under $\nu \mid X \sim \mathop{\mathrm{gamma}}\nolimits(\alpha _ {n}, \beta _ {n})$ ($\alpha _ {n} = n/2 + \alpha$, $\beta _ {n} = \frac{1}{2}n\widetilde{\sigma} _ {\mathrm{mle}}^{2} + \beta$), `Theorem 2.4` gives the Inverse-Gamma posterior density $f _ {\sigma^{2} \mid X}(v) = \frac{\beta _ {n}^{\alpha _ {n}}}{\Gamma(\alpha _ {n})}v^{-\alpha _ {n} - 1}e^{-\beta _ {n}/v}$ ($v \gt 0$), whose posterior mean $𝔼[\sigma^{2} \mid X] = \frac{\beta _ {n}}{\alpha _ {n} - 1} = \frac{n\widetilde{\sigma} _ {\mathrm{mle}}^{2} + 2\beta}{n + 2\alpha - 2}$ (`Theorem A.28`) is finite if and only if $n + 2\alpha \gt 2$, and strictly exceeds $\widehat{\sigma} _ {\mathrm{Bayes}}^{2} = \frac{\beta _ {n}}{\alpha _ {n}}$ by strict convexity of $u \mapsto u^{-1}$ on $(0, \infty)$ and Jensen's inequality (`Theorem 2.9`).

**Note.** The intervening display multiplies the likelihood kernel by the gamma prior. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 368-375, 387-399; proof lines 377-385; manuscript p. 324-325.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L361-L406)

---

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

---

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

---

### Definition 16.1

**Depends on:** Definition (16.3 posterior density)

**Statement.**
**Definition 16.1** A $1-\eta$ **credible interval** for $\theta$ is an interval estimator $C=[L, U]$ such that

$$
    ℙ[\theta \in C \mid X]=1-\eta .
$$

**Note (addendum).** Mathematical completion: Requires $\eta \in (0, 1)$, scalar parameter $\theta \in \Theta \subseteq ℝ$, sample-measurable endpoints $L(X) \le U(X)$, and a proper posterior distribution ($0 \lt m(X) \lt \infty$). Conceptually, contrast `Definition 16.1` with frequentist confidence intervals (`Definition 14.1`, `Definition 14.2`): here $X$ is fixed at its observed realization and $\theta$ is integrated under $\Pi(\cdot \mid X)$, whereas in `Definition 14.1` $\theta$ is fixed and $(L(X), U(X))$ is random under $P _ {\theta}^{\otimes n}$ (the two coverages coincide asymptotically at rate $o _ {p}(1)$ under correct specification by `Theorem 16.2`, but diverge under misspecification!). Exact equality $ℙ[\theta \in [L, U] \mid X] = 1 - \eta$ is attainable for every $\eta \in (0, 1)$ whenever the posterior CDF $\theta \mapsto ℙ[\theta^{\prime} \le \theta \mid X]$ is continuous (in particular, whenever $\theta \mid X$ admits a Lebesgue density $\pi(\theta \mid X)$, e.g. via the equal-tailed quantile interval $[q _ {\eta/2}(\theta \mid X), q _ {1 - \eta/2}(\theta \mid X)]$); for discrete or mixed posteriors with atoms, one relaxes equality to $ℙ[\theta \in C \mid X] \ge 1 - \eta$.

**Note.** C is the interval computed from the data. The following paragraph evaluates its probability by integrating the posterior over C. Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 473-477; manuscript p. 328.

---

### Result (16.10 minimum length of HPD intervals)

**Depends on:** Definition 16.1, Definition 16.2

**Regime.** Comparison among credible intervals of equal posterior probability. No sampling or moment condition stated.

**Delivers.** Smallest interval length at the specified posterior probability.

**Statement.**
The most common approach in Bayesian statistics is to select $C$ by the principle of highest posterior density (HPD). A property of HPD intervals is that they have the smallest length among all $1-\eta$ credible intervals.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of minimum Lebesgue measure of HPD sets): Let $\pi(\cdot \mid X) : ℝ \to [0, \infty)$ be a normalized posterior Lebesgue density, fix $\eta \in (0, 1)$, and let $C^{\ast} = [L^{\ast}, U^{\ast}]$ (or more generally any Borel HPD superlevel set $C^{\ast} \subseteq ℝ$) satisfy $\int _ {C^{\ast}} \pi(\theta \mid X)\thinspace d\theta = 1 - \eta$ and $\pi(\theta _ {1} \mid X) \ge \pi(\theta _ {2} \mid X)$ for all $\theta _ {1} \in C^{\ast}$ and $\theta _ {2} \notin C^{\ast}$. Set $k := \inf _ {\theta \in C^{\ast}} \pi(\theta \mid X)$; then $\pi(\theta \mid X) \ge k$ on $C^{\ast}$ and $\pi(\theta \mid X) \le k$ on $ℝ \setminus C^{\ast}$. Because $\int _ {ℝ \setminus C^{\ast}} \pi(\theta \mid X)\thinspace d\theta = \eta \gt 0$, there exists $\theta _ {0} \notin C^{\ast}$ with $\pi(\theta _ {0} \mid X) \gt 0$, whence $k \ge \pi(\theta _ {0} \mid X) \gt 0$ and $\lambda(C^{\ast}) \le \frac{1}{k}\int _ {C^{\ast}} \pi(\theta \mid X)\thinspace d\theta = \frac{1 - \eta}{k} \lt \infty$ (where $\lambda$ denotes Lebesgue measure; for $C^{\ast} = [L^{\ast}, U^{\ast}]$, $\lambda(C^{\ast}) = U^{\ast} - L^{\ast}$). Now let $C \subseteq ℝ$ be *any* Borel credible set (in particular, any credible interval $C = [L, U]$) satisfying $\int _ {C} \pi(\theta \mid X)\thinspace d\theta \ge 1 - \eta$ and $\lambda(C) \lt \infty$ (if $\lambda(C) = \infty$, $\lambda(C^{\ast}) \lt \lambda(C)$ holds trivially). By the Neyman-Pearson level-set multiplier identity (the Lebesgue-measure analog of `Theorem 13.5`), for every $\theta \in ℝ$ we have $(\mathbb{1} _ {C^{\ast}}(\theta) - \mathbb{1} _ {C}(\theta))(\pi(\theta \mid X) - k) \ge 0$: the product vanishes on $C^{\ast} \cap C$ and $(ℝ \setminus (C^{\ast} \cup C))$, equals $\pi(\theta \mid X) - k \ge 0$ on $C^{\ast} \setminus C$, and equals $k - \pi(\theta \mid X) \ge 0$ on $C \setminus C^{\ast}$. Integrating over $ℝ$ (Bass (2024, Theorem 7.4)) gives $0 \le (\int _ {C^{\ast}} \pi(\theta \mid X)\thinspace d\theta - \int _ {C} \pi(\theta \mid X)\thinspace d\theta) - k(\lambda(C^{\ast}) - \lambda(C)) \le -k(\lambda(C^{\ast}) - \lambda(C))$; dividing by $k \gt 0$ proves $\lambda(C^{\ast}) \le \lambda(C)$, with equality among $1 - \eta$ credible sets if and only if $\pi(\theta \mid X) = k$ for Lebesgue-almost every $\theta \in (C^{\ast} \setminus C) \cup (C \setminus C^{\ast})$ (the exact same proof on $ℝ^{k}$ shows an HPD region minimizes $k$-dimensional Lebesgue volume).

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 485-485; manuscript p. 328.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/HPDModelSelectionAndSampling.lean#L139-L151). Also: [`result_16_10_minimum_length_hpd_intervals_isHPDSet`](../../../lean/Hansen_PSE/Ch16/HPDModelSelectionAndSampling.lean#L153-L164)

---

### Definition 16.2

**Depends on:** Definition 16.1, Definition (16.3 posterior density)

**Statement.**
**Definition 16.2** Let $\pi(\theta \mid X)$ be a posterior density. If $C$ is an interval such that

$$
    \int _ {C} \pi(\theta \mid X) d \theta=1-\eta
$$

and for all $\theta _ {1}, \theta _ {2} \in C$

$$
    \pi\left(\theta _ {1} \mid X\right) \geq \pi\left(\theta _ {2} \mid X\right)
$$

then the interval $C$ is called a **highest posterior density (HPD)** interval of probability $1-\alpha$.

**Note (printed slip).** The condition prints “for all $\theta _ 1,\theta _ 2\in C$” (which would force $\pi(\theta\mid X)$ to be constant on $C$); read “for all $\theta _ 1\in C$ and $\theta _ 2\notin C$”.

**Note (printed slip).** The last sentence gives probability $1-\alpha$ where the defining integral gives $1-\eta$.

**Note (addendum).** Mathematical completion: An HPD set that is a single connected interval need not exist when $\pi(\cdot \mid X)$ is multimodal: for example, if $\theta \mid X \sim \frac{1}{2}\mathrm{N}(-3, 1) + \frac{1}{2}\mathrm{N}(3, 1)$ and $1 - \eta = 0.5$, every upper level set $\lbrace\theta \in ℝ : \pi(\theta \mid X) \ge k\rbrace$ of posterior mass ${0.5}$ is a disjoint union of two intervals around $-3$ and ${3}$, so in general (and for vector $\theta \in ℝ^{k}$) one defines a $1 - \eta$ HPD region as a Borel superlevel set $C(k) = \lbrace\theta \in \Theta : \pi(\theta \mid X) \ge k\rbrace$ satisfying $\int _ {C(k)} \pi(\theta \mid X)\thinspace d\theta = 1 - \eta$. For $\eta \in (0, 1)$, a unique closed $1 - \eta$ HPD interval is guaranteed to exist when $\pi(\cdot \mid X)$ is continuous and unimodal on $ℝ$ (so every superlevel set is a closed bounded interval) and has no flat plateaus of positive Lebesgue measure ($\lambda(\lbrace\theta : \pi(\theta \mid X) = k\rbrace) = 0$ for all $k \gt 0$), since $k \mapsto \int _ {\lbrace\pi \ge k\rbrace} \pi(\theta \mid X)\thinspace d\theta$ is then continuous (by `Theorem A.26`) and strictly decreasing from ${1}$ ($k \downarrow 0$) to ${0}$ ($k \uparrow \max \pi$). Unlike equal-tailed quantile credible intervals (`Result (11.13 quantile equivariance)`), HPD intervals are *not* equivariant under nonlinear smooth strictly monotone reparameterizations $\psi = h(\theta)$, because the Jacobian factor $\vert(h^{-1})^{\prime}(\psi)\vert$ in $\pi _ {\psi}(\psi \mid X) = \pi _ {\theta}(h^{-1}(\psi) \mid X)\vert(h^{-1})^{\prime}(\psi)\vert$ (`Theorem 2.4`) distorts density level sets (`Example (16.10 Normal Variance)`).

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 487-499; manuscript p. 328.

---

### Procedure (16.10 numerical HPD endpoints)

**Depends on:** Definition 16.2

**Statement.**
HPD intervals are constructed as level sets of the (marginal) posterior. Given a posterior density $\pi(\theta \mid X)$, a $1-\eta$ HPD interval $C=[L, U]$ satisfies $\pi(L \mid X)=\pi(U \mid X)$ and $\int _ {L}^{U} \pi(\theta \mid X) d \theta=1-\eta$. In most cases there is no algebraic formula for the credible interval. However it can be found numerically by solving the following equation. Let $F(\theta), f(\theta)$, and $Q(\eta)$ denote the posterior distribution, density, and quantile functions. The lower endpoint $L$ solves the equation

$$
    f(L)-f(Q(1-\eta+F(L)))=0 .
$$

Given $L$ the upper endpoint is $U=Q(1-\eta+F(L))$.

**Note (addendum).** Mathematical completion: Both the equal-height condition $f(L) = f(U)$ and the scalar root-finding equation $g(L) := f(L) - f(Q(1 - \eta + F(L))) = 0$ require explicit regularity conditions: (1) for $1 - \eta + F(L)$ to lie in the domain $(0, 1)$ of $Q = F^{-1}$ ($\eta \in (0, 1){}$), $L$ must be restricted to $\lbrace L : 0 \lt F(L) \lt \eta\rbrace$, i.e., $a \lt L \lt Q(\eta)$ (with boundary limits $L = a$ or $L = Q(\eta)$ checked separately); (2) $f(L) = f(U)$ fails when the mode lies on a finite support boundary (for example, if $\theta \mid X \sim \mathop{\mathrm{Exp}}\nolimits(1)$ on $[0, \infty)$ with $f(\theta) = e^{-\theta}$, the unique $1 - \eta$ HPD interval is $C = [0, -\log \eta]$, where $f(0) = 1 \gt \eta = f(-\log \eta){}$); and (3) if $f$ is continuous and strictly unimodal on an open interval $(a, b) \subseteq (-\infty, \infty)$ (strictly increasing on $(a, m)$ and strictly decreasing on $(m, b)$ with $\lim _ {\theta \downarrow a} f(\theta) = \lim _ {\theta \uparrow b} f(\theta) = 0$), then $F$ is continuous and strictly increasing on $(a, b)$ with continuous inverse $Q = F^{-1}$, and setting $U(L) := Q(1 - \eta + F(L))$, $a _ {\ast} := Q(\max(0, F(m) + \eta - 1))$ (taking $Q(0) := a$), and $b _ {\ast} := \min(m, Q(\eta))$ gives $a \le a _ {\ast} \lt b _ {\ast} \le Q(\eta)$: on $(a, a _ {\ast}]$ we have $L \lt U(L) \le m$ so $g(L) \lt 0$, on $[b _ {\ast}, Q(\eta))$ we have $m \le L \lt U(L)$ so $g(L) \gt 0$, and on $(a _ {\ast}, b _ {\ast})$ we have $L \lt m \lt U(L)$ so $L \mapsto f(L)$ is strictly increasing while $L \mapsto f(U(L))$ is strictly decreasing, making $g(L)$ continuous and strictly increasing on $(a _ {\ast}, b _ {\ast})$ from $\lim _ {L \downarrow a _ {\ast}} g(L) \lt 0$ to $\lim _ {L \uparrow b _ {\ast}} g(L) \gt 0$ and guaranteeing a unique root $L^{\ast} \in (a _ {\ast}, b _ {\ast}) \subseteq (a, Q(\eta))$ by the Intermediate Value Theorem.

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 501-507; manuscript p. 328.

---

### Definition (16.11 posterior model probability)

**Depends on:** Definition (16.3 marginal likelihood)

**Statement.**
Assume that we have a set of $J$ models, or hypotheses, denoted as $ℍ _ {j}$ for $j=1, \ldots, J$. Each model $ℍ _ {j}$ consists of a parametric density $f _ {j}\left(x \mid \theta _ {j}\right)$ with vector-valued parameter $\theta _ {j}$, likelihood function $L _ {j}\left(X \mid \theta _ {j}\right)$, prior density $\pi _ {j}\left(\theta _ {j}\right)$, marginal likelihood $m _ {j}(X)$, and posterior density $\pi _ {j}\left(\theta _ {j} \mid X\right)$. In addition we specify the prior probability that each model is true,

$$
    \pi _ {j}=ℙ\left[ℍ _ {j}\right]
$$

with

$$
    \sum _ {j=1}^{J} \pi _ {j}=1 .
$$

By Bayes Rule, the posterior probability that model $ℍ _ {j}$ is the true model is

$$
    \pi _ {j}(X)=ℙ\left[ℍ _ {j} \mid X\right]=\frac{\pi _ {j} m _ {j}(X)}{\sum _ {i=1}^{J} \pi _ {i} m _ {i}(X)} .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\pi _ {j}(X)$ across $J \ge 2$ possibly non-nested models requires: (1) all $J$ model likelihoods $L _ {1}(x \mid \theta _ {1}), \dots, L _ {J}(x \mid \theta _ {J})$ must be Radon-Nikodym densities with respect to the *same* $\sigma$-finite dominating measure $\mu^{\otimes n}$ on $(𝒳^{n}, 𝒜^{\otimes n})$ (while the parameter spaces $(\Theta _ {j}, ℬ _ {\Theta _ {j}}, \nu _ {j})$ may have arbitrary distinct dimensions $k _ {j}$, including $k _ {j} = 0$ for a point null where $\nu _ {j} = \delta _ {\theta _ {j,0}}$ and $m _ {j}(X) = L _ {j}(X \mid \theta _ {j,0}){}$); (2) $\pi _ {j} \ge 0$ with $\sum _ {j=1}^{J} \pi _ {j} = 1$ and *proper* within-model priors $\int _ {\Theta _ {j}} \pi _ {j}(\theta _ {j})\thinspace d\nu _ {j}(\theta _ {j}) = 1$; and (3) $0 \lt \bar{m}(X) := \sum _ {i=1}^{J} \pi _ {i}m _ {i}(X) \lt \infty$ (which holds $\bar{P} _ {X}$-almost surely under $d\bar{P} _ {X} = \bar{m}\thinspace d\mu^{\otimes n}$ by Bass (2024, Theorem 11.3)). Proper within-model priors are indispensable here (unlike within-model estimation in `Definition (16.3 posterior density)`): scaling an improper prior $\pi _ {j}(\theta _ {j})$ by an arbitrary constant $c _ {j} \gt 0$ leaves $\pi _ {j}(\theta _ {j} \mid X)$ unchanged but scales $m _ {j}(X)$ by $c _ {j}$, making $\pi _ {j}(X)$ arbitrary across models of different dimensions (companion `hansen_2022_econometrics :: Result (28.3 BIC as approximate Bayes model selection)`). In large samples ($n \to \infty$), Laplace's method (`hansen_2022_econometrics :: Theorem 28.1`) gives $-2\log m _ {j}(X) = \mathrm{BIC} _ {j} + O _ {p}(1)$ where $\mathrm{BIC} _ {j} = -2\ell _ {n,j}(\widehat{\theta} _ {j}) + k _ {j}\log n$, so under equal prior probabilities $\pi _ {j} = 1/J$, $\pi _ {j}(X) \approx \exp(-\frac{1}{2}\mathrm{BIC} _ {j})/\sum _ {i=1}^{J}\exp(-\frac{1}{2}\mathrm{BIC} _ {i})$ recovers the Smoothed BIC model-averaging weights of companion `hansen_2022_econometrics :: Definition (28.27 BIC weights and Smoothed BIC estimator)` (and Bayesian Model Averaging in Koop and Korobilis (2016), Section 2.1).

**Note.** Section 16.11 Bayesian Hypothesis Testing. Source passage: Ch_16/Ch_16.md, lines 537-553; manuscript p. 330.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Koop, G. and Korobilis, D. (2016). "Model uncertainty in Panel Vector Autoregressive models." European Economic Review 81, 115–131. · [DOI 10.1016/j.euroecorev.2015.09.006](https://doi.org/10.1016/j.euroecorev.2015.09.006)

---

### Definition (16.11 Bayes test)

**Depends on:** Definition (16.11 posterior model probability)

**Statement.**
A Bayes test selects the model with the highest posterior probability. Since the denominator of this expression is common across models, this is equivalent to selecting the model with the highest value of $\pi _ {j} m _ {j}(X)$. When all models are given equal prior probability (which is common for an agnostic Bayesian hypothesis test) this is the same as selecting the model with the highest marginal likelihood $m _ {j}(X)$.

**Note (addendum).** Mathematical completion: Assuming $0 \lt \sum _ {i=1}^{J} \pi _ {i}m _ {i}(X) \lt \infty$, multiplying $\pi _ {j}(X)$ by the strictly positive common denominator preserves maximizers: $\mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} \pi _ {j}(X) = \mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} \pi _ {j}m _ {j}(X)$ (and equals $\mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} m _ {j}(X)$ under uniform prior model probabilities $\pi _ {1} = \dots = \pi _ {J} = 1/J$), supplemented by a deterministic tie-breaking rule (e.g. smallest index $j$) to ensure sample measurability when the maximum is non-unique. Decision-theoretically, selecting $\widehat{j}(X) \in \mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} \pi _ {j}(X)$ is the exact Bayes rule (`Definition (16.4 Bayes Risk)`) under symmetric ${0}\text{-}{1}$ model-selection loss $\ell(d, j) = \mathbb{1}\lbrace d \ne j\rbrace$ ($d, j \in \lbrace1, \dots, J\rbrace$), since posterior expected loss $R(d \mid X) = \sum _ {j \ne d} \pi _ {j}(X) = 1 - \pi _ {d}(X)$ is minimized by maximizing $\pi _ {d}(X)$ (more generally, for $J = 2$ with asymmetric false-rejection losses $\ell(2, 1) = c _ {21} \gt 0$ and $\ell(1, 2) = c _ {12} \gt 0$, $R(2 \mid X) \lt R(1 \mid X) \iff \pi _ {2}(X)/\pi _ {1}(X) \gt c _ {21}/c _ {12}$); via Laplace approximation (`hansen_2022_econometrics :: Theorem 28.1`), maximizing $\pi _ {j}(X)$ is asymptotically equivalent up to $O _ {p}(1)$ to minimizing $\mathrm{BIC} _ {j}$ (`hansen_2022_econometrics :: Result (28.3 BIC as approximate Bayes model selection)`).

**Note.** Section 16.11 Bayesian Hypothesis Testing. Source passage: Ch_16/Ch_16.md, lines 555-555; manuscript p. 331.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

[Previous part](part_01.md) · [Next part](part_03.md)
