[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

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
