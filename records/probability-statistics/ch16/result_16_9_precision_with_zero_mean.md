[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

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
