[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.8 beta posterior for Bernoulli sampling)

**Depends on:** Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean), Definition (16.7 conjugate prior), Definition (16.7 proportionality to a density), Result (16.7 sufficient conditions for conjugacy)

**Regime.** Random sample of Bernoulli observations with common success probability p and a beta prior with shape parameters α and β.

**Delivers.** Beta posterior shape parameters and the posterior mean of the success probability.

**Statement.**
The probability mass function is $f(x \mid p)=p^{x}(1-p)^{1-x}$.

Consider a random sample with $n$ observations. Let $S _ {n}=\sum _ {i=1}^{n} X _ {i}$. The likelihood is

$$
    L _ {n}(X \mid p)=p^{S _ {n}}(1-p)^{n-S _ {n}} .
$$

It follows that the posterior density for $p$ is

$$
    \begin{aligned}
    \pi(p \mid X) & =\mathop{\mathrm{beta}}\nolimits\left(x \mid S _ {n}+\alpha, n-S _ {n}+\beta\right) \cr
    & =\frac{p^{S _ {n}+\alpha-1}(1-p)^{n-S _ {n}+\beta-1}}{B\left(S _ {n}+\alpha, n-S _ {n}+\beta\right)} .
    \end{aligned}
$$

Since the mean of beta $(\alpha, \beta)$ is $\alpha /(\alpha+\beta)$, the posterior mean (the Bayes estimator for $p$) is

$$
    \begin{aligned}
    \widehat{p} _ {\text {Bayes }} & =\int _ {0}^{1} p \pi(p \mid X) d p \cr
    & =\frac{S _ {n}+\alpha}{n+\alpha+\beta}.
    \end{aligned}
$$

**Proof.**
This likelihood is proportional to a $p \sim$ beta ($1+S _ {n}, 1+n-S _ {n}$) density.

Since multiples of beta densities are beta densities, this shows that the conjugate prior for the Bernoulli likelihood is the beta density.

Given the beta prior

$$
    \pi(p \mid \alpha, \beta)=\frac{p^{\alpha-1}(1-p)^{\beta-1}}{B(\alpha, \beta)}
$$

the product of the likelihood and prior is

$$
    \begin{aligned}
    L _ {n}(X \mid p) \pi(p \mid \alpha, \beta) & \propto p^{S _ {n}}(1-p)^{n-S _ {n}} p^{\alpha-1}(1-p)^{\beta-1} \cr
    & =p^{S _ {n}+\alpha-1}(1-p)^{n-S _ {n}+\beta-1} \cr
    & \propto \mathop{\mathrm{beta}}\nolimits\left(p \mid S _ {n}+\alpha, n-S _ {n}+\beta\right) .
    \end{aligned}
$$

**Note (printed slip).** In the display for $\pi(p\mid X)$, the first line prints $\mathop{\mathrm{beta}}\nolimits(x\mid S _ n+\alpha,n-S _ n+\beta)$; read $\mathop{\mathrm{beta}}\nolimits(p\mid S _ n+\alpha,n-S _ n+\beta)$, matching the density in $p$ on the next line.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $X _ {1}, \dots, X _ {n} \in \lbrace0, 1\rbrace$ (so $0 \le S _ {n} = \sum _ {i=1}^{n} X _ {i} \le n$ under counting measure on $\lbrace0, 1\rbrace^{n}$), $p \in (0, 1)$, and strictly positive prior hyperparameters ${\alpha \gt 0}$ and ${\beta \gt 0}$ (`Definition (3.20 beta distribution and beta function)`; Robert and Casella (2004, Example 1.7)). Then $a := S _ {n} + \alpha \gt 0$ and $b := n - S _ {n} + \beta \gt 0$ for every sample realization $X \in \lbrace0, 1\rbrace^{n}$, so the exact marginal likelihood (Beta-Binomial probability mass function) is $m(X) = \frac{1}{B(\alpha, \beta)}\int _ {0}^{1} p^{a - 1}(1 - p)^{b - 1}\thinspace dp = \frac{B(S _ {n} + \alpha, n - S _ {n} + \beta)}{B(\alpha, \beta)} \in (0, \infty)$, and dividing $L _ {n}(X \mid p)\pi(p \mid \alpha, \beta)$ by $m(X)$ proves $p \mid X \sim \mathop{\mathrm{beta}}\nolimits(a, b)$. Using $B(a, b) = \Gamma(a)\Gamma(b)/\Gamma(a + b)$ and $\Gamma(z + 1) = z\Gamma(z)$ (`Theorem A.28`, `Result (3.20 beta moments)`), the posterior mean is $\widehat{p} _ {\mathrm{Bayes}} = \frac{B(a + 1, b)}{B(a, b)} = \frac{a}{a + b} = \frac{S _ {n} + \alpha}{n + \alpha + \beta} = \frac{n}{n + \alpha + \beta}\widehat{p} _ {\mathrm{mle}} + \frac{\alpha + \beta}{n + \alpha + \beta}\frac{\alpha}{\alpha + \beta}$ (with posterior variance $\frac{ab}{(a + b)^{2}(a + b + 1)}$), an explicit shrinkage convex combination of $\widehat{p} _ {\mathrm{mle}} = S _ {n}/n$ and prior mean $\alpha/(\alpha + \beta)$.

**Note.** The intervening passage gives the beta prior and multiplies it by the likelihood. The source then uses the beta mean in the statement’s final display. Section 16.8 Bernoulli Sampling. Source passage: Ch_16/Ch_16.md, lines 270-276, 298-314; proof lines 278-296; manuscript p. 322-323.

**Note (references).** (1) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L111-L140)
