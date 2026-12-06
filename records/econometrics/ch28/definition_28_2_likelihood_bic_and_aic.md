[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.2 likelihood BIC and AIC)

**Depends on:** none

**Statement.**
We next list two commonly-used selection criteria for likelihood-based estimation. Let $f(y, \theta)$ be a parametric density with a $K \times 1$ parameter $\theta$. The likelihood $L _ {n}(\theta)=\prod _ {i=1}^{n} f\left(Y _ {i}, \theta\right)$ is the density evaluated at the observations. The maximum likelihood estimator $\widehat{\theta}$ maximizes $\ell _ {n}(\theta)=\log L _ {n}(\theta)$.

**Bayesian Information Criterion**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

**Akaike Information Criterion**

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

**Note (addendum).** Mathematical completion: Meaningful comparison of $\mathrm{BIC}$ or $\mathrm{AIC}$ across candidate parametric densities $f _ {m}(y, \theta _ {m})$ requires all densities to be Radon–Nikodym derivatives with respect to the *same* $\sigma$-finite dominating measure $\mu$ on the observation space (changing $\mu$ to $\widetilde{\mu}$ shifts $-2\ell _ {n}(\widehat{\theta})$ by $2\sum _ {i=1}^{n}\log\frac{d\widetilde{\mu}}{d\mu}(Y _ {i})$, so discrete mass functions and continuous Lebesgue densities, or densities of $Y _ {i}$ versus $\log Y _ {i}$ without the Jacobian $-2\sum _ {i=1}^{n}\log Y _ {i}$, cannot be compared directly), together with $n \ge 1$ and existence of a maximizer $\widehat{\theta} \in \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\ell _ {n}(\theta)$ satisfying $0 \lt L _ {n}(\widehat{\theta}) \lt \infty$ ($\ell _ {n}(\widehat{\theta}) \in ℝ$).

**Note.** General parametric log-likelihood definitions of the Bayesian Information Criterion (BIC) and Akaike Information Criterion (AIC) with $K$ estimated parameters. Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 85-97; manuscript p. 872.
