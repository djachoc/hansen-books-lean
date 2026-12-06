[Econometrics: records](../README.md) / [`examples_ch28`](README.md)

### Example (28.2 stylized exclusion-restriction selection)

**Depends on:** Definition (28.2 weighted mean-squared error), Result (28.2 WMSE under exclusion restriction)

**Statement.**
(See Exercise 28.1) The WMSE of $\widehat{\theta}$ is smaller if $K\lt\lambda$ and the WMSE of $\widetilde{\theta}$ is smaller if $K\gt\lambda$. One insight from this simple analysis is that we should prefer smaller (simpler) models when potentially omitted variables have small coefficients relative to estimation variance, and should prefer larger (more complicated) models when these variables have large coefficients relative to estimation variance. Another insight is that this choice is infeasible because $\lambda$ is unknown.

The comparison between (28.1) and (28.2) is a basic bias-variance trade-off. The estimator $\widehat{\theta}$ is unbiased but has a variance contribution of $K$. The estimator $\widetilde{\theta}$ has zero variance but has a squared bias contribution $\lambda$. The WMSE combines these two components.

Selection based on WMSE suggests that we should ideally select the estimator $\widehat{\theta}$ if $K\lt\lambda$ and select $\tilde{\theta}$ if $K\gt\lambda$. A feasible implementation replaces $\lambda$ with an estimator. A plug-in estimator is $\widehat{\lambda}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}=W$, the Wald statistic for the test of $\theta=0$. However, the estimator $\widehat{\lambda}$ has expectation

$$
    𝔼[\widehat{\lambda}]=𝔼\left[\widehat{\theta}^{\prime} 𝑽^{-1 \prime} \widehat{\theta}\right]=\theta^{\prime} 𝑽^{-1 \prime} \theta+𝔼\left[(\widehat{\theta}-\theta)^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right]=\lambda+K
$$

so is biased. An unbiased estimator is $\widetilde{\lambda}=\widehat{\lambda}-K$. Notice that $\widetilde{\lambda}\gt K$ is the same as $W\gt2 K$. This leads to the model-selection rule: Use $\widehat{\theta}$ if $W\gt2 K$ and use $\widetilde{\theta}$ otherwise.

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widehat{\theta}]=K  \qquad (28.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and symmetric $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \gt 0$ (so $𝑽^{-1\prime} = 𝑽^{-1}$ in the displayed expectation), decomposing $\widehat{\theta} = \theta + (\widehat{\theta} - \theta)$ gives $𝔼[\widehat{\lambda}] = 𝔼[\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}] = \theta^{\prime}𝑽^{-1}\theta + 2\theta^{\prime}𝑽^{-1}𝔼[\widehat{\theta} - \theta] + 𝔼[(\widehat{\theta} - \theta)^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)] = \lambda + 0 + \mathop{\mathrm{tr}}\nolimits(𝑽𝑽^{-1}) = \lambda + K$ without any normality assumption, whence $𝔼[\widetilde{\lambda}] = 𝔼[W - K] = \lambda$. Note, however, that plugging $\widetilde{\lambda}$ into the oracle rule $\lambda \gt K$ produces the discontinuous pre-test estimator $\widehat{\theta} _ {\mathrm{pms}} = \widehat{\theta}\mathbb{1}\lbrace W \gt 2K\rbrace$ (`Definition (28.16 post-model-selection estimator)` with AIC threshold $c = 2K$), whose actual WMSE does not equal $\min(K, \lambda)$ and exceeds $K$ for intermediate values of $\lambda$ (`Theorem 28.10`).

**Note.** Illustrates the bias-variance trade-off between $\widehat{\theta}$ and $\widetilde{\theta}=0$, shows $𝔼[\widehat{\lambda}]=\lambda+K$ for the Wald statistic $\widehat{\lambda}=W$, and motivates the feasible selection rule $W\gt2K$ via the unbiased estimator $\widetilde{\lambda}=\widehat{\lambda}-K$. Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 47-57; manuscript p. 871.
