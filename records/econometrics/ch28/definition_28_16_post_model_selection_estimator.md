[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.16 post-model-selection estimator)

**Depends on:** none

**Statement.**
To keep things simple consider an estimator with an exact normal distribution and known covariance matrix. Normalizing the latter to the identity we consider the setting

$$
    \widehat{\theta} \sim \mathrm{N}\left(\theta, 𝑰 _ {K}\right)
$$

and the class of model selection estimators

$$
    \widehat{\theta} _ {\mathrm{pms}}=\left\lbrace\begin{array}{lll}
    \widehat{\theta} & \text { if } & \widehat{\theta}^{\prime} \widehat{\theta}\gt c \cr
    0 & \text { if } & \widehat{\theta}^{\prime} \widehat{\theta} \leq c
    \end{array}\right.
$$

for some $c$. AIC sets $c=2 K$, BIC sets $c=K \log (n)$, and 5\% significance testing sets $c$ to equal the 95\% quantile of the $\chi _ {K}^{2}$ distribution. It is common to call $\widehat{\theta} _ {\text {pms }}$ a **post-model-selection (PMS)** estimator

**Note (addendum).** Mathematical completion: Here $c \ge 0$ is a deterministic threshold (for $c \lt 0$, $\widehat{\theta} _ {\mathrm{pms}} \equiv \widehat{\theta}$). Because $\widehat{\theta} _ {\mathrm{pms}} = \widehat{\theta}\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \gt c\rbrace$ satisfies $\Vert\widehat{\theta} _ {\mathrm{pms}}\Vert \le \Vert\widehat{\theta}\Vert$, it is Borel measurable and lies in $L^{p}(ℙ; ℝ^{K})$ for every $p \in [1, \infty)$ under $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑰 _ {K})$, while for $c \gt 0$ it has a jump discontinuity of Euclidean magnitude $\sqrt{c}$ across the sphere $\lbrace\Vert\widehat{\theta}\Vert^{2} = c\rbrace$ (a Lebesgue-null set). For general $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, transforming $Z = 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(𝑽^{-1/2}\theta, 𝑰 _ {K})$ immediately extends all results of Section 28.16 to $\widehat{\theta} _ {\mathrm{pms}} = \widehat{\theta}\mathbb{1}\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \gt c\rbrace$ under $𝑽^{-1}$-weighted MSE with $\lambda = \theta^{\prime}𝑽^{-1}\theta$.

**Note.** Defines the canonical normal post-model-selection (PMS) threshold estimator $\widehat{\theta} _ {\mathrm{pms}}=\widehat{\theta}\mathbb{1}\lbrace\widehat{\theta}'\widehat{\theta}\gt c\rbrace$ under $\widehat{\theta}\sim\mathrm{N}(\theta,𝑰 _ K)$. Section 28.16 The MSE of Model Selection Estimators. Source passage: Ch_28/Ch_28.md, lines 854-869; manuscript p. 891.
