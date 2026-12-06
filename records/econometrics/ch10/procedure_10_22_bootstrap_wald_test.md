[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.22 bootstrap Wald test)

**Depends on:** Definition (10.21 bootstrap p-value)

**Statement.**
If $\theta$ is a vector then to test $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ at size $\alpha$, a common test is based on the Wald statistic $W=\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)$ where $\widehat{\theta}$ is an estimator of $\theta$ and $\widehat{𝑽} _ {\widehat{\theta}}$ is a covariance matrix estimator. For a bootstrap test we use the bootstrap algorithm to calculate the critical value.

The bootstrap algorithm samples with replacement from the dataset. Given a bootstrap sample the bootstrap estimator $\widehat{\theta}^{\ast}$ and covariance matrix estimator $\widehat{𝑽} _ {\widehat{\theta}}^{\ast}$ are calculated. Given these values the bootstrap Wald statistic is

$$
    W^{\ast}=\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{\ast-1}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) .
$$

As for the t-test it is essential that the bootstrap Wald statistic $W^{\ast}$ is centered at the sample estimator $\widehat{\theta}$ instead of the hypothesized value $\theta _ {0}$. This is because $\widehat{\theta}$ is the true value in the bootstrap universe.

Based on $B$ bootstrap replications we calculate the $\alpha^{th}$ quantile $q _ {\alpha}^{\ast}$ of the distribution of the bootstrap Wald statistics $W^{\ast}$. The bootstrap test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $W\gt q _ {1-\alpha}^{\ast}$. More commonly, we calculate a bootstrap p-value. This is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace W^{\ast}(b)\gt W\right\rbrace .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $W^\ast$ on each bootstrap draw requires $\widehat{𝑽} _ {\widehat{\theta}}^\ast \gt 0$ (strictly positive definite $q \times q$ covariance estimator; on finite-sample draws where $\widehat{𝑽} _ {\widehat{\theta}}^\ast$ is singular, define $W^\ast$ via the Moore–Penrose pseudoinverse $(\widehat{𝑽} _ {\widehat{\theta}}^\ast)^+$ or design trimming (10.34)). Under the multivariate smooth-function or regression hypotheses of `Theorem 10.7` / `Theorem 10.18` with $𝑽 _ \theta = 𝑹'𝑽 _ \beta 𝑹 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑹) = q$), $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑽 _ \theta)$ and $n\widehat{𝑽} _ {\widehat{\theta}}^\ast \xrightarrow{p^\ast} 𝑽 _ \theta \gt 0$, so Bootstrap Slutsky and `Theorem 10.5` give $W^\ast \xrightarrow{d^\ast} \chi _ q^2$, establishing first-order validity $ℙ(W \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) \to \alpha$ as $n, B \to \infty$.

**Note.** Section 10.22 Wald-Type Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1261-1275; manuscript p. 288-289.
