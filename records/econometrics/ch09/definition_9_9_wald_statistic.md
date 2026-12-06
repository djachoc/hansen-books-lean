[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.9 Wald statistic)

**Depends on:** Definition (9.1 point hypothesis)

**Statement.**
The t-test is appropriate when the null hypothesis is a real-valued restriction. More generally there may be multiple restrictions on the coefficient vector $\beta$. Suppose that we have $q\gt1$ restrictions which can be written in the form (9.1). It is natural to estimate $\theta=r(\beta)$ by the plug-in estimator $\widehat{\theta}=r(\widehat{\beta})$. To test $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ one approach is to measure the magnitude of the discrepancy $\widehat{\theta}-\theta _ {0}$. As this is a vector there is more than one measure of its length. One simple measure is the weighted quadratic form known as the **Wald statistic**. This is (7.37) evaluated at the null hypothesis

$$
    W=W\left(\theta _ {0}\right)=\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) \qquad (9.6)
$$

where $\widehat{𝑽} _ {\widehat{\theta}}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}$ is an estimator of $𝑽 _ {\widehat{\theta}}$ and $\widehat{𝑹}=\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime}$. Notice that we can write $W$ alternatively as

$$
    W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\theta}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)
$$

using the asymptotic variance estimator $\widehat{𝑽} _ {\theta}$, or we can write it directly as a function of $\widehat{\beta}$ as

$$
    W=\left(r(\widehat{\beta})-\theta _ {0}\right)^{\prime}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}\right)^{-1}\left(r(\widehat{\beta})-\theta _ {0}\right) .
$$

Also, when $r(\beta)=𝑹^{\prime} \beta$ is a linear function of $\beta$, then the Wald statistic simplifies to

$$
    W=\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime} \widehat{𝑽} _ {\widehat{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) .
$$

The Wald statistic $W$ is a weighted Euclidean measure of the length of the vector $\widehat{\theta}-\theta _ {0}$. When $q=1$ then $W=T^{2}$, the square of the t-statistic, so hypothesis tests based on $W$ and $\vert T\vert$ are equivalent. The Wald statistic (9.6) is a generalization of the t-statistic to the case of multiple restrictions. As the Wald statistic is symmetric in the argument $\widehat{\theta}-\theta _ {0}$ it treats positive and negative alternatives symmetrically. Thus the inherent alternative is always two-sided.

**Referenced equations:**

$$
    \theta=\theta _ {0} \qquad (9.1)
$$

$$
    W(\theta)=(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta}-\theta)=n(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta}-\theta) . \qquad (7.37)
$$

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $W(\theta _ {0})$ in (9.6) requires $1 \le q \le k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, differentiability of $r$ at $\widehat{\beta}$, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$, and positive definiteness of the $q \times q$ matrix $\widehat{𝑽} _ {\widehat{\theta}} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\widehat{\beta}}\widehat{𝑹} \gt 0$ (guaranteed when $\widehat{𝑽} _ {\widehat{\beta}} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$ by `Theorem A.4`). Under any nonsingular *linear* reparameterization $\widetilde{r}(\beta) - \widetilde{\theta} _ {0} = 𝑨(r(\beta) - \theta _ {0})$ ($𝑨 \in ℝ^{q \times q}$, $\det 𝑨 \neq 0$), $\widehat{\widetilde{𝑹}} = \widehat{𝑹}𝑨^{\prime}$ implies $\widetilde{W} = (r(\widehat{\beta}) - \theta _ {0})^{\prime}𝑨^{\prime}(𝑨\widehat{𝑽} _ {\widehat{\theta}}𝑨^{\prime})^{-1}𝑨(r(\widehat{\beta}) - \theta _ {0}) = W$, so $W$ is invariant to invertible linear transformations of the restrictions, whereas nonlinear diffeomorphisms destroy invariance (`Example (9.17 powers of the mean)`).

**Note.** Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 247-271; manuscript p. 229-230.
