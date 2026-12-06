[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.11 asymptotic standard error)

**Depends on:** Definition (7.10 estimated variance of a transformation)

**Statement.**
As described in Section 4.15, a standard error is an estimator of the standard deviation of the distribution of an estimator. Thus if $\widehat{𝑽} _ {\widehat{\beta}}$ is an estimator of the covariance matrix of $\widehat{\beta}$ then standard errors are the square roots of the diagonal elements of this matrix. These take the form

$$
    s\left(\widehat{\beta} _ {j}\right)=\sqrt{\widehat{𝑽} _ {\widehat{\beta} _ {j}}}=\sqrt{\left[\widehat{𝑽} _ {\widehat{\beta}}\right] _ {j j}} .
$$

Standard errors for $\widehat{\theta}$ are constructed similarly. Supposing that $\theta=h(\beta)$ is real-valued then the standard error for $\widehat{\theta}$ is the square root of (7.30)

$$
    s(\widehat{\theta})=\sqrt{\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}}=\sqrt{n^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}} .
$$

When the justification is based on asymptotic theory we call $s\left(\widehat{\beta} _ {j}\right)$ or $s(\widehat{\theta})$ an **asymptotic standard error** for $\widehat{\beta} _ {j}$ or $\widehat{\theta}$.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\theta}}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}=n^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹} \qquad (7.30)
$$

**Note (addendum).** Mathematical completion: In the scalar case $q = 1$ (written $\theta = h(\beta)$ here for $\theta = r(\beta)$ of Section 7.10), positive semidefiniteness $\widehat{𝑽} _ {\widehat{\beta}} \ge 0$ on the regular sample event ensures $[\widehat{𝑽} _ {\widehat{\beta}}] _ {jj} = e _ {j}'\widehat{𝑽} _ {\widehat{\beta}}e _ {j} \ge 0$ and $\widehat{𝑹}'\widehat{𝑽} _ {\widehat{\beta}}\widehat{𝑹} \ge 0$, so both real square roots are nonnegatively well-defined; under `Assumptions 7.2`, `7.3`, and `7.4` ($V _ {\theta} \gt 0$), $\sqrt{n}s(\widehat{\theta}) = \sqrt{\widehat{V} _ {\theta}} \xrightarrow{p} \sqrt{V _ {\theta}} \gt 0$ (`Theorem 7.10`, `Theorem 6.6`), implying $s(\widehat{\theta}) = O _ {p}(n^{-1/2})$ and $ℙ(s(\widehat{\theta}) \gt 0) \to 1$.

**Note.** For scalar parameters the standard error is the square root of the estimated sampling variance. Section 7.11 Asymptotic Standard Errors. Source passage: Ch_07/Ch_07.md, lines 763-775; manuscript p. 177.
