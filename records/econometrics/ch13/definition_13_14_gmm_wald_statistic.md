[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.14 GMM Wald statistic)

**Depends on:** Definition 13.1, Definition (13.12 GMM covariance matrix estimators and standard errors)

**Statement.**
For a given function $r(\beta): ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$ we define the parameter $\theta=r(\beta)$. The GMM estimator of $\theta$ is $\widehat{\theta} _ {\text {gmm }}=r\left(\widehat{\beta} _ {\text {gmm }}\right)$. By the delta method it is asymptotically normal with covariance matrix $𝑽 _ {\theta}=$ $𝑹^{\prime} 𝑽 _ {\beta} 𝑹$ where $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$. An estimator of the asymptotic covariance matrix is $\widehat{𝑽} _ {\theta}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}$ where $\widehat{𝑹}=\frac{\partial}{\partial \beta} r\left(\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime}$. When $\theta$ is scalar then an asymptotic standard error for $\widehat{\theta} _ {\mathrm{gmm}}$ is formed as $\sqrt{n^{-1} \widehat{𝑽} _ {\theta}}$.

A standard test of the hypothesis $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ is based on the Wald statistic

$$
    W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) .
$$

Let $G _ {q}(u)$ denote the $\chi _ {q}^{2}$ distribution function.

**Note (addendum).** Mathematical completion: In the displayed statistic $W = n(\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta} - \theta _ {0})$, the subscript on $\widehat{𝑽} _ {\widehat{\theta}}^{-1}$ mixes the two scaling conventions of `Definition (7.16 Wald statistic)`: because the preceding paragraph defines $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} = O _ {p}(1)$ at the $\sqrt{n}$-scaled asymptotic-variance level (with scalar standard error $\sqrt{n^{-1}\widehat{𝑽} _ {\theta}}$), read $W = n(\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta} - \theta _ {0}) = (\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta} - \theta _ {0})$ where $\widehat{𝑽} _ {\widehat{\theta}} := n^{-1}\widehat{𝑽} _ {\theta}$. Well-posedness requires $1 \le q \le k$, differentiability of $r$ at $\widehat{\beta} _ {\mathrm{gmm}}$, and $\widehat{𝑽} _ {\theta} \gt 0$ (which requires $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$ and holds w.p.a. 1 under `Assumption 12.2` and `Assumption 7.3`); for nonlinear $r(\beta)$, $W$ is *not* invariant to algebraically equivalent nonlinear reformulations of $ℍ _ {0}$ (cf. Section 9.17 and `Theorem 13.12`).

**Note.** Section 13.14 Wald Test. Source passage: Ch_13/Ch_13.md, lines 375-383; manuscript p. 423.
