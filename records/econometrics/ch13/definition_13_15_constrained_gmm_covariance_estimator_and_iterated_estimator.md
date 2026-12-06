[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.15 constrained GMM covariance estimator and iterated estimator)

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Definition (13.11 iterated GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Statement.**
The asymptotic covariance matrix (13.20) can be estimated by

$$
    \begin{aligned}
    \widehat{𝑽} _ {\mathrm{cgmm}} & =\widetilde{𝑽} _ {\beta}-\widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widetilde{𝑽} _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} .  \qquad (13.21)\cr
    \widetilde{𝑽} _ {\beta} & =\left(\widehat{𝑸}^{\prime} \widetilde{\Omega}^{-1} \widehat{𝑸}\right)^{-1}
    \end{aligned}
$$

$$
    \begin{aligned}
    \widetilde{\Omega} & =\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \widetilde{e} _ {i}^{2}  \qquad (13.22)\cr
    \widetilde{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{cgmm}} .
    \end{aligned}
$$

The covariance matrix (13.18) can be estimated similarly, though using (13.10) to estimate $𝑽 _ {\beta}$. The covariance matrix estimator $\widetilde{\Omega}$ can also be replaced with a centered version.

A constrained iterated GMM estimator can be implemented by setting $𝑾=\widetilde{\Omega}^{-1}$ where $\widetilde{\Omega}$ is defined in (13.22) and then iterating until convergence. This is a natural estimator as it is the appropriate implementation of iterated GMM.

**Referenced equations:**

$$
    𝑽 _ {\mathrm{cgmm}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (13.20)
$$

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cgmm}} & =𝑽 _ {\beta}-\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}  \qquad (13.18)\cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} \cr
    & +\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
    \end{aligned}
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1}\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{\Omega} \widehat{𝑾} \widehat{𝑸}\right)\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1} \qquad (13.10)
$$

**Note (addendum).** Mathematical completion: Whenever $\widetilde{𝑽} _ {\beta} \gt 0$ ($\widetilde{\Omega} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸}) = k$) and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, writing $\widehat{𝑽} _ {\mathrm{cgmm}} = \widetilde{𝑽} _ {\beta}^{1/2}(𝑰 _ {k} - 𝑷 _ {\widetilde{𝑽} _ {\beta}^{1/2}𝑹})\widetilde{𝑽} _ {\beta}^{1/2}$ shows $\widehat{𝑽} _ {\mathrm{cgmm}} \ge 0$ is symmetric positive semidefinite of rank $k - q$ with $𝑹^{\prime}\widehat{𝑽} _ {\mathrm{cgmm}}𝑹 = 0$. Under `Assumption 12.2` and `Assumption 8.3` ($𝑹^{\prime}\beta = 𝒄$), $\widehat{\beta} _ {\mathrm{cgmm}} \xrightarrow{p} \beta$ (`Theorem 13.10`), so the residual bound of `Theorem 13.7` gives $\widetilde{\Omega} \xrightarrow{p} \Omega \gt 0$, $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $\widehat{𝑽} _ {\mathrm{cgmm}} \xrightarrow{p} 𝑽 _ {\mathrm{cgmm}}$ (and constrained iterated GMM shares the same `Theorem 13.10` limit). Under *fixed* constraint misspecification $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, however, $\widehat{\beta} _ {\mathrm{cgmm}}$ converges to a pseudo-true vector $\beta^{\ast} \ne \beta$, so $\widetilde{\Omega}$ in (13.22) converges to $𝔼[ZZ^{\prime}(e + X^{\prime}(\beta - \beta^{\ast}))^{2}] \ne \Omega$ (cf. `Result (8.13 asymptotic normality under fixed misspecification)`).

**Note.** Under a true linear constraint, both $\widehat{\Omega}$ and $\widetilde{\Omega}$ converge in probability to $\Omega$, so the constrained iterated GMM estimator shares the asymptotic distribution in Theorem 13.10. Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 448-466; manuscript p. 425.
