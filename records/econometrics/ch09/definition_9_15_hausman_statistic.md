[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.15 Hausman statistic)

**Depends on:** Definition (9.12 minimum distance statistic)

**Statement.**
Hausman (1978) introduced a general idea about how to test a hypothesis $ℍ _ {0}$. If you have two estimators, one which is efficient under $ℍ _ {0}$ but inconsistent under $ℍ _ {1}$, and another which is consistent under $ℍ _ {1}$, then construct a test as a quadratic form in the differences of the estimators. In the case of testing a hypothesis $ℍ _ {0}: r(\beta)=\theta _ {0}$ let $\widehat{\beta} _ {\text {ols }}$ denote the unconstrained least squares estimator and let $\widetilde{\beta} _ {\text {emd }}$ denote the efficient minimum distance estimator which imposes $r(\beta)=\theta _ {0}$. Both estimators are consistent under $ℍ _ {0}$ but $\widetilde{\beta} _ {\text {emd }}$ is asymptotically efficient. Under $ℍ _ {1}, \widehat{\beta} _ {\text {ols }}$ is consistent for $\beta$ but $\widetilde{\beta} _ {\text {emd }}$ is inconsistent. The difference has the asymptotic distribution

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}\right) .
$$

Let $𝑨^{-}$ denote the Moore-Penrose generalized inverse. The Hausman statistic for $ℍ _ {0}$ is

$$
    \begin{aligned}
    H & =\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{\mathop{\mathrm{avar}}\nolimits}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{-}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) \cr
    & =n\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime}\left(\widehat{𝑽} _ {\beta} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}\right)^{-}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right).
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Under `Assumption 7.2`, `Assumption 7.3` ($r \in C^{1}$ near $\beta _ {0}$), $𝑽 _ {\beta} \gt 0$, and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0}$, (8.54) gives $\sqrt{n}(\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0}) = (𝑰 _ {k} - 𝑷)Z _ {\beta} + o _ {p}(1)$ and $\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = 𝑷Z _ {\beta} + o _ {p}(1)$ where $Z _ {\beta} \sim \mathrm{N}(𝟎, 𝑽 _ {\beta})$ and $𝑷 := 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}$; because $(𝑰 _ {k} - 𝑷)𝑽 _ {\beta}𝑷^{\prime} = 𝟎$, the efficient estimator $\widetilde{\beta} _ {\mathrm{emd}}$ and the discrepancy $\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}$ are asymptotically uncorrelated, yielding Hausman's variance-difference identity $\mathop{\mathrm{avar}}\nolimits(\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}})) = 𝑽 _ {\beta} - 𝑽 _ {\beta}^{\ast} = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$ (`Result (8.11 asymptotic Hausman Equality)`; Hausman (1978, Lemma 2.1)). Whenever $q \lt k$, this $k \times k$ covariance matrix has rank $q \lt k$ and is singular, necessitating a generalized inverse $𝑨^{-}$.

**Note.** Section 9.15 Hausman Tests. Source passage: Ch_09/Ch_09.md, lines 494-507; manuscript p. 235.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827)
