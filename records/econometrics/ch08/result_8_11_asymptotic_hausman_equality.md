[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.11 asymptotic Hausman Equality)

**Depends on:** Definition (8.8 efficient minimum distance estimator), Theorem 8.9

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, valid full-rank restrictions and efficient inverse covariance weight, inherited: Theorem 8.9

**Delivers.** The asymptotic variance of OLS minus EMD equals the difference of their asymptotic variances.

**Statement.**
It follows that the asymptotic variances of the estimators satisfy the relationship

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {\text {ols }}-\widetilde{\beta} _ {\text {emd }}\right]=\mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {\text {ols }}\right]-\mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {\text {emd }}\right] . \qquad (8.37)
$$

We call (8.37) the **Hausman Equality**: the asymptotic variance of the difference between an efficient and another estimator is the difference in the asymptotic variances.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.**
Form (8.25) we have

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) & =\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1} \sqrt{n}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) \cr
    & \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires `Assumption 7.2`, `Assumption 8.1`, strict positive definiteness ${\Omega \gt 0}$ (so $𝑽 _ {\beta} \gt 0$ and $𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$), and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$. On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace 𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹 \gt 0\rbrace$ (probability ${1} - o(1){}$), substituting $𝒄 = 𝑹^{\prime}\beta$ into (8.25) gives $\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = \widehat{𝑷} _ {\mathrm{emd}}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta)$ where $\widehat{𝑷} _ {\mathrm{emd}} := \widehat{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}𝑹^{\prime} \xrightarrow{p} 𝑷 _ {\mathrm{emd}} := 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}$ (`Theorem 6.6`). Stacking $(\sqrt{n}(\widetilde{\beta} _ {\mathrm{emd}} - \beta),\thinspace \sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}})) = ((𝑰 _ {k} - \widehat{𝑷} _ {\mathrm{emd}})\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta),\thinspace \widehat{𝑷} _ {\mathrm{emd}}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta))$ shows via `Theorem 7.3`, `Theorem 6.7`, and `Theorem 5.2` that the pair converges *jointly* in distribution to $((𝑰 _ {k} - 𝑷 _ {\mathrm{emd}})Z,\thinspace 𝑷 _ {\mathrm{emd}}Z)$ ($Z \sim \mathrm{N}(0, 𝑽 _ {\beta}){}$), whose asymptotic cross-covariance $(𝑰 _ {k} - 𝑷 _ {\mathrm{emd}})𝑽 _ {\beta}𝑷 _ {\mathrm{emd}}^{\prime} = 0$ vanishes (asymptotic independence by item 2 of `Theorem 5.3`; Hausman (1978, Lemma 2.1); Newey and McFadden (1994, Section 9.2)), giving $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}] = 𝑷 _ {\mathrm{emd}}𝑽 _ {\beta}𝑷 _ {\mathrm{emd}}^{\prime} = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} = 𝑽 _ {\beta} - 𝑽 _ {\beta,\mathrm{emd}}$ in (8.37). By contrast, for an inefficient weight, i.e. $𝑽 _ {\beta}(𝑾) \ne 𝑽 _ {\beta,\mathrm{emd}}$, equivalently $\mathop{\mathrm{col}}\nolimits(𝑾^{-1}𝑹) \ne \mathop{\mathrm{col}}\nolimits(𝑽 _ {\beta}𝑹)$ (such as CLS under heteroskedasticity, but not $𝑾 = 2𝑽 _ {\beta}^{-1}$, which gives the same estimator), $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{md}}] \ne \mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {\mathrm{ols}}] - \mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {\mathrm{md}}]$, and the right-hand difference need not even be positive semidefinite.

**Note.** Section 8.11 obtains the limit distribution of the scaled OLS–EMD difference directly from the EMD formula. Section 8.11 Hausman Equality. Source passage: Ch_08/Ch_08.md, lines 644-650; proof lines 635-642; manuscript p. 208.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1651-L1836)
