[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.16 restricted-residual Wald statistic)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.16 score statistic)

**Statement.**
More generally, score and score-like statistics can be constructed from first-order conditions evaluated at restricted parameter estimates. Also, when test statistics are constructed using covariance matrix estimators which are calculated using restricted parameter estimates (e.g. restricted residuals) then these are often described as score tests.

An example of the latter is the Wald-type statistic

$$
    W=\left(r(\widehat{\beta})-\theta _ {0}\right)^{\prime}\left(\widehat{𝑹}^{\prime} \widetilde{𝑽} _ {\widehat{\beta}} \widehat{𝑹}\right)^{-1}\left(r(\widehat{\beta})-\theta _ {0}\right)
$$

where the covariance matrix estimate $\widetilde{𝑽} _ {\widehat{\beta}}$ is calculated using the restricted residuals $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}$. This may be a good choice when $\beta$ and $\theta$ are high-dimensional as in this context there may be worry that the estimator $\widehat{𝑽} _ {\widehat{\beta}}$ is imprecise.

**Note (addendum).** Mathematical completion (proof of null $\chi _ {q}^{2}$ validity and fixed-alternative consistency): Let $\widetilde{\beta}$ be a restricted estimator satisfying $\widetilde{\beta} \xrightarrow{p} \beta _ {0}$ under $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0}$ (e.g. $\widetilde{\beta} _ {\mathrm{cls}}$ or $\widetilde{\beta} _ {\mathrm{emd}}$ under `Assumption 7.2`, `Assumption 7.3` with $r \in C^{1}$ near $\beta _ {0}$, and `Assumption 7.4`), and let $\widetilde{𝑽} _ {\widehat{\beta}} = n^{-1}\widetilde{𝑽} _ {\beta}$ with $\widetilde{𝑽} _ {\beta} := \widehat{𝑸} _ {XX}^{-1}(n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widetilde{e} _ {i}^{2})\widehat{𝑸} _ {XX}^{-1}$. Writing $\widetilde{e} _ {i} = e _ {i} - X _ {i}^{\prime}(\widetilde{\beta} - \beta _ {0})$, Hölder's inequality (`Result (Hölder's Inequality B.31)`) and `Theorem 6.1` give $\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\vert\widetilde{e} _ {i}^{2} - e _ {i}^{2}\vert \le 2(\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{3}\vert e _ {i}\vert)\Vert\widetilde{\beta} - \beta _ {0}\Vert + (\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{4})\Vert\widetilde{\beta} - \beta _ {0}\Vert^{2} \xrightarrow{p} 0$, so $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ under $ℍ _ {0}$ (and likewise under Pitman local alternatives $\beta _ {n} = \beta _ {0} + n^{-1/2}d$), implying $W _ {\mathrm{res}} = W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$. Under a *fixed* alternative $\beta _ {1} \notin B _ {0}$ where $\widetilde{\beta} \xrightarrow{p} \beta^{\ast} \in B _ {0}$ (`Result (8.13 probability limit under a misspecified restriction)`), $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}^{\ast} := 𝑸 _ {XX}^{-1}𝔼[XX^{\prime}(e + X^{\prime}(\beta _ {1} - \beta^{\ast}))^{2}]𝑸 _ {XX}^{-1} \ge 𝑽 _ {\beta}$, so provided $\widehat{𝑹}^{\prime}𝑽 _ {\beta}^{\ast}\widehat{𝑹}$ has positive definite limit $𝑹(\beta _ {1})^{\prime}𝑽 _ {\beta}^{\ast}𝑹(\beta _ {1}) \gt 0$, $W _ {\mathrm{res}}/n \xrightarrow{p} (r(\beta _ {1}) - \theta _ {0})^{\prime}[𝑹(\beta _ {1})^{\prime}𝑽 _ {\beta}^{\ast}𝑹(\beta _ {1})]^{-1}(r(\beta _ {1}) - \theta _ {0}) \gt 0$ remains consistent against fixed alternatives (though with smaller non-local slope than $W$ because $𝑽 _ {\beta}^{\ast} \ge 𝑽 _ {\beta}$).

**Note.** Section 9.16 Score Tests. Source passage: Ch_09/Ch_09.md, lines 606-614; manuscript p. 237.
