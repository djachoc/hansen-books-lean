[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.4 finite-sample Hausman Equality)

**Depends on:** Theorem 8.1, Theorem 8.2, Theorem 8.3

**Regime.** Homoskedastic linear regression with the correct linear restriction, conditional on the design.

**Delivers.** The conditional variance of OLS minus CLS equals the difference of their conditional variances, a positive semidefinite matrix.

**Statement.**
A second corollary is

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right] & =\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿\right]-\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right]  \qquad (8.18)\cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} .
    \end{aligned}
$$

This also shows that the difference between the CLS and OLS variances matrices equals

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ols }} \mid 𝑿\right]-\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {cls }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} \geq 0
$$

the final equality meaning positive semi-definite. It follows that $\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ols }} \mid 𝑿\right] \geq \mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {cls }} \mid 𝑿\right]$ in the positive definite sense, and thus CLS is more efficient than OLS. Both estimators are unbiased (in the linear regression model) and CLS has a lower covariance matrix (in the linear homoskedastic regression model).

The relationship (8.18) is rather interesting and will appear again. The expression says that the variance of the difference between the estimators is equal to the difference between the variances. This is rather special. It occurs generically when we are comparing an efficient and an inefficient estimator. We call (8.18) the **Hausman Equality** as it was first pointed out in econometrics by Hausman (1978).

**Proof.**
An interesting relationship is that in the homoskedastic regression model

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{cls}}, \widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right) & =𝔼\left[\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{cls}}\right)\left(\widetilde{\beta} _ {\mathrm{cls}}-\beta\right)^{\prime} \mid 𝑿\right] \cr
    & =𝔼\left[𝑨 𝑿^{\prime} 𝒆 𝒆^{\prime}\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}-𝑿 𝑨\right) \mid 𝑿\right] \cr
    & =𝑨 𝑿^{\prime}\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}-𝑿 𝑨\right) \sigma^{2}=0 .
    \end{aligned}
$$

This means that $\widehat{\beta} _ {\text {ols }}-\widetilde{\beta} _ {\text {cls }}$ and $\widetilde{\beta} _ {\text {cls }}$ are conditionally uncorrelated and hence independent. A corollary is

$$
    \mathop{\mathrm{cov}}\nolimits\left(\widehat{\beta} _ {\text {ols }}, \widetilde{\beta} _ {\text {cls }} \mid 𝑿\right)=\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {cls }} \mid 𝑿\right] .
$$

**Note (printed slip).** The sentence after the second display calls its closing relation an “equality”; it is the inequality “≥ 0”, in the positive semi-definite sense.

**Note (addendum).** The text concludes “conditionally uncorrelated and hence independent” from a zero conditional covariance. That step holds under joint conditional normality (the normal regression model of Theorem 8.5), not under homoskedasticity alone.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝑹^{\prime}\beta = 𝒄$, $𝔼[𝒆 \mid 𝑿] = 0$, and conditional homoskedasticity $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$. From $\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}} = 𝑨𝑿^{\prime}𝒆$ and $𝑨(𝑿^{\prime}𝑿)((𝑿^{\prime}𝑿)^{-1} - 𝑨) = 𝑨 - 𝑨 = 0$, we have $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}}, \widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿) = 0$; decomposing $\widehat{\beta} _ {\mathrm{ols}} = \widetilde{\beta} _ {\mathrm{cls}} + (\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}})$ then gives $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] + \mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿]$, proving (8.18) (cf. Hausman (1978, Lemma 2.1), the asymptotic zero-covariance result for an asymptotically efficient estimator; the finite-sample identity needs only the algebra above). Since $𝑪 := 𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹 \gt 0$ has inverse $𝑪^{-1} \gt 0$, $\sigma^{2}𝑨 = \sigma^{2}(𝑿^{\prime}𝑿)^{-1}𝑹𝑪^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1} \ge 0$ in the Loewner partial order (Horn and Johnson (2012, Observation 7.1.8); positive semidefinite of rank $q$, strictly positive definite iff $q = k$). Under conditional heteroskedasticity $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝑫 \ne \sigma^{2}𝑰 _ {n}$, $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}}, \widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿) = 𝑨𝑿^{\prime}𝑫𝑿((𝑿^{\prime}𝑿)^{-1} - 𝑨)$ need not vanish and $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿]$ can exceed $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿]$ (`Result (8.9 variance reversal under heteroskedasticity)`). Under misspecification $𝑹^{\prime}\beta - 𝒄 = \delta \ne 0$ with homoskedastic $\sigma^{2} \gt 0$, $\widetilde{\beta} _ {\mathrm{cls}}$ has conditional bias $𝒃 = -(𝑿^{\prime}𝑿)^{-1}𝑹𝑪^{-1}\delta$ and MSE matrix $\mathop{\mathrm{MSE}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] + 𝒃𝒃^{\prime}$, so $\mathop{\mathrm{MSE}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿] - \mathop{\mathrm{MSE}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = (𝑿^{\prime}𝑿)^{-1}𝑹𝑪^{-1/2}(\sigma^{2}𝑰 _ {q} - 𝑪^{-1/2}\delta\delta^{\prime}𝑪^{-1/2})𝑪^{-1/2}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1} \ge 0$ holds in the Loewner order if and only if $\sigma^{-2}\delta^{\prime}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}\delta \le 1$ (Toro-Vizcarrondo and Wallace (1968, Theorem 1)).

**Note.** Section 8.4 evaluates the conditional covariance of the OLS–CLS difference with CLS and obtains the covariance identity immediately before giving (8.18). The matrices P and A and the conditional residual representation used in the argument are defined in Theorem 8.1. Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 313-330; proof lines 297-311; manuscript p. 202.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Toro-Vizcarrondo, Carlos and T. D. Wallace (1968): “A test of the mean square error criterion for restrictions in linear regression,” *Journal of the American Statistical Association*, 63, 558-572. · [DOI 10.1080/01621459.1968.11009275](https://doi.org/10.1080/01621459.1968.11009275)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1105-L1184)
