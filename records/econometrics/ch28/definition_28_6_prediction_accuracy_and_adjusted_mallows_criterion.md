[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.6 prediction accuracy and adjusted Mallows criterion)

**Depends on:** Definition (28.6 Mallows criterion)

**Statement.**
Mallows designed the criterion $C _ {p}$ as an unbiased estimator of the following measure of fit

$$
    R=𝔼\left[\sum _ {i=1}^{n}\left(\widehat{m} _ {i}-m _ {i}\right)^{2}\right] .
$$

This is the expected squared difference between the estimated and true regressions evaluated at the observations.

An alternative motivation for $R$ is in terms of prediction accuracy. Consider an independent set of observations $\widetilde{Y} _ {i}, i=1, \ldots, n$, which have the same regressors $X _ {i}$ as those in sample. Consider prediction of $\widetilde{Y} _ {i}$ given $X _ {i}$ and the fitted regression. The least squares predictor is $\widehat{m} _ {i}$. The sum of expected squared prediction errors is

$$
    \text { MSFE }=\sum _ {i=1}^{n} 𝔼\left[\left(\widetilde{Y} _ {i}-\widehat{m} _ {i}\right)^{2}\right] .
$$

The best possible (infeasible) value of this quantity is

$$
    \mathop{\mathrm{MSFE}}\nolimits _ {0}=\sum _ {i=1}^{n} 𝔼\left[\left(\widetilde{Y} _ {i}-m _ {i}\right)^{2}\right] .
$$

The difference is the **prediction accuracy** of the estimator:

$$
    \begin{aligned}
    {\mathop{\mathrm{MSFE}}\nolimits-\mathop{\mathrm{MSFE}}\nolimits _ {0}} & =\sum _ {i=1}^{n} 𝔼\left[\left(\widetilde{Y} _ {i}-\widehat{m} _ {i}\right)^{2}\right]-\sum _ {i=1}^{n} 𝔼\left[\left(\widetilde{Y} _ {i}-m _ {i}\right)^{2}\right] \cr
    & =𝔼\left[\sum _ {i=1}^{n}\left(\widehat{m} _ {i}-m _ {i}\right)^{2}\right] \cr
    & =R
    \end{aligned}
$$

which equals Mallows' measure of fit. Thus $R$ is a measure of prediction accuracy.

We stated that the Mallows criterion is an unbiased estimator of $R$. More accurately, the adjusted criterion $C _ {p}^{\ast}=C _ {p}-𝒆^{\prime} 𝒆$ is unbiased for $R$. When comparing models $C _ {p}$ and $C _ {p}^{\ast}$ are equivalent so this substitution has no consequence for model selection.

**Referenced equations:**

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

**Note (addendum).** Mathematical completion: For the omitted cross-term step in $\mathrm{MSFE} - \mathrm{MSFE} _ {0} = R$, assume $𝔼[\Vert\widehat{𝒎} - 𝒎\Vert^{2}] \lt \infty$ and let $\widetilde{𝒀} = 𝒎 + \widetilde{𝒆}$ be conditionally independent of $𝒀$ given $𝑿$ with $𝔼[\widetilde{𝒆} \mid 𝑿] = 0$ and $𝔼[\Vert\widetilde{𝒆}\Vert^{2}] \lt \infty$ (homoskedasticity is not needed for this decomposition). Expanding $(\widetilde{Y} _ {i} - \widehat{m} _ {i})^{2} - (\widetilde{Y} _ {i} - m _ {i})^{2} = (\widehat{m} _ {i} - m _ {i})^{2} - 2\widetilde{e} _ {i}(\widehat{m} _ {i} - m _ {i})$ and conditioning on $𝑿$, conditional independence $\widetilde{e} _ {i} \perp \widehat{m} _ {i} \mid 𝑿$ gives $𝔼[\widetilde{e} _ {i}(\widehat{m} _ {i} - m _ {i}) \mid 𝑿] = 𝔼[\widetilde{e} _ {i} \mid 𝑿]𝔼[\widehat{m} _ {i} - m _ {i} \mid 𝑿] = 0$, and taking unconditional expectations yields $\mathrm{MSFE} - \mathrm{MSFE} _ {0} = 𝔼[\sum _ {i=1}^{n}(\widehat{m} _ {i} - m _ {i})^{2}] = R$. Note that Section 28.6 writes $R$ unconditionally here, whereas the proof of `Theorem 28.5` defines $R$ conditionally given $𝑿$; the law of iterated expectations $𝔼[C _ {p}^{\ast}] = 𝔼[𝔼[C _ {p}^{\ast} \mid 𝑿]]$ links the two immediately.

**Note.** Defines in-sample regression fit $R$, out-of-sample $\mathrm{MSFE}$ and $\mathrm{MSFE} _ 0$, prediction accuracy $\mathrm{MSFE}-\mathrm{MSFE} _ 0=R$, and the adjusted Mallows criterion $C _ p^\ast=C _ p-𝒆'𝒆$. Section 28.6 Mallows Criterion. Source passage: Ch_28/Ch_28.md, lines 296-328; manuscript p. 876-877.
