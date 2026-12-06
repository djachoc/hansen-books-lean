[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.26 homoskedastic Wald and F statistics for generated regressors)

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator)

**Statement.**
In the special case that $\widehat{𝑨}=𝑨(𝑿, 𝒁)$ and $v \mid X, Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$ there is a finite sample version of the previous result. Let $W^{0}$ be the Wald statistic constructed with a homoskedastic covariance matrix estimator, and let

$$
    F=W / q \qquad (12.53)
$$

be the the $F$ statistic, where $q=\mathop{\mathrm{dim}}\nolimits\left(\beta _ {2}\right)$.

**Note (printed slip).** Equation (12.53) prints $F = W/q$ using the heteroskedasticity-robust Wald statistic $W$ rather than $F = W^0/q$ using the homoskedastic Wald statistic $W^0$ introduced in the preceding clause.

**Note (addendum).** Mathematical completion: To align with the exact finite-sample $F _ {q, n - k}$ distribution in `Theorem 12.10`, the homoskedastic covariance estimator underlying $W^{0}$ and $F = W^{0}/q$ must use the degrees-of-freedom-adjusted residual variance $s^{2} := (n - k)^{-1}\sum _ {i=1}^{n}\widehat{v} _ {i}^{2}$ (requiring $n \gt k$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑾}) = k$), i.e., $\widehat{𝑽} _ {\beta}^{0} := (n^{-1}\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}s^{2}$, $W^{0} := n\widehat{\beta} _ {2}^{\prime}([\widehat{𝑽} _ {\beta}^{0}] _ {22})^{-1}\widehat{\beta} _ {2} = \widehat{\beta} _ {2}^{\prime}([(\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}] _ {22})^{-1}\widehat{\beta} _ {2}/s^{2}$, and $F = W^{0}/q$. Also, in the conditioning notation $v \mid X, Z \sim \mathrm{N}(0, \sigma^{2})$, $𝑿$ denotes the auxiliary first-stage sample matrix used to construct $\widehat{𝑨} = 𝑨(𝑿, 𝒁)$, and the exact finite-sample assumption is joint conditional normality across all $n$ observations: $𝒗 \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$ with $\sigma^{2} \gt 0$ (`Section 5.3`).

**Note.** Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1635-1641; manuscript p. 366.
