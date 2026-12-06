[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.23 restricted James-Stein shrinkage estimator)

**Depends on:** Definition (28.22 positive-part James-Stein estimator)

**Statement.**
Let $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ be the original estimator, for example a set of regression coefficient estimates. The normality assumption is used for the exact theory but can be justified based on an asymtotic approximation as well. The researcher considers a set of $q\gt2$ linear restrictions which can be written as $𝑹^{\prime} \theta=𝒓$ where $𝑹$ is $K \times q$ and $𝒓$ is $q \times 1$. A minimum distance estimator for $\theta$ is

$$
    \widehat{\theta} _ {𝑹}=\widehat{\theta}-𝑽 𝑹\left(𝑹^{\prime} 𝑽 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\theta}-𝒓\right) .
$$

The James-Stein estimator with positive-part trimming is

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{q-2}{\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right)^{\prime} 𝑽^{-1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right)}\right) _ {1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) .
$$

The function $(a) _ {1}=\min [a, 1]$ bounds the shrinkage weight below one.

In practice the covariance matrix $𝑽$ is unknown so it is replaced by an estimator $\widehat{𝑽}$. Thus the feasible version of the estimators equal

$$
    \widehat{\theta} _ {𝑹}=\widehat{\theta}-\widehat{𝑽} 𝑹\left(𝑹^{\prime} \widehat{𝑽} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\theta}-𝒓\right)
$$

and

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{q-2}{J}\right) _ {1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) \qquad (28.27)
$$

where

$$
    J=\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) .
$$

In linear regression we have some very convenient simplifications available. In general, $\widehat{𝑽}$ can be a heteroskedastic-robust or cluster-robust covariance matrix estimator. However, if the dimension $K$ of the unrestricted estimator is quite large or has sparse dummy variables then these covariance matrix estimators are ill-behaved and it may be better to use a classical covariance matrix estimator to perform the shrinkage. If this is done then $\widehat{𝑽}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2}, \widehat{\theta} _ {𝑹}$ is the constrained least squares estimator (in most applications the least squares estimator of the short regression) and $J$ is a conventional (homoskedastic) Wald statistic for a test of the restrictions. We can write the latter in F statistic form

$$
    J=\frac{n\left(\widehat{\sigma} _ {R}^{2}-\widehat{\sigma}^{2}\right)}{s^{2}} \qquad (28.28)
$$

where $\widehat{\sigma} _ {R}^{2}$ and $\widehat{\sigma}^{2}$ are the least squares error variance estimators from the restricted and unrestricted models. The shrinkage weight $((q-2) / J) _ {1}$ can be easily calculated from standard regression output.

**Note (addendum).** Mathematical completion: Well-posedness requires $𝑽 \gt 0$ (and $\widehat{𝑽} \gt 0$ in the feasible version) together with full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($2 \lt q \le K$), ensuring $𝑹^{\prime}𝑽𝑹 \gt 0$ and $𝑹^{\prime}\widehat{𝑽}𝑹 \gt 0$ are invertible (`Definition (8.8 efficient minimum distance estimator)`), with convention $((q - 2)/J) _ {1} := 1$ at $J = 0$ so $\widetilde{\theta}^{+} = \widehat{\theta} _ {𝑹}$ continuously on $\lbrace 𝑹^{\prime}\widehat{\theta} = 𝒓\rbrace$. Substituting $\widehat{\theta} - \widehat{\theta} _ {𝑹} = \widehat{𝑽}𝑹(𝑹^{\prime}\widehat{𝑽}𝑹)^{-1}(𝑹^{\prime}\widehat{\theta} - 𝒓)$ into $J = (\widehat{\theta} - \widehat{\theta} _ {𝑹})^{\prime}\widehat{𝑽}^{-1}(\widehat{\theta} - \widehat{\theta} _ {𝑹})$ simplifies $J$ directly to the Wald statistic $(𝑹^{\prime}\widehat{\theta} - 𝒓)^{\prime}(𝑹^{\prime}\widehat{𝑽}𝑹)^{-1}(𝑹^{\prime}\widehat{\theta} - 𝒓)$ (`Definition (9.9 Wald statistic)`). In linear regression with $\mathop{\mathrm{rank}}\nolimits(𝑿) = K \lt n$, $s^{2} \gt 0$, and $\widehat{𝑽} = s^{2}(𝑿^{\prime}𝑿)^{-1}$, $\widehat{\theta} _ {𝑹}$ is the constrained least squares estimator $\widetilde{\beta} _ {\mathrm{cls}}$, and least squares orthogonality $𝑿^{\prime}(𝒀 - 𝑿\widehat{\theta}) = 0$ (`Theorem 8.1`) gives $n(\widehat{\sigma} _ {R}^{2} - \widehat{\sigma}^{2}) = \Vert 𝒀 - 𝑿\widehat{\theta} _ {𝑹}\Vert^{2} - \Vert 𝒀 - 𝑿\widehat{\theta}\Vert^{2} = (\widehat{\theta} - \widehat{\theta} _ {𝑹})^{\prime}(𝑿^{\prime}𝑿)(\widehat{\theta} - \widehat{\theta} _ {𝑹}) = s^{2}J$, verifying (28.28).

**Note.** Defines the linear-restriction minimum distance estimator $\widehat{\theta} _ {𝑹}$ for $𝑹'\theta=𝒓$ ($q$ restrictions), the positive-part James-Stein estimator $\widetilde{\theta}^+$ shrinking $\widehat{\theta}$ towards $\widehat{\theta} _ {𝑹}$ ($\text{known-}𝑽$ and feasible $J$-statistic forms (28.27)), and the homoskedastic regression $J$-statistic formula (28.28). Section 28.23 Shrinkage Towards Restrictions. Source passage: Ch_28/Ch_28.md, lines 1102-1114, 1124-1140, 1146-1152; manuscript p. 899-900.
