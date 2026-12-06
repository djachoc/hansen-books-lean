[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.6 ridge covariance matrix estimators)

**Depends on:** Definition (29.5 ridge regression estimator), Definition (29.5 cross-validation ridge estimator)

**Statement.**
Given (29.9) it is straightforward to construct estimators of $V _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]$. I suggest the HC3 analog

$$
    \widetilde{V} _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widetilde{e} _ {i}(\lambda)^{2}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.10)
$$

where $\widetilde{e} _ {i}(\lambda)$ are the ridge regression prediction errors (29.6). Alternatively, the ridge regression residuals $\widehat{e} _ {i}(\lambda)$ can be used but it is unclear how to make an appropriate degree-of-freedom correction. Under clustering or serial dependence the central component of $\widetilde{V} _ {\widehat{\beta}}$ can be modified as usual. If the regressors are highly sparse (as in a sparse dummy variable regression) it may be prudent to use the homoskedastic estimator

$$
    \widetilde{V} _ {\widehat{\beta}}^{0}=\widetilde{\sigma}^{2}(\lambda)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}
$$

with $\widetilde{\sigma}^{2}(\lambda)=n^{-1} \sum _ {i=1}^{n} \widetilde{e} _ {i}(\lambda)^{2}$.

**Referenced equations:**

$$
    \widetilde{e} _ {i}(\lambda)=\left(1-X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1} X _ {i}\right)^{-1} \widehat{e} _ {i}(\lambda) \qquad (29.6)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.9)
$$

**Note (addendum).** Mathematical completion: For any fixed ${\lambda \gt 0}$, $h _ {ii}(\lambda) = X _ {i}^{\prime}(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}X _ {i} \in [0, 1)$ for all $i = 1, \dots, n$ (`Theorem 29.1`, even when $p \gt n$, avoiding the $h _ {i i} = 1$ singularity that can afflict OLS HC3), so $\widetilde{e} _ {i}(\lambda)$ is always finite and both $\widetilde{V} _ {\widehat{\beta}}$ and $\widetilde{V} _ {\widehat{\beta}}^{0}$ are symmetric positive semidefinite (${\ge 0}$) in finite samples. Regarding the subsequent undersmoothing remark: writing $\widehat{\beta} _ {\mathrm{ridge}} - \beta = (\widehat{\beta} _ {\mathrm{ridge}} - \beta^{\ast}) + \mathop{\mathrm{bias}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿]$ with $\beta^{\ast} = (𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}𝑿^{\prime}𝑿\beta$, for fixed $p$ and $n^{-1}𝑿^{\prime}𝑿 \xrightarrow{p} 𝑸 \gt 0$, $\sqrt{n}\thinspace\mathop{\mathrm{bias}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿] = -(\lambda/\sqrt{n})(n^{-1}𝑿^{\prime}𝑿 + (\lambda/n)𝑰 _ {p})^{-1}\beta = o _ {p}(1)$ iff $\lambda = o(\sqrt{n})$, under which $(\widetilde{V} _ {\widehat{\beta}})^{-1/2}(\widehat{\beta} _ {\mathrm{ridge}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {p})$.

**Note.** Section 29.6 Statistical Properties of Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 282-294; manuscript p. 929.
