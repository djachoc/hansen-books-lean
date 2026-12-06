[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.13 moment estimator of error variance)

**Depends on:** Definition (3.3 moment estimator), Definition (3.8 fitted value and residual)

**Statement.**
The error variance $\sigma^{2}=𝔼\left[e^{2}\right]$ is a moment, so a natural estimator is a moment estimator. If $e _ {i}$ were observed we would estimate $\sigma^{2}$ by

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2} . \qquad (3.25)
$$

However, this is infeasible as $e _ {i}$ is not observed. In this case it is common to take a two-step approach to estimation. The residuals $\widehat{e} _ {i}$ are calculated in the first step, and then we substitute $\widehat{e} _ {i}$ for $e _ {i}$ in expression (3.25) to obtain the feasible estimator

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (3.26)
$$

In matrix notation, we can write (3.25) and (3.26) as $\widetilde{\sigma}^{2}=n^{-1} 𝒆^{\prime} 𝒆$ and

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆} . \qquad (3.27)
$$

**Note (addendum).** Mathematical completion: Requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ for $\widehat{\beta}$ as written (though $\widehat{𝒆} = (𝑰 _ {n} - 𝑿𝑿^{-})𝒀$ and $\widehat{\sigma}^{2} = n^{-1}\Vert\widehat{𝒆}\Vert _ {2}^{2} \ge 0$ are uniquely defined for any rank). Note that at the saturated boundary $n = k$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = n$, $𝑴 = 𝟎 _ {n \times n}$ forces $\widehat{𝒆} = 𝟎 _ {n}$ and $\widehat{\sigma}^{2} = 0$ identically regardless of $𝒀$, so degrees-of-freedom bias correction $s^{2} = (n - k)^{-1}\widehat{𝒆}^{\prime}\widehat{𝒆}$ (`Definition (4.11 bias-corrected error variance estimator)`) strictly requires $n \gt k$.

**Note.** Section 3.13 Estimation of Error Variance. Source passage: Ch_03/Ch_03.md, lines 675-691; manuscript p. 75.
