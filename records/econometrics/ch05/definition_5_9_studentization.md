[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.9 studentization)

**Depends on:** Definition (5.9 t-ratio)

**Statement.**
The trick behind this result is scaling the centered coefficient by its standard error, and recognizing that each depends on the unknown $\sigma$ only through scale. Thus the ratio of the two does not depend on $\sigma$. This trick (scaling to eliminate dependence on unknowns) is known as **studentization**.

**Note (addendum).** Mathematical completion: Writing $𝒆 = \sigma\boldsymbol{\varepsilon}$ with $\boldsymbol{\varepsilon} \mid 𝑿 \sim \mathrm{N}(𝟎, 𝑰 _ {n})$ shows that $\widehat{\beta} _ {j} - \beta _ {j} = \sigma[(𝑿'𝑿)^{-1}𝑿'\boldsymbol{\varepsilon}] _ {j}$ and $s(\widehat{\beta} _ {j}) = \sigma\sqrt{(n - k)^{-1}\boldsymbol{\varepsilon}'𝑴\boldsymbol{\varepsilon}[(𝑿'𝑿)^{-1}] _ {jj}}$ are both positive-homogeneous of degree ${1}$ in ${\sigma \gt 0}$, eliminating $\sigma$ *algebraically* on every sample, whereas dependence on $𝑿$ is eliminated *distributionally* because conditional on $𝑿$ the numerator and denominator normalize to independent $\mathrm{N}(0, 1)$ and $\sqrt{\chi _ {n-k}^{2}/(n - k)}$ laws. By contrast, studentizing with heteroskedasticity-robust standard errors ($\mathrm{HC0}\text{–}\mathrm{HC3}$) still cancels $\sigma$ algebraically under homoskedasticity, but leaves a quadratic form in $𝑴\boldsymbol{\varepsilon}$ whose conditional eigenvalue weights depend on $𝑿$, so finite-sample pivotality fails.

**Note.** Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 421-421; manuscript p. 147.
