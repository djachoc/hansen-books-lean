[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.2 CLS residuals)

**Depends on:** Definition (8.2 constrained least squares)

**Statement.**
The CLS residuals are $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {\text {cls }}$ and are written in vector notation as $\widetilde{𝒆}$.

**Note (addendum).** Mathematical completion: In stacked vector form $\widetilde{𝒆} = 𝒀 - 𝑿\widetilde{\beta} _ {\mathrm{cls}} = \widehat{𝒆} + 𝑿(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}}) \in ℝ^{n}$. Unlike the unrestricted OLS residuals $\widehat{𝒆}$ (which satisfy $𝑿^{\prime}\widehat{𝒆} = 0$), (8.6) implies $𝑿^{\prime}\widetilde{𝒆} = 𝑹\widetilde{\lambda} _ {\mathrm{cls}} = 𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - 𝒄)$, which is generally nonzero unless $𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} = 𝒄$; instead, orthogonality holds along constraint-null directions $𝒗 \in \ker(𝑹^{\prime})$, where $𝒗^{\prime}𝑿^{\prime}\widetilde{𝒆} = 0$ (in particular, $\sum _ {i=1}^{n}\widetilde{e} _ {i} = 0$ holds whenever $𝑿$ contains an unconstrained intercept whose coordinate unit vector $e _ {j}$ satisfies $𝑹^{\prime}e _ {j} = 0$, whereas restricting the intercept generally leaves $\sum _ {i=1}^{n}\widetilde{e} _ {i} \ne 0$).

**Note.** Section 8.2 uses observation i of the outcome and regressor vector and writes the stacked residuals as a column vector. Section 8.2 Constrained Least Squares. Source passage: Ch_08/Ch_08.md, lines 119-119; manuscript p. 198.
