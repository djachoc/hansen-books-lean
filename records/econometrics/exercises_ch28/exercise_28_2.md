[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.2

**Depends on:** Definition (28.6 Mallows criterion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.2** Find the Mallows criterion for the weighted least squares estimator of a linear regression $Y _ {i}=X _ {i}^{\prime} \beta+e _ {i}$ with weights $\omega _ {i}$ (assume conditional homoskedasticity).

**Referenced equations:**

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the weights $\omega _ {1}, \dots, \omega _ {n} \gt 0$ are $\sigma(𝑿)$-measurable (depending on $𝑿$ only), the weighted Gram matrix satisfies $\sum _ {i=1}^{n}\omega _ {i}X _ {i}X _ {i}^{\prime} \gt 0$ ($K \le n$, where $X _ {i} \in ℝ^{K}$) so the WLS estimator and its linear smoother matrix $𝑨$ are uniquely defined (specifying whether $\omega _ {i}$ enters the objective as $\sum _ {i=1}^{n}\omega _ {i}(Y _ {i} - X _ {i}^{\prime}\beta)^{2}$ or via rescaled observations $(\omega _ {i}Y _ {i}, \omega _ {i}X _ {i})$ as in Section 7.15), and the errors satisfy $𝔼[𝒆 \mid 𝑿] = 0$ and $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ with an unbiased (or given) variance estimator $\widetilde{\sigma}^{2}$.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1934-1934; manuscript p. 920.
