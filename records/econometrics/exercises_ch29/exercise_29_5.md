[Econometrics: records](../README.md) / [`exercises_ch29`](README.md)

### Exercise 29.5

**Depends on:** Definition (29.5 ridge regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.5** Which estimator produces a higher regression $R^{2}$, least squares or ridge regression?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\lambda \gt 0}$, non-constant outcomes $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$, and define regression $R^{2}$ via the residual sum of squares formula $R^{2} = 1 - \sum _ {i=1}^{n}\widehat{e} _ {i}^{2}/\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$ (since for penalized ridge regression, fitted values and residuals are generally not orthogonal and residuals need not sum to zero, so the explained-sum-of-squares ratio $\sum _ {i=1}^{n}(\widehat{Y} _ {i} - \bar{Y})^{2}/\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$ is not equivalent); also distinguish weak dominance ($\ge$) from strict dominance ($\gt$, which additionally requires $𝑿^{\prime}𝒀 \ne 𝟎$, or non-zero centered cross-product when an unpenalized intercept is included).

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1261-1261; manuscript p. 956.
