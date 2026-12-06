[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.16

**Depends on:** Procedure (10.24 parametric bootstrap), Definition (10.19 bootstrap t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.16** Take the normal regression model $Y=X^{\prime} \beta+e$ with $e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$ where we know the MLE equals the least squares estimators $\widehat{\beta}$ and $\widehat{\sigma}^{2}$.

(a) Describe the parametric regression bootstrap for this model. Show that the conditional distribution of the bootstrap observations is $Y _ {i}^{\ast} \mid F _ {n} \sim \mathrm{\nobreakspace N}\left(X _ {i}^{\prime} \widehat{\beta}, \widehat{\sigma}^{2}\right)$.

(b) Show that the distribution of the bootstrap least squares estimator is $\widehat{\beta}^{\ast} \mid F _ {n} \sim \mathrm{\nobreakspace N}\left(\widehat{\beta},\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{\sigma}^{2}\right)$.

(c) Show that the distribution of the bootstrap t-ratio with a homoskedastic standard error is $T^{\ast} \sim t _ {n-k}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume sample size $n \gt k$, full-column-rank regressor matrix $𝑿'𝑿 \gt 0$, and $\widehat{\sigma}^2 = \frac{1}{n}\sum _ {i=1}^n \widehat{e} _ i^2 \gt 0$ (which holds with probability ${1}$ when $\sigma^2 \gt 0$ and $n \gt k$), conditioning on $F _ n = (𝒀, 𝑿)$ with regressors $𝑿$ held fixed in the parametric regression bootstrap.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1823-1829; manuscript p. 302-303.
