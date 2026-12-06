[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.3

**Depends on:** Definition (10.3 jackknife variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.3** A two-step estimator such as (12.49) is $\widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} Y _ {i}\right)$ where $\widehat{W} _ {i}=\widehat{𝑨}^{\prime} Z _ {i}$ and $\widehat{𝑨}=\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿$. Describe how to construct the jackknife estimator of variance of $\widehat{\beta}$.

**Referenced equations:**

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} Y _ {i}\right) . \qquad (12.49)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$ and that on every leave-one-out subsample $(-i)$ ($i = 1, \dots, n$) both the first-stage Gram matrix $𝒁 _ {(-i)}'𝒁 _ {(-i)}$ and the recomputed second-stage Gram matrix $\sum _ {j \neq i} \widehat{W} _ {j,(-i)}\widehat{W} _ {j,(-i)}'$ are positive definite (invertible).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1770-1770; manuscript p. 301.
