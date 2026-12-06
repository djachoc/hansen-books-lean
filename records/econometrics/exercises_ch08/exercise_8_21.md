[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.21

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.21** Take the linear model with restrictions $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ and $𝑹^{\prime} \beta=𝒄$. Consider three estimators for $\beta$:

- $\widehat{\beta}$ the unconstrained least squares estimator
- $\widetilde{\beta}$ the constrained least squares estimator
- $\bar{\beta}$ the constrained efficient minimum distance estimator

For the three estimator define the residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}, \widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}, \bar{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \bar{\beta}$, and variance estimators $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}, \widetilde{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}$, and $\bar{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \bar{e} _ {i}^{2}$.

(a) As $\bar{\beta}$ is the most efficient estimator and $\widehat{\beta}$ the least, do you expect $\bar{\sigma}^{2}\lt\widetilde{\sigma}^{2}\lt\widehat{\sigma}^{2}$ in large samples?

(b) Consider the statistic

$$
    T _ {n}=\widehat{\sigma}^{-2} \sum _ {i=1}^{n}\left(\widehat{e} _ {i}-\widetilde{e} _ {i}\right)^{2} .
$$

Find the asymptotic distribution for $T _ {n}$ when $𝑹^{\prime} \beta=𝒄$ is true.

(c) Does the result of the previous question simplify when the error $e _ {i}$ is homoskedastic?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ satisfying `Assumption 7.2` ($𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$), full constraint rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$), strict error-variance positivity $\sigma^{2} = 𝔼[e^{2}] \gt 0$ (so $\widehat{\sigma}^{-2}$ is well-defined w.p.a. 1 in part (b)), and $\Omega = 𝔼[XX^{\prime}e^{2}] \gt 0$ with $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ so $\bar{\beta}$ is well-defined w.p.a. 1; in part (c), interpret homoskedasticity as $𝔼[e^{2} \mid X] = \sigma^{2}$ (or $\mathop{\mathrm{cov}}\nolimits(XX^{\prime}, e^{2}) = 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1219-1235; manuscript p. 220.
