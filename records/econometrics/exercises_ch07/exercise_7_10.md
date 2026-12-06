[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.10

**Depends on:** Definition (7.15 point forecast and forecast error), Result (7.15 conditional forecast error variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.10** In the homoskedastic regression model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid x]=0$ and $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ suppose $\widehat{\beta}$ is the OLS estimator of $\beta$ with covariance matrix estimator $\widehat{𝑽} _ {\widehat{\beta}}$ based on a sample of size $n$. Let $\widehat{\sigma}^{2}$ be the estimator of $\sigma^{2}$. You wish to forecast an out-of-sample value of $Y _ {n+1}$ given that $X _ {n+1}=x$. Thus the available information is the sample, the estimates $\left(\widehat{\beta}, \widehat{𝑽} _ {\widehat{\beta}}, \widehat{\sigma}^{2}\right)$, the residuals $\widehat{e} _ {i}$, and the out-of-sample value of the regressors $X _ {n+1}$.

(a) Find a point forecast of $Y _ {n+1}$.

(b) Find an estimator of the variance of this forecast.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the out-of-sample pair $(Y _ {n+1}, X _ {n+1})$ is independent of the estimation sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and satisfies $Y _ {n+1} = X _ {n+1}'\beta + e _ {n+1}$ with $𝔼[e _ {n+1} \mid X _ {n+1}] = 0$ and $𝔼[e _ {n+1}^{2} \mid X _ {n+1}] = \sigma^{2} \lt \infty$, with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($n \gt k$).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1426-1430; manuscript p. 191.
