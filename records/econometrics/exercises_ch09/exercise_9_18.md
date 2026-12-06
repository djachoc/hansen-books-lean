[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.18

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.18** The observed data is $\left\lbrace Y _ {i}, X _ {i}, Z _ {i}\right\rbrace \in ℝ \times ℝ^{k} \times ℝ^{\ell}, k\gt1$ and $\ell\gt1, i=1, \ldots, n$. An econometrician first estimates $Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}$ by least squares. The econometrician next regresses the residual $\widehat{e} _ {i}$ on $Z _ {i}$, which can be written as $\widehat{e} _ {i}=Z _ {i}^{\prime} \widetilde{\gamma}+\widetilde{u} _ {i}$.

(a) Define the population parameter $\gamma$ being estimated in this second regression.

(b) Find the probability limit for $\widetilde{\gamma}$.

(c) Suppose the econometrician constructs a Wald statistic $W$ for $ℍ _ {0}: \gamma=0$ from the second regression, ignoring the two-stage estimation process. Write down the formula for $W$.

(d) Assume $𝔼\left[Z X^{\prime}\right]=0$. Find the asymptotic distribution for $W$ under $ℍ _ {0}: \gamma=0$.

(e) If $𝔼\left[Z X^{\prime}\right] \neq 0$ will your answer to (d) change?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lbrace(Y _ {i}, X _ {i}, Z _ {i})\rbrace _ {i=1}^{n}$ is i.i.d. from $Y = X^{\prime}\beta + e$ with $𝔼[X e] = 𝟎$, $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼\Vert Z\Vert^{4} \lt \infty$, $𝔼[XX^{\prime}] \gt 0$, $𝔼[ZZ^{\prime}] \gt 0$, and for parts (d)–(e) assume positive definiteness of the asymptotic covariance of $n^{-1/2}\sum _ {i=1}^{n}(Z _ {i} - 𝔼[ZX^{\prime}] (𝔼[XX^{\prime}])^{-1}X _ {i})e _ {i}$ under $ℍ _ {0} : \gamma = 𝟎$.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1196-1206; manuscript p. 253.
