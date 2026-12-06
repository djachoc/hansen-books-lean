[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.26

**Depends on:** Definition (10.27 pairs bootstrap), Procedure (10.21 bootstrap t-test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.26** The RESET specification test for nonlinearity in a random sample (due to Ramsey (1969)) is the following. The null hypothesis is a linear regression $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$. The parameter $\beta$ is estimated by OLS yielding predicted values $\widehat{Y} _ {i}$. Then a second-stage least squares regression is estimated including both $X _ {i}$ and $\widehat{Y} _ {i}$

$$
    Y _ {i}=X _ {i}^{\prime} \widetilde{\beta}+\left(\widehat{Y} _ {i}\right)^{2} \tilde{\gamma}+\widetilde{e} _ {i}
$$

The RESET test statistic $R$ is the squared t-ratio on $\widetilde{\gamma}$.

A colleague suggests obtaining the critical value for the test using the bootstrap. He proposes the following bootstrap implementation.

- Draw $n$ observations ( $Y _ {i}^{\ast}, X _ {i}^{\ast}$ ) randomly from the observed sample pairs ( $Y _ {i}, X _ {i}$ ) to create a bootstrap sample.
- Compute the statistic $R^{\ast}$ on this bootstrap sample as described above.
- Repeat this $B$ times. Sort the bootstrap statistics $R^{\ast}$, take the $0.95^{t h}$ quantile and use this as the critical value.
- Reject the null hypothesis if $R$ exceeds this critical value, otherwise do not reject.

Is this procedure a correct implementation of the bootstrap in this context? If not, propose a modification.

**Note (printed slip).** The sentence before the display says the second-stage regression includes “both $X _ {i}$ and $\widehat{Y} _ {i}$”. The regression meant is the displayed one, which adds the square $\left(\widehat{Y} _ {i}\right)^{2}$; $\widehat{Y} _ {i}$ itself is an exact linear combination of $X _ {i}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations satisfying $𝔼[Y^4] \lt \infty$, $𝔼[\Vert X\Vert^8] \lt \infty$ (since the auxiliary regressor $(\widehat{Y} _ i)^2 = (X _ i'\widehat{\beta})^2$ is quadratic in $X _ i$, requiring 8th moments of $X _ i$ for second-stage asymptotic normality and heteroskedasticity-robust variance consistency!), $𝔼[XX'] \gt 0$, and that $(X _ i'\beta)^2$ is not an exact linear combination of $X _ i$ almost surely (in particular $\beta _ {\mathrm{slope}} \neq 0$!).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1875-1890; manuscript p. 304.

**Note (references).** (1) Ramsey, James B. (1969): “Tests for specification errors in classical linear least-squares regression analysis,” *Journal of the Royal Statistical Society Series B*, 31, 350-371. · [DOI 10.1111/j.2517-6161.1969.tb00796.x](https://doi.org/10.1111/j.2517-6161.1969.tb00796.x)
