[Econometrics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.14

**Depends on:** Definition (11.3 matrix least squares estimator with common regressors), Theorem 11.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.14** Take the model

$$
    \begin{aligned}
    Y & =\pi^{\prime} \beta+e \cr
    \pi & =𝔼[X \mid Z]=\Gamma^{\prime} Z \cr
    𝔼[e \mid Z] & =0
    \end{aligned}
$$

where $Y$ is scalar, $X$ is a $k$ vector and $Z$ is an $\ell$ vector. $\beta$ and $\pi$ are $k \times 1$ and $\Gamma$ is $\ell \times k$. The sample is $\left(Y _ {i}, X _ {i}, Z _ {i}: i=1, \ldots, n\right)$ with $\pi _ {i}$ unobserved.

Consider the estimator $\widehat{\beta}$ for $\beta$ by OLS of $Y$ on $\widehat{\pi}=\widehat{\Gamma}^{\prime} Z$ where $\widehat{\Gamma}$ is the OLS coefficient from the multivariate regression of $X$ on $Z$.

(a) Show that $\widehat{\beta}$ is consistent for $\beta$.

(b) Find the asymptotic distribution $\sqrt{n}(\widehat{\beta}-\beta)$ as $n \rightarrow \infty$ assuming that $\beta=0$.

(c) Why is the assumption $\beta=0$ an important simplifying condition in part (b)?

(d) Using the result in (c) construct an appropriate asymptotic test for the hypothesis $ℍ _ {0}: \beta=0$.

**Note (printed slip).** Part (d) prints 'Using the result in (c)'; read 'Using the result in (b)', which derives the null asymptotic distribution under $\beta=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. Borel-measurable tuples satisfying $𝔼[Y _ {i}^{4}] \lt \infty$, $𝔼\Vert X _ {i}\Vert^{4} \lt \infty$, $𝔼\Vert Z _ {i}\Vert^{4} \lt \infty$, $𝔼[Z _ {i}Z _ {i}^{\prime}] \gt 0$ ($\ell \times \ell$ positive definite), and $\mathop{\mathrm{rank}}\nolimits(\Gamma) = k \le \ell$ (so $𝔼[\pi _ {i}\pi _ {i}^{\prime}] = \Gamma^{\prime}𝔼[Z _ {i}Z _ {i}^{\prime}]\Gamma \gt 0$ identifies $\beta$ in part (a)), together with positive definiteness of the null score covariance $𝔼[e _ {i}^{2}\pi _ {i}\pi _ {i}^{\prime}] \gt 0$ (or conditional homoskedasticity $𝔼[e _ {i}^{2} \mid Z _ {i}] = \sigma _ {e}^{2} \gt 0$) in part (d) so the asymptotic test statistic is nonsingular.

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1198-1218; manuscript p. 331.
