[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.24

**Depends on:** Definition (9.2 absolute t-statistic), Procedure (9.18 Monte Carlo simulation)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.24** Do a Monte Carlo simulation. Take the model $Y=\alpha+X \beta+e$ with $𝔼[X e]=0$ where the parameter of interest is $\theta=\exp (\beta)$. Your data generating process (DGP) for the simulation is: $X$ is $U[0,1]$, $e \sim \mathrm{\nobreakspace N}(0,1)$ is independent of $X$, and $n=50$. Set $\alpha=0$ and $\beta=1$. Generate $B=1000$ independent samples with $\alpha$. On each, estimate the regression by least squares, calculate the covariance matrix using a standard (heteroskedasticity-robust) formula, and similarly estimate $\theta$ and its standard error. For each replication, store $\widehat{\beta}, \widehat{\theta}, T _ {\beta}=(\widehat{\beta}-\beta) / s(\widehat{\beta})$, and $T _ {\theta}=(\widehat{\theta}-\theta) / s(\widehat{\theta})$.

(a) Does the value of $\alpha$ matter? Explain why the described statistics are **invariant** to $\alpha$ and thus setting $\alpha=0$ is irrelevant.

(b) From the 1000 replications estimate $𝔼[\widehat{\beta}]$ and $𝔼[\widehat{\theta}]$. Discuss if you see evidence if either estimator is biased or unbiased.

(c) From the 1000 replications estimate $ℙ\left[T _ {\beta}\gt1.645\right]$ and $ℙ\left[T _ {\theta}\gt1.645\right]$. What does asymptotic theory predict these probabilities should be in large samples? What do your simulation results indicate?

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1257-1263; manuscript p. 254.
