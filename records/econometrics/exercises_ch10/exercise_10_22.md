[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.22

**Depends on:** Definition (10.27 pairs bootstrap), Procedure (10.21 bootstrap t-test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.22** Suppose a Ph.D. student has a sample ( $Y _ {i}, X _ {i}, Z _ {i}: i=1, \ldots, n$ ) and estimates by OLS the equation $Y=Z \alpha+X^{\prime} \beta+e$ where $\alpha$ is the coefficient of interest. She is interested in testing $ℍ _ {0}: \alpha=0$ against $ℍ _ {1}: \alpha \neq 0$. She obtains $\widehat{\alpha}=2.0$ with standard error $s(\widehat{\alpha})=1.0$ so the value of the t-ratio for $ℍ _ {0}$ is $T=\widehat{\alpha} / s(\widehat{\alpha})=2.0$. To assess significance, the student decides to use the bootstrap. She uses the following algorithm

1. Samples ( $Y _ {i}^{\ast}, X _ {i}^{\ast}, Z _ {i}^{\ast}$ ) randomly from the observations. (Random sampling with replacement). Creates a random sample with $n$ observations.
2. On this pseudo-sample, estimates the equation $Y _ {i}^{\ast}=Z _ {i}^{\ast} \alpha+X _ {i}^{\ast \prime} \beta+e _ {i}^{\ast}$ by OLS and computes standard errors, including $s\left(\widehat{\alpha}^{\ast}\right)$. The t-ratio for $ℍ _ {0}, T^{\ast}=\widehat{\alpha}^{\ast} / s\left(\widehat{\alpha}^{\ast}\right)$ is computed and stored.
3. This is repeated $B=10,000$ times.
4. The $0.95^{t h}$ empirical quantile $q _ {.95}^{\ast}=3.5$ of the bootstrap absolute t-ratios $\left\vert T^{\ast}\right\vert$ is computed.
5. The student notes that while $\vert T\vert=2\gt1.96$ (and thus an asymptotic 5\% size test rejects $ℍ _ {0}$ ), $\vert T\vert= 2\lt q _ {.95}^{\ast}=3.5$ and thus the bootstrap test does not reject $ℍ _ {0}$. As the bootstrap is more reliable, the student concludes that $ℍ _ {0}$ cannot be rejected in favor of $ℍ _ {1}$.

Question: Do you agree with the student's method and reasoning? Do you see an error in her method?

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1851-1859; manuscript p. 303-304.
