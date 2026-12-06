[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.14

**Depends on:** Procedure (10.21 bootstrap t-test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.14** You want to test $ℍ _ {0}: \theta=0$ against $ℍ _ {1}: \theta\gt0$. The test for $ℍ _ {0}$ is to reject if $T _ {n}=\widehat{\theta} / s(\widehat{\theta})\gt c$ where $c$ is picked so that Type I error is $\alpha$. You do this as follows. Using the nonparametric bootstrap, you generate bootstrap samples, calculate the estimates $\widehat{\theta}^{\ast}$ on these samples and then calculate $T^{\ast}= \widehat{\theta}^{\ast} / s\left(\widehat{\theta}^{\ast}\right)$. Let $q _ {1-\alpha}^{\ast}$ denote the $1-\alpha^{th}$ quantile of $T^{\ast}$. You replace $c$ with $q _ {1-\alpha}^{\ast}$, and thus reject $ℍ _ {0}$ if $T _ {n}=\widehat{\theta} / s(\widehat{\theta})\gt q _ {1-\alpha}^{\ast}$. What is wrong with this procedure?

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1815-1815; manuscript p. 302.
