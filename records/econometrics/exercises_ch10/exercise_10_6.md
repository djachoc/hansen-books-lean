[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.6

**Depends on:** Definition (10.8 percentile interval), Definition (10.19 bootstrap t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.6** Consider the following bootstrap procedure. Using the nonparametric bootstrap, generate bootstrap samples, calculate the estimate $\widehat{\theta}^{\ast}$ on these samples and then calculate

$$
    T^{\ast}=\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) / s(\widehat{\theta}),
$$

where $s(\widehat{\theta})$ is the standard error in the original data. Let $q _ {\alpha / 2}^{\ast}$ and $q _ {1-\alpha / 2}^{\ast}$ denote the $\alpha / 2^{th}$ and $1-\alpha / 2^{th}$ quantiles of $T^{\ast}$, and define the bootstrap confidence interval

$$
    C=\left[\widehat{\theta}+s(\widehat{\theta}) q _ {\alpha / 2}^{\ast}, \quad \widehat{\theta}+s(\widehat{\theta}) q _ {1-\alpha / 2}^{\ast}\right] .
$$

Show that $C$ exactly equals the percentile interval.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $s(\widehat{\theta}) \gt 0$ on the observed sample and that the empirical quantile operator $q _ p^\ast(\cdot)$ is computed on the same $B$ bootstrap draws using an affine-equivariant quantile rule for positive scale factors.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1776-1788; manuscript p. 301.
