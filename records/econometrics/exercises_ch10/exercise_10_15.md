[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.15

**Depends on:** Definition (10.8 percentile interval), Definition (10.17 bias-corrected percentile interval), Definition (10.19 percentile-t interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.15** Suppose that in an application, $\widehat{\theta}=1.2$ and $s(\widehat{\theta})=0.2$. Using the nonparametric bootstrap, 1000 samples are generated from the bootstrap distribution, and $\widehat{\theta}^{\ast}$ is calculated on each sample. The $\widehat{\theta}^{\ast}$ are sorted, and the $0.025^{t h}$ and $0.975^{t h}$ quantiles of the $\widehat{\theta}^{\ast}$ are .75 and 1.3, respectively.

(a) Report the 95\% percentile interval for $\theta$.

(c) With the given information, can you calculate the $95 {\char"25} \mathrm{BC}$ percentile interval or percentile-t interval for $\theta$ ?

**Note (printed slip).** The book labels the two parts (a) and (c). There is no part (b).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the reported ${0.025}$ and ${0.975}$ quantiles are computed from the $B = 1000$ draws via the chapter's empirical quantile convention, and for part (c) assume only the four summary numbers $(\widehat{\theta}, s(\widehat{\theta}), q _ {0.025}^\ast(\widehat{\theta}^\ast), q _ {0.975}^\ast(\widehat{\theta}^\ast))$—and not the individual bootstrap draws $(\widehat{\theta} _ b^\ast, s(\widehat{\theta} _ b^\ast))$—are available.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1817-1821; manuscript p. 302.
