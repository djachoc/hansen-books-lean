[Probability and Statistics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.3

**Depends on:** Result (14.6 interval for an asymptotically normal t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.3** You have two independent samples with estimates and standard errors $\widehat{\theta} _ {1}=1.4, s\left(\widehat{\theta} _ {1}\right)=0.2, \widehat{\theta} _ {2}=0.7, s\left(\widehat{\theta} _ {2}\right)=0.3$. You are interested in the difference $\beta=\theta _ {1}-\theta _ {2}$.

(a) Find $\widehat{\beta}$.

(b) Find a standard error $s(\widehat{\beta})$.

(c) Calculate a 95\% asymptotic confidence interval for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume that as the two sample sizes $n _ {1}, n _ {2} \to \infty$, the two samples are mutually independent and for each $j \in \lbrace1, 2\rbrace$ there exists a deterministic scale sequence $\sigma _ {j, n _ {j}} \gt 0$ such that $(\widehat{\theta} _ {j} - \theta _ {j})/\sigma _ {j, n _ {j}} \xrightarrow{d} \mathrm{N}(0, 1)$, $s(\widehat{\theta} _ {j})/\sigma _ {j, n _ {j}} \xrightarrow{p} 1$, and $\sigma _ {1, n _ {1}}/\sqrt{\sigma _ {1, n _ {1}}^{2} + \sigma _ {2, n _ {2}}^{2}}$ converges (or exploit subsequence compactness in $[0, 1]$ so the pooled studentized difference converges to $\mathrm{N}(0, 1)$ along every subsequence without assuming balanced sample-size rates), and use the normal-based interval (14.2) in part (c).

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 342-348; manuscript p. 303.
