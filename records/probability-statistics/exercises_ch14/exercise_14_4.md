[Probability and Statistics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.4

**Depends on:** Result (14.6 interval for an asymptotically normal t-ratio), Theorem 8.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.4** You have the point estimate $\widehat{\theta}=0.45$ and standard error $s(\widehat{\theta})=0.28$. You are interested in $\beta=\exp (\theta)$.

(a) Find $\widehat{\beta}$.

(b) Use the Delta method to find a standard error $s(\widehat{\beta})$.

(c) Use the above to calculate a 95\% asymptotic confidence interval for $\beta$.

(d) Calculate a 95\% asymptotic confidence interval $[L, U]$ for the orginal parameter $\theta$. Calculate a 95\% asymptotic confidence interval for $\beta$ as $[\exp (L), \exp (U)]$. Can you explain why this is a valid choice? Compare this interval with your answer in (c).

**Note (addendum).** Mathematical completion (problem hypotheses): For the Delta method (`Theorem 8.8`; van der Vaart (1998, Theorem 3.1)) and studentization (`Result (14.6 interval for an asymptotically normal t-ratio)`) to apply as $n \to \infty$, assume $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, V)$ for some $V \gt 0$ and $\sqrt{n}\thinspace s(\widehat{\theta}) \xrightarrow{p} \sqrt{V}$ (so in particular $\widehat{\theta} \xrightarrow{p} \theta$ and $s(\widehat{\theta}) \xrightarrow{p} 0$ with $ℙ[s(\widehat{\theta}) \gt 0] \to 1$), and use the normal-based quantile formula (14.2) for the $95{\char"25}$ asymptotic confidence intervals.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 350-358; manuscript p. 303.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
