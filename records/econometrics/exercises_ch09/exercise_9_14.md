[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.14

**Depends on:** Theorem 9.1, Definition (9.19 test statistic inversion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.14** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ and parameter of interest $\theta=𝑹^{\prime} \beta$ with $𝑹 k \times 1$. Let $\widehat{\beta}$ be the least squares estimator and $\widehat{𝑽} _ {\widehat{\beta}}$ its variance estimator.

(a) Write down $\widehat{C}$, the 95\% asymptotic confidence interval for $\theta$, in terms of $\widehat{\beta}, \widehat{𝑽} _ {\widehat{\beta}}, 𝑹$, and $z=1.96$ (the 97.5\% quantile of N(0, 1)).

(b) Show that the decision "Reject $ℍ _ {0}$ if $\theta _ {0} \notin \widehat{C}$ " is an asymptotic 5\% test of $ℍ _ {0}: \theta=\theta _ {0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ satisfying `Assumption 7.2`, a nonzero vector $𝑹 \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$, $𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ (`Assumption 7.4`), and $n\widehat{𝑽} _ {\widehat{\beta}} \xrightarrow{p} 𝑽 _ {\beta}$.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1137-1141; manuscript p. 252.
