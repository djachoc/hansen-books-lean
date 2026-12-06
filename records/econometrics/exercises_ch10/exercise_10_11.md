[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.11

**Depends on:** Definition (10.27 pairs bootstrap), Result (10.27 empirical projection coefficient)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.11** Consider the following bootstrap procedure for a regression of $Y$ on $X$. Let $\widehat{\beta}$ denote the OLS estimator and $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}$ the OLS residuals.

(a) Draw a random vector $\left(X^{\ast}, e^{\ast}\right)$ from the pair $\left\lbrace\left(X _ {i}, \widehat{e} _ {i}\right): i=1, \ldots, n\right\rbrace$. That is, draw a random integer $i^{\prime}$ from $[1,2, \ldots, n]$, and set $X^{\ast}=X _ {i^{\prime}}$ and $e^{\ast}=\widehat{e} _ {i^{\prime}}$. Set $Y^{\ast}=X^{\ast \prime} \widehat{\beta}+e^{\ast}$. Draw (with replacement) $n$ such vectors, creating a random bootstrap data set $\left(𝒀^{\ast}, 𝑿^{\ast}\right)$.

(b) Regress $𝒀^{\ast}$ on $𝑿^{\ast}$, yielding OLS estimator $\widehat{\beta}^{\ast}$ and any other statistic of interest.
Show that this bootstrap procedure is (numerically) identical to the nonparametric bootstrap.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝑿'𝑿 \gt 0$ on the original sample so $\widehat{\beta}$ and $\widehat{e} _ i$ are uniquely defined, and compare the two procedures under the *same* uniform random index draw $(i _ 1', \dots, i _ n') \in \lbrace1, \dots, n\rbrace^n$ on any bootstrap realization where $𝑿^{\ast\prime}𝑿^\ast \gt 0$.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1804-1809; manuscript p. 302.
