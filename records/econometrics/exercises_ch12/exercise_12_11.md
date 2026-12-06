[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.11

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators), Result (12.8 rank condition and identification of structural parameters from reduced form)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.11** Consider the structural equation

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {2} X^{2}+e \qquad (12.93)
$$

with $X \in ℝ$ treated as endogenous so that $𝔼[X e] \neq 0$. We have an instrument $Z \in ℝ$ which satisfies $𝔼[e \mid Z]=0$ so in particular $𝔼[e]=0, 𝔼[Z e]=0$ and $𝔼\left[Z^{2} e\right]=0$.

(a) Should $X^{2}$ be treated as endogenous or exogenous?
(b) Suppose we have a scalar instrument $Z$ which satisfies

$$
    X=\gamma _ {0}+\gamma _ {1} Z+u \qquad (12.94)
$$

with $u$ independent of $Z$ and mean zero.
Consider using $\left(1, Z, Z^{2}\right)$ as instruments. Is this a sufficient number of instruments? Is (12.93) just-identified, over-identified, or under-identified?
(c) Write out the reduced form equation for $X^{2}$. Under what condition on the reduced form parameters (12.94) are the parameters in (12.93) identified?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume finite moments $𝔼[Y^{2}] \lt \infty$, $𝔼[X^{4}] \lt \infty$, $𝔼[Z^{4}] \lt \infty$, and $𝔼[u^{4}] \lt \infty$ (ensuring $X^{2}$ and $Z^{2}$ belong to $L^{2}(ℙ)$ and $𝔼[Z^{2}e]$ is finite), together with positive definiteness $𝔼[(1, Z, Z^{2})^{\prime}(1, Z, Z^{2})] \gt 0$ (equivalently, the support of $Z$ contains at least three distinct points, ruling out a binary instrument $Z \in \lbrace0, 1\rbrace$ where $Z^{2} \equiv Z$!).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3515-3532; manuscript p. 408.
