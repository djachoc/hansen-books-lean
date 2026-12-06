[Econometrics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.11

**Depends on:** Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.7 SUR and iterated SUR estimators), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.11** Prove Theorem 11.4.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to $m$-equation `Assumption 7.2` and conditional homoskedasticity (11.8) given the union $X _ {i} = (X _ {1i}, \dots, X _ {mi})$, assume ${\Sigma \gt 0}$ (so $\Sigma^{-1}$ and $𝑽 _ {\beta}^{\ast}$ exist) and system exogeneity $𝔼[e _ {i} \mid X _ {i}] = 0$ from (11.15)—or at minimum cross-equation orthogonality $𝔼[X _ {ji}e _ {\ell i}] = 0$ for all $j, \ell \in \lbrace1, \dots, m\rbrace$, since equation-by-equation projection (11.9) alone does not ensure consistency of $\widehat{\beta} _ {\mathrm{sur}}$.

**Note.** Asks for a proof of Theorem 11.4. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1184-1184; manuscript p. 330.
