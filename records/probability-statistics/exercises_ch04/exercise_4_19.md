[Probability and Statistics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.19

**Depends on:** Definition (4.24 hierarchical distribution), Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.19** Consider the hierarchical distribution

$$
    \begin{aligned}
    & X \mid N \sim \chi _ {2 N}^{2} \cr
    & N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda) .
    \end{aligned}
$$

Find

(a) $𝔼[X]$.

(b) $\mathop{\mathrm{var}}\nolimits[X]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\lambda \gt 0}$, and on the positive-probability event $\lbrace N = 0\rbrace$ ($ℙ[N = 0] = e^{-\lambda} \gt 0$, where the positive-degrees-of-freedom chi-square density in `Definition (3.16 chi-square distribution)` is not defined), interpret $\chi _ {0}^{2}$ via the empty sum of squared standard normals as the degenerate point mass at ${0}$ ($ℙ[X = 0 \mid N = 0] = 1$).

**Note.** Sections 3.6 and 3.16 give the Poisson and chi-square laws. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1710-1723; manuscript p. 111.
