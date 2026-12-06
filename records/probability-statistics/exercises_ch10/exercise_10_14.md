[Probability and Statistics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.14

**Depends on:** Definition 10.4, Theorem 10.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.14** Take the gamma density function. Assume $\alpha$ is known.

(a) Find the MLE $\widehat{\beta}$ for $\beta$ based on a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$.
(b) Find the asymptotic distribution for $\sqrt{n}(\widehat{\beta}-\beta)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume known ${\alpha \gt 0}$, unknown rate ${\beta \gt 0}$, and an i.i.d. sample $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) from the gamma density $f(x \mid \alpha, \beta) = \frac{\beta^{\alpha}}{\Gamma(\alpha)}x^{\alpha-1}e^{-\beta x}$ on $x \gt 0$ (if invoking `Theorem 10.9` directly in part (b), take the parameter space to be a compact interval $[\underline{\beta}, \overline{\beta}] \subset (0, \infty)$ containing the true $\beta$ in its interior).

**Note.** The gamma density is given in Section 3.17 and written out in Exercise 10.11 with β as the rate. Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1425-1428; manuscript p. 224.
