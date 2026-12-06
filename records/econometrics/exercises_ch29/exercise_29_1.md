[Econometrics: records](../README.md) / [`exercises_ch29`](README.md)

### Exercise 29.1

**Depends on:** Definition (29.5 group-penalized ridge regression), Definition (29.5 cross-validation ridge estimator), Theorem 3.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.1** Prove Theorem 29.1. Hint: The proof is similar to that of Theorem 3.7.

**Note (addendum).** Mathematical completion (problem hypotheses): Correct the printed slip $\sum _ {j \ne i} X _ {j}Y _ {i}$ to $\sum _ {j \ne i} X _ {j}Y _ {j}$ in `Definition (29.5 cross-validation ridge estimator)`, and assume $n \ge 2$, $𝑿^{\prime}𝑿 + \Lambda$ is invertible, and $\sum _ {j \ne i} X _ {j}X _ {j}^{\prime} + \Lambda$ is invertible with $X _ {i}^{\prime}(𝑿^{\prime}𝑿 + \Lambda)^{-1}X _ {i} \ne 1$ (all of which hold automatically without rank restrictions on $𝑿$ whenever ${\Lambda \gt 0}$ is strictly positive definite, and require deleted-sample full rank on unpenalized blocks when some diagonal entries of $\Lambda$ equal zero).

**Note.** Asks for a proof of Theorem 29.1. Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1253-1253; manuscript p. 956.
