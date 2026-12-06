[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.17

**Depends on:** Theorem 9.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.17** You have two regressors $X _ {1}$ and $X _ {2}$ and estimate a regression with all quadratic terms included

$$
    Y=\alpha+\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+\beta _ {3} X _ {1}^{2}+\beta _ {4} X _ {2}^{2}+\beta _ {5} X _ {1} X _ {2}+e .
$$

One of your advisors asks: Can we exclude the variable $X _ {2}$ from this regression?

How do you translate this question into a statistical test? When answering these questions, be specific, not general.

(a) What is the relevant null and alternative hypotheses?

(b) What is an appropriate test statistic?

(c) What is the appropriate asymptotic distribution for the statistic?

(d) What is the rule for acceptance/rejection of the null hypothesis?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\lbrace(Y _ {i}, X _ {1i}, X _ {2i})\rbrace _ {i=1}^{n}$ with $𝔼[e \mid X _ {1}, X _ {2}] = 0$ (so "excluding $X _ {2}$" means $𝔼[Y \mid X _ {1}, X _ {2}]$ does not depend on $X _ {2}$), $𝔼[Y^{4}] \lt \infty$, $𝔼[X _ {1}^{8}] \lt \infty$, $𝔼[X _ {2}^{8}] \lt \infty$, nonsingular second-moment matrix $𝔼[WW^{\prime}] \gt 0$ for $W = (1, X _ {1}, X _ {2}, X _ {1}^{2}, X _ {2}^{2}, X _ {1}X _ {2})^{\prime} \in ℝ^{6}$, and `Assumption 7.4` on the tested subvector.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1178-1194; manuscript p. 253.
