[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.20

**Depends on:** Theorem 9.6, Definition (9.14 F statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.20** You are reading a paper, and it reports the results from two nested OLS regressions:

$$
    \begin{aligned}
    & Y _ {i}=X _ {1 i}^{\prime} \widetilde{\beta} _ {1}+\widetilde{e} _ {i} \cr
    & Y _ {i}=X _ {1 i}^{\prime} \widehat{\beta} _ {1}+X _ {2 i}^{\prime} \widehat{\beta} _ {2}+\widehat{e} _ {i} .
    \end{aligned}
$$

Some summary statistics are reported:

| Short Regression | Long Regression |
| :--- | :--- |
| $R^{2}=.20$ | $R^{2}=.26$ |
| $\sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}=106$ | $\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}=100$ |
| \# of coefficients=5 | \# of coefficients=8 |
| $n=50$ | $n=50$ |

You are curious if the estimate $\widehat{\beta} _ {2}$ is statistically different from the zero vector. Is there a way to determine an answer from this information? Do you have to make any assumptions (beyond the standard regularity conditions) to justify your answer?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the ${50 \times 8}$ design matrix $[𝑿 _ {1}, 𝑿 _ {2}]$ has full column rank ${8}$ ($𝑿 _ {1} \in ℝ^{50 \times 5}$, $𝑿 _ {2} \in ℝ^{50 \times 3}$).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1214-1232; manuscript p. 253.
