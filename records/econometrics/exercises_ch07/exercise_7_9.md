[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.9

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.9** The model is $Y=X \beta+e$ with $𝔼[e \mid X]=0$ and $X \in ℝ$. Consider the two estimators

$$
    \begin{aligned}
    & \widehat{\beta}=\frac{\sum _ {i=1}^{n} X _ {i} Y _ {i}}{\sum _ {i=1}^{n} X _ {i}^{2}} \cr
    & \widetilde{\beta}=\frac{1}{n} \sum _ {i=1}^{n} \frac{Y _ {i}}{X _ {i}} .
    \end{aligned}
$$

(a) Under the stated assumptions are both estimators consistent for $\beta$ ?

(b) Are there conditions under which either estimator is efficient?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with $ℙ(X = 0) = 0$ (so $Y _ {i}/X _ {i}$ is almost surely finite in finite samples), $0 \lt 𝔼[X^{2}] \lt \infty$, and $0 \lt 𝔼[e^{2}] \lt \infty$ (evaluating whether any further moment or conditional-variance conditions are needed is part of (a)–(b)).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1413-1424; manuscript p. 191.
