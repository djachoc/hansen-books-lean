[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.15

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.15** Take the linear model $Y=X \beta+e$ with $𝔼[e \mid X]=0$ and $X \in ℝ$. Consider the estimator

$$
    \widehat{\beta}=\frac{\sum _ {i=1}^{n} X _ {i}^{3} Y _ {i}}{\sum _ {i=1}^{n} X _ {i}^{4}} .
$$

Find the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with $0 \lt 𝔼[X^{4}] \lt \infty$ (so $ℙ(X = 0) \lt 1$ and $n^{-1}\sum _ {i=1}^{n} X _ {i}^{4}$ has a positive probability limit) and $𝔼[X^{6}e^{2}] \lt \infty$ (ensuring $𝔼\vert X^{3}e\vert \le (𝔼[X^{6}e^{2}])^{1/2} \lt \infty$ and a finite score variance for the CLT).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1502-1508; manuscript p. 192.
