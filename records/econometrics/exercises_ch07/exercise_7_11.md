[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.11

**Depends on:** Theorem 7.3, Definition (7.3 covariance of the regression score)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.11** Take a regression model with i.i.d. observations $\left(Y _ {i}, X _ {i}\right)$ with $X \in ℝ$

$$
    \begin{aligned}
    Y & =X \beta+e \cr
    𝔼[e \mid X] & =0 \cr
    \Omega & =𝔼\left[X^{2} e^{2}\right] .
    \end{aligned}
$$

Let $\widehat{\beta}$ be the OLS estimator of $\beta$ with residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i} \widehat{\beta}$. Consider the estimators of $\Omega$

$$
    \begin{aligned}
    & \widetilde{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2} e _ {i}^{2} \cr
    & \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2} \widehat{e} _ {i}^{2} .
    \end{aligned}
$$

(a) Find the asymptotic distribution of $\sqrt{n}(\widetilde{\Omega}-\Omega)$ as $n \rightarrow \infty$.

(b) Find the asymptotic distribution of $\sqrt{n}(\widehat{\Omega}-\Omega)$ as $n \rightarrow \infty$.

(c) How do you use the regression assumption $𝔼\left[e _ {i} \mid X _ {i}\right]=0$ in your answer to (b)?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $0 \lt 𝔼[X^{2}] \lt \infty$, $𝔼[X^{4}] \lt \infty$, and finite fourth score moment $𝔼[X^{4}e^{4}] \lt \infty$ (for instance $𝔼[X^{8}] \lt \infty$ and $𝔼[e^{8}] \lt \infty$, which also ensures $\Omega = 𝔼[X^{2}e^{2}] \lt \infty$ and $𝔼[\vert X\vert^{3}\vert e\vert] \lt \infty$).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1432-1455; manuscript p. 191.
