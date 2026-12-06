[Econometrics: records](../README.md) / [`exercises_ch25`](README.md)

### Exercise 25.12

**Depends on:** Definition (25.3 probit model), Result (25.2 regression representation of binary choice)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.12** Show how to use NLLS to estimate a probit model.

**Note (addendum).** Mathematical completion (problem hypotheses): For nonlinear least squares estimation and asymptotic inference in a correctly specified probit model $ℙ[Y = 1 \mid X] = \Phi(X^{\prime}\beta _ {0})$ (Chapter 23), assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with $Y _ {i} \in \lbrace0, 1\rbrace$, a compact parameter space $B \subset ℝ^{k}$ with $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$, finite moments $𝔼\Vert X\Vert^{4} \lt \infty$ (or $𝔼\Vert X\Vert^{2} \lt \infty$ using boundedness of $\phi(u)$ and $\vert u\phi(u)\vert$), and positive-definite Jacobian Gram matrix $𝔼[\phi(X^{\prime}\beta _ {0})^{2}XX^{\prime}] \gt 0$ (equivalently $𝔼[XX^{\prime}] \gt 0$ under $𝔼\Vert X\Vert^{2} \lt \infty$).

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 784-784; manuscript p. 827.
