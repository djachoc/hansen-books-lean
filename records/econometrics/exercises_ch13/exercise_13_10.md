[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.10

**Depends on:** Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.10** The equation of interest is $Y=m(X, \beta)+e$ with $𝔼[Z e]=0$ where $m(x, \beta)$ is a known function, $\beta$ is $k \times 1$ and $Z$ is ${\ell \times 1}$. Show how to construct an efficient GMM estimator for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d., $\ell \ge k \ge 1$, the parameter space $B \subset ℝ^{k}$ is compact with $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$ uniquely solving $𝔼[Z _ {i}(Y _ {i} - m(X _ {i}, \beta))] = 0$ on $B$, $\beta \mapsto m(X _ {i}, \beta)$ is continuously differentiable near $\beta _ {0}$ a.s. with integrable uniform moment/Jacobian envelopes (`Proposition 13.1`), $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}\frac{\partial}{\partial\beta^{\prime}}m(X _ {i}, \beta _ {0})]) = k$, and $\Omega = 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$ is finite.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1057-1057; manuscript p. 438.
