[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.11 mean squared prediction error)

**Depends on:** none

**Statement.**
Suppose that given a random vector $X$ we want to predict or forecast $Y$. We can write any predictor as a function $g(X)$ of $X$. The (ex-post) prediction error is the realized difference $Y-g(X)$. A non-stochastic measure of the magnitude of the prediction error is the expectation of its square

$$
    𝔼\left[(Y-g(X))^{2}\right] . \qquad (2.10)
$$

We can define the best predictor as the function $g(X)$ which minimizes (2.10).

**Note (addendum).** Mathematical completion: Well-posedness of $𝔼[(Y - g(X))^{2}] \in [0, \infty]$ requires $g : ℝ^{k} \to ℝ$ to be Borel-measurable so that $Y - g(X)$ is an $ℱ$-measurable random variable and $(Y - g(X))^{2} \ge 0$ has a well-defined Lebesgue integral in $[0, \infty]$ (finite if and only if $Y - g(X) \in L^{2}(\Omega, ℱ, ℙ)$; under $𝔼[Y^{2}] \lt \infty$, `Result (Minkowski's Inequality B.34)` implies $𝔼[(Y - g(X))^{2}] \lt \infty \iff 𝔼[g(X)^{2}] \lt \infty$).

**Note.** Section 2.11 Best Predictor. Source passage: Ch_02/Ch_02.md, lines 505-511; manuscript p. 25.
