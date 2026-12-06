[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.2 structural equation and endogeneity)

**Depends on:** none

**Statement.**
We say that there is **endogeneity** in the linear model

$$
    Y=X^{\prime} \beta+e \qquad (12.1)
$$

if $\beta$ is the parameter of interest and

$$
    𝔼[X e] \neq 0 . \qquad (12.2)
$$

This is a core problem in econometrics and largely differentiates the field from statistics. To distinguish (12.1) from the regression and projection models, we will call (12.1) a **structural equation** and $\beta$ a **structural parameter**. When (12.2) holds, it is typical to say that $X$ is **endogenous** for $\beta$.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ with Borel-measurable random variables $Y : \Omega \to ℝ$, $X : \Omega \to ℝ^{k}$, and $e := Y - X^{\prime}\beta : \Omega \to ℝ$ for a structural parameter $\beta \in ℝ^{k}$, writing the cross-moment condition $𝔼[Xe] \neq 0$ in (12.2) requires componentwise integrability $𝔼\Vert Xe\Vert \lt \infty$ (implied via `Result (Cauchy-Schwarz Inequality B.32)` and `Result (Minkowski's Inequality B.34)` by the $L^{2}$ conditions $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$). Three foundational distinctions govern Lean 4 formalization: (1) *Weak orthogonality versus mean independence*: regressor exogeneity in linear IV is the weak orthogonality condition $𝔼[X e] = 0$ (`Definition (12.4 exogenous regressor and partitioned structural equation)`), which is strictly weaker than the conditional expectation restriction $𝔼[e \mid X] = 0$ $ℙ$-a.s. of Chapter 2 (`Definition 2.1`); conversely, $𝔼[Xe] \neq 0$ implies $ℙ(𝔼[e \mid X] \neq 0) \gt 0$ whenever $𝔼\vert e\vert \lt \infty$. (2) *Unidentifiability from* $(Y, X)$ *alone*: for any candidate vector $b \in ℝ^{k}$, setting $e(b) := Y - X^{\prime}b$ satisfies $Y = X^{\prime}b + e(b)$ identically, so without an external restriction (such as an instrumental variable $Z$ in `Definition 12.1`), $\beta$ is not a functional of the joint law of $(Y, X)$ alone (`Definition (12.8 parameter identification)`). (3) *Zero-mean error convention*: if $X$ includes a constant ${1}$, $𝔼[Xe] \neq 0$ can reflect either a non-zero error mean $𝔼[e] \neq 0$ (absorbed into the intercept) or non-zero covariance $\mathop{\mathrm{Cov}}\nolimits(X, e) \neq 0$ with slope regressors.

**Note.** Introduces the linear structural equation (12.1), structural parameter, and the endogeneity condition $𝔼[Xe] \neq 0$ in (12.2). Section 12.2 Overview. Source passage: Ch_12/Ch_12.md, lines 13-25; manuscript p. 332.
