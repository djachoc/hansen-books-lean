[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.10

**Depends on:** Definition (12.28 control function regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.10** Consider the model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    X & =\Gamma^{\prime} Z+u \cr
    𝔼[Z e] & =0 \cr
    𝔼\left[Z u^{\prime}\right] & =0
    \end{aligned}
$$

with $Y$ scalar and $X$ and $Z$ each a $k$ vector. You have a random sample $\left(Y _ {i}, X _ {i}, Z _ {i}: i=1, \ldots, n\right)$. Take the control function equation $e=u^{\prime} \gamma+\nu$ with $𝔼[u \nu]=0$ and assume for simplicity that $u$ is observed. Inserting into the structural equation we find $Y=Z^{\prime} \beta+u^{\prime} \gamma+\nu$. The control function estimator $(\widehat{\beta}, \widehat{\gamma})$ is OLS estimation of this equation.

(a) Show that $𝔼[X \nu]=0$ (algebraically).
(b) Derive the asymptotic distribution of $(\widehat{\beta}, \widehat{\gamma})$.

**Note (printed slip).** When inserting $e = u'\gamma + \nu$ into $Y = X'\beta + e$, the problem text prints $Y = Z'\beta + u'\gamma + \nu$; read $Y = X'\beta + u'\gamma + \nu$.

**Note (addendum).** Mathematical completion (problem hypotheses): With the corrected regression equation $Y = X^{\prime}\beta + u^{\prime}\gamma + \nu$ (see printed-slip note), assume $𝔼[Y^{2}], 𝔼\Vert X\Vert^{2}, 𝔼\Vert Z\Vert^{2} \lt \infty$ and $𝔼[uu^{\prime}] \gt 0$ in part (a) (so $\gamma = (𝔼[uu^{\prime}])^{-1}𝔼[ue]$ is uniquely defined), and in part (b) assume `Assumption 12.1` ($\ell = k$, $𝔼[ZZ^{\prime}] \gt 0$, $\det(𝔼[ZX^{\prime}]) \neq 0$) strengthened by finite fourth moments $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼\Vert Z\Vert^{4} \lt \infty$, $𝔼[uu^{\prime}] \gt 0$, and positive-definite score covariance $𝔼[(X^{\prime}, u^{\prime})^{\prime}(X^{\prime}, u^{\prime})\nu^{2}] \gt 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3499-3513; manuscript p. 408.
