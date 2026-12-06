[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.1

**Depends on:** Definition (13.3 method of moments estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.1** Take the model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \cr
    e^{2} & =Z^{\prime} \gamma+\eta \cr
    𝔼[Z \eta] & =0 .
    \end{aligned}
$$

Find the method of moments estimators $(\widehat{\beta}, \widehat{\gamma})$ for $(\beta, \gamma)$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the population moments to be finite and the sample method-of-moments estimators $(\widehat{\beta}, \widehat{\gamma})$ on an $n$-observation sample $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ ($X _ {i} \in ℝ^{k}$, $Z _ {i} \in ℝ^{\ell}$) to exist uniquely in closed form, assume $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, $𝔼[\vert\eta\vert\Vert Z\Vert] \lt \infty$, and sample design nonsingularity $\det(\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}) \ne 0$ and $\det(\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}) \ne 0$ ($n \ge \max(k, \ell)$, with $𝔼[XX^{\prime}] \gt 0$ and $𝔼[ZZ^{\prime}] \gt 0$ in the population).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1007-1018; manuscript p. 437.
