[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.6

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model), Definition (20.13 linear functional estimator and variance), Theorem 20.8, Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.6** You estimate the polynomial regression model:

$$
    \widehat{m} _ {K}(x)=\widehat{\beta} _ {0}+\widehat{\beta} _ {1} x+\widehat{\beta} _ {2} x^{2}+\cdots+\widehat{\beta} _ {p} x^{p} .
$$

You are interested in the regression derivative $m^{\prime}(x)$ at $x$.

(a) Write out the estimator $\widehat{m} _ {K}^{\prime}(x)$ of $m^{\prime}(x)$.
(b) Is $\widehat{m} _ {K}^{\prime}(x)$ is a linear function of the coefficient estimates?
(c) Use Theorem 20.8 to obtain the asymptotic distribution of $\widehat{m} _ {K}^{\prime}(x)$.
(d) Show how to construct standard errors and confidence intervals for $\widehat{m} _ {K}^{\prime}(x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume polynomial order $p \ge 1$ (for $p = 0$, the derivative functional vector vanishes identically so $V _ {K} = 0$), evaluation at a fixed interior point $x \in \mathop{\mathrm{int}}\nolimits(S)$ where $m$ is differentiable, and i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ satisfying `Assumption 20.1` and `Assumption 20.2`. Note also the centering distinction in part (c): `Theorem 20.8` directly centers $\widehat{m} _ {K}^{\prime}(x)$ at the projection derivative $m _ {K}^{\prime}(x)$ under $\delta _ {K}^{\ast} \to 0$, whereas centering at the true derivative $m^{\prime}(x)$ additionally requires derivative undersmoothing $\sqrt{n}\vert m _ {K}^{\prime}(x) - m^{\prime}(x)\vert/V _ {K}^{1/2}(x) \to 0$ (Newey (1997, Theorem 2)).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1425-1436; manuscript p. 743.

**Note (references).** (1) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)
