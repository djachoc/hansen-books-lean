[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.8

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.8** Take the NPIV approximating equation (20.35) and error $e _ {K}$.

(a) Does it satisfy $𝔼\left[e _ {K} \mid Z\right]=0$ ?
(b) If $L=K$ can you define $\beta _ {K}$ so that $𝔼\left[Z _ {K} e _ {K}\right]=0$ ?
(c) If $L\gt K$ does $𝔼\left[Z _ {K} e _ {K}\right]=0$ ?

**Referenced equations:**

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.35)
$$

**Note (printed slip).** Part (c) prints "If $L \gt K$ does $𝔼[Z _ K e _ K] = 0$?" where $Z _ K$ does not depend on $L$; the overidentified $L$-instrument moment condition under $L \gt K$ is $𝔼[Z _ L e _ K] = 0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X _ {K}\Vert _ {2}^{2} \lt \infty$, $𝔼\Vert Z _ {L}\Vert _ {2}^{2} \lt \infty$, $𝔼[Z _ {L}Z _ {L}^{\prime}] \gt 0$, and full column rank $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {L}X _ {K}^{\prime}]) = K$ (`Definition (20.26 NPIV model and series 2SLS estimator)`), with $m \notin \mathop{\mathrm{span}}\nolimits(X _ {K})$ allowed dynamically in general nonparametric regression. In part (c), read $𝔼[Z _ {L}e _ {K}] = 0$ as noted in `Note (printed slip)` and treat $\beta _ {K}$ as the population 2SLS pseudo-true parameter $\beta _ {K}^{\text{2SLS}} = \mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{K}}𝔼[Z _ {L}(Y - X _ {K}^{\prime}b)]^{\prime}(𝔼[Z _ {L}Z _ {L}^{\prime}])^{-1}𝔼[Z _ {L}(Y - X _ {K}^{\prime}b)]$ (or check whether *any* $\beta _ {K} \in ℝ^{K}$ can satisfy all $L$ moment conditions simultaneously for generic $m$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1440-1444; manuscript p. 743.
