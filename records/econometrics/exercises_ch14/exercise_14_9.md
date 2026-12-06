[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.9

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial), Definition (14.26 impulse response function), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p))

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.9** Take the AR(1) model with no intercept $Y _ {t}=\alpha _ {1} Y _ {t-1}+e _ {t}$.

(a) Find the impulse response function $b _ {j}=\frac{\partial}{\partial e _ {t}} Y _ {t+j}$.
(b) Let $\widehat{\alpha} _ {1}$ be the least squares estimator of $\alpha _ {1}$. Find an estimator of $b _ {j}$.
(c) Let $s\left(\widehat{\alpha} _ {1}\right)$ be a standard error for $\widehat{\alpha} _ {1}$. Use the delta method to find a 95\% asymptotic confidence interval for $b _ {j}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\vert\alpha _ 1\vert \lt 1$ and that $(Y _ t, e _ t)$ is the causal strictly stationary ergodic $\mathop{\mathrm{AR}}\nolimits(1)$ process satisfying the regularity conditions of `Theorem 14.30` and `Theorem 14.33` ($𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $\sigma^2 \gt 0$, $𝔼[Y _ t^4] \lt \infty$, $𝔼[Y _ {t-1}^2 e _ t^2] \gt 0$) so $\sqrt{n}(\widehat{\alpha} _ 1 - \alpha _ 1)$ is asymptotically normal with consistent standard error $s(\widehat{\alpha} _ 1)$; in part (c), for horizons $j \ge 2$, non-degeneracy of the first-order delta-method normal approximation (`Theorem 6.8`) additionally requires $\alpha _ 1 \ne 0$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2691-2695; manuscript p. 508.
