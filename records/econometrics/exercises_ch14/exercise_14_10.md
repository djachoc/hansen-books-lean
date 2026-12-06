[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.10

**Depends on:** Definition (14.24 AR(2) process and companion VAR(1) form), Definition (14.26 impulse response function), Procedure (14.26 IRF calculation by recursion and companion matrix), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p))

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.10** Take the AR(2) model $Y _ {t}=\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-1}+e _ {t}$.

(a) Find expressions for the impulse responses $b _ {1}, b _ {2}, b _ {3}$ and $b _ {4}$.
(b) Let $\left(\widehat{\alpha} _ {1}, \widehat{\alpha} _ {2}\right)$ be the least squares estimator. Find an estimator of $b _ {2}$.
(c) Let $\widehat{𝑽}$ be the estimated covariance matrix for the coefficients. Use the delta method to find a $95 {\char"25}$ asymptotic confidence interval for $b _ {2}$.

**Note (printed slip).** The model equation prints $Y _ {t} = \alpha _ {1} Y _ {t-1} + \alpha _ {2} Y _ {t-1} + e _ {t}$ with lag $t-1$ repeated in the second term; for an AR(2) model read $Y _ {t} = \alpha _ {1} Y _ {t-1} + \alpha _ {2} Y _ {t-2} + e _ {t}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Read the second lag in the model equation as $Y _ {t-2}$ ($Y _ t = \alpha _ 1 Y _ {t-1} + \alpha _ 2 Y _ {t-2} + e _ t$), and for parts (b)–(c) assume causal stationarity (`Theorem 14.22`) together with the regularity conditions of `Theorem 14.30` and `Theorem 14.33` (strict stationarity, ergodicity, $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $\sigma^2 \gt 0$, $𝔼[Y _ t^4] \lt \infty$, and positive-definite score covariance ${\Sigma \gt 0}$) so $\sqrt{n}((\widehat{\alpha} _ 1, \widehat{\alpha} _ 2)' - (\alpha _ 1, \alpha _ 2)')$ is asymptotically normal and $\widehat{𝑽}$ is consistent.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2697-2701; manuscript p. 508.
