[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.4

**Depends on:** Definition 14.4, Definition (14.10 conditional heteroskedasticity and conditional variance), Theorem 14.11, Exercise 14.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.4** Continuing the previous exercise, show that if $𝔼\left[e _ {t}^{4}\right]\lt\infty$ then

$$
    n^{-1 / 2} \sum _ {t=1}^{n}\left(e _ {t}^{2}-\sigma _ {t}^{2}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, v^{2}\right) .
$$

Express $v^{2}$ in terms of the moments of $e _ {t}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to adaptedness of $e _ t$ to $(ℱ _ t)$ and $𝔼[e _ t^4] \lt \infty$, applying the MDS Central Limit Theorem (`Theorem 14.11`) requires $(e _ t) _ {t \in ℤ}$ to be strictly stationary and ergodic with $ℱ _ t = \sigma(e _ s : s \le t)$ (or $(u _ t, ℱ _ t)$ jointly strictly stationary and ergodic), since without ergodicity a random scale mixture $e _ t = Z\varepsilon _ t$ ($𝔼[Z^4] \lt \infty$) yields a non-Gaussian limit.

**Note.** Continues Exercise 14.3 (which is UNVERIFIED as an unsolved source exercise); stationarity and ergodicity are needed to apply Theorem 14.11. Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2663-2669; manuscript p. 508.
