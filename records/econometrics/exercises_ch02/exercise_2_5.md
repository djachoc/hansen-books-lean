[Econometrics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.5

**Depends on:** Definition 2.2, Theorem 2.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.5** Show that $\sigma^{2}(X)$ is the best predictor of $e^{2}$ given $X$ :

(a) Write down the mean-squared error of a predictor $h(X)$ for $e^{2}$.

(b) What does it mean to be predicting $e^{2}$ ?

(c) Show that $\sigma^{2}(X)$ minimizes the mean-squared error and is thus the best predictor.

**Note (addendum).** Mathematical completion (problem hypotheses): Applying squared-error prediction (`Theorem 2.7`) to the target variable $W := e^{2}$ in parts (a) and (c) requires finite fourth moment $𝔼[Y^{4}] \lt \infty$ (equivalently $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{4}] \lt \infty$ via `Theorem 2.4` part 3 at $r = 4$) so that $𝔼[(e^{2} - \sigma^{2}(X))^{2}] \lt \infty$, with candidate predictors $h : ℝ^{k} \to ℝ$ restricted to Borel-measurable functions.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2059-2065; manuscript p. 59.
