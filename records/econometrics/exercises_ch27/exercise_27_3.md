[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.3

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.3 Take the model

$$
    \begin{aligned}
    & Y=X^{\prime} \beta+e \cr
    & e \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) .
    \end{aligned}
$$

Let $\widehat{\beta}$ denote the OLS estimator for $\beta$ based on an available sample.

(a) Suppose that an observation is in the sample only if $X _ {1}\gt0$ where $X _ {1}$ is an element of $X$. Is $\widehat{\beta}$ consistent for $\beta$ ? Obtain an expression for its probability limit.
(b) Suppose that an observation is in the sample only if $Y\gt0$. Is $\widehat{\beta}$ consistent for $\widehat{\beta}$ ? Obtain an expression for its probability limit.

**Note (printed slip).** Part (b) prints 'Is $\widehat{\beta}$ consistent for $\widehat{\beta}$ ?'; read 'Is $\widehat{\beta}$ consistent for $\beta$ ?'.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. draws $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with conditional normality $e _ {i} \mid X _ {i} \sim \mathrm{N}(0, \sigma^{2})$ (equivalently $e _ {i} \perp X _ {i}$, omitted from the display $e \sim \mathrm{N}(0, \sigma^{2}){}$), ${\sigma \gt 0}$, and $𝔼\Vert X\Vert^{2} \lt \infty$; in addition, assume $ℙ[X _ {1} \gt 0] \gt 0$ and $𝔼[XX' \mid X _ {1} \gt 0] \gt 0$ in part (a), and $ℙ[Y \gt 0] \gt 0$ and $𝔼[XX' \mid Y \gt 0] \gt 0$ in part (b) so that the selected-sample OLS estimators exist w.p.a. 1 and possess well-defined probability limits.

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 592-604; manuscript p. 867.
