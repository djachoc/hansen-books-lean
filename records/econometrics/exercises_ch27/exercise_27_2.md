[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.2

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.2 Take the model

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    e & \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    Y & =\left\lbrace\begin{array}{cc}
    Y^{\ast} & \text { if } Y^{\ast} \leq \tau \cr
    \text { missing } & \text { if } Y^{\ast}\gt\tau
    \end{array} .\right.
    \end{aligned}
$$

In this model, we say that $Y$ is capped from above. Suppose you regress $Y$ on $X$. Is OLS consistent for $\beta$ ? Describe the nature of the effect of the mis-measured observation on the OLS estimator.

**Note (printed slip).** The display prints $\text{'}\text{missing}$ if $Y^{\ast} \gt \tau$' (truncation from above), whereas the text calls $Y$ 'capped from above' and refers to 'the mis-measured observation' (censoring/top-coding from above, $\text{'}\tau$ if $Y^{\ast} \gt \tau$').

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}^{\ast}, X _ {i}) _ {i=1}^{n}$ with conditional normality $e _ {i} \mid X _ {i} \sim \mathrm{N}(0, \sigma^{2})$ (i.e., $e _ {i} \perp X _ {i}$, omitted in the unconditional display $e \sim \mathrm{N}(0, \sigma^{2}){}$), ${\sigma \gt 0}$, $𝔼\Vert X\Vert^{2} \lt \infty$, and positive-definite regressor second-moment matrix ($𝔼[XX'] \gt 0$ under upper censoring $Y = \min(Y^{\ast}, \tau)$ as described in the prose, or $ℙ[Y^{\ast} \le \tau] \gt 0$ and $𝔼[XX' \mid Y^{\ast} \le \tau] \gt 0$ under upper truncation as printed in the display; include an intercept in $X$ when distinguishing slope bias from intercept shift).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 577-590; manuscript p. 867.
