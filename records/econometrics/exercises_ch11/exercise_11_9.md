[Econometrics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.9

**Depends on:** Definition (11.7 systems GLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.9** Show that (11.16) follows from the steps described.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =\bar{X} \beta+e  \qquad (11.15)\cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e e^{\prime} \mid X\right] & =\Sigma .
    \end{aligned}
$$

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} Y _ {i}\right) . \qquad (11.16)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Sigma \in ℝ^{m \times m}$ is symmetric positive definite (${\Sigma \gt 0}$, so $\Sigma^{-1/2} \gt 0$ exists) and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}$ is nonsingular (equivalently $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$).

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1180-1180; manuscript p. 330.
