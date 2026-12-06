[Econometrics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.12

**Depends on:** Theorem 11.1, Theorem 11.4, Assumption 7.2, Result (Matrix Cauchy-Schwarz Inequality B.33)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.12** Prove Theorem 11.5.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

$$
    𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-} 𝔼\left[X Y^{\prime}\right] \leq 𝔼\left[Y Y^{\prime}\right] . \qquad (\text{B.33})
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: First, show that it is sufficient to show that

$$
    𝔼\left[\bar{X}^{\prime} \bar{X}\right]\left(𝔼\left[\bar{X}^{\prime} \Sigma^{-1} \bar{X}\right]\right)^{-1} 𝔼\left[\bar{X}^{\prime} \bar{X}\right] \leq 𝔼\left[\bar{X}^{\prime} \Sigma \bar{X}\right] .
$$

Second, rewrite this equation using the transformations $U=\Sigma^{1 / 2} \bar{X}$ and $V=\Sigma^{1 / 2} \bar{X}$, and then apply the matrix Cauchy-Schwarz inequality (B.33).

**Note (printed slip).** In the hint, both transformations use a positive exponent $U=\Sigma^{1/2}\bar{X}$ and $V=\Sigma^{1/2}\bar{X}$; one exponent must be negative (read $U=\Sigma^{-1/2}\bar{X}$ and $V=\Sigma^{1/2}\bar{X}$) so that $𝔼[U^{\prime}V]=𝔼[\bar{X}^{\prime}\bar{X}]$ and $𝔼[U^{\prime}U]=𝔼[\bar{X}^{\prime}\Sigma^{-1}\bar{X}]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\Sigma \gt 0}$, $𝔼\Vert\bar{X}\Vert _ {F}^{2} \lt \infty$, and $𝑸 = 𝔼[\bar{X}^{\prime}\bar{X}] \gt 0$ (along with $m$-equation `Assumption 7.2`, $𝔼[e \mid X] = 0$, and (11.8) for the asymptotic efficiency conclusion), and use the printed-slip-corrected transformation $U = \Sigma^{-1/2}\bar{X}$ and $V = \Sigma^{1/2}\bar{X}$ in the hint.

**Note.** Asks for a proof of Theorem 11.5. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1186-1186; manuscript p. 331.
