[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.5

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators), Definition (12.8 parameter identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.5** In the structural model $Y=X^{\prime} \beta+e$ with $X=\Gamma^{\prime} Z+u$ and $\Gamma$ $\ell \times k$, $\ell \geq k$, we claim that a necessary condition for $\beta$ to be identified (can be recovered from the reduced form) is $\mathop{\mathrm{rank}}\nolimits(\Gamma)=k$. Explain why this is true. That is, show that if $\mathop{\mathrm{rank}}\nolimits(\Gamma)\lt k$ then $\beta$ is not identified.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, instrument exogeneity $𝔼[Z e] = 0$, reduced-form projection orthogonality $𝔼[Zu^{\prime}] = 0$, and $𝔼[ZZ^{\prime}] \gt 0$, where identification refers to unique recovery of $\beta$ from the reduced-form parameters $(\lambda, \Gamma)$ (without imposing auxiliary parametric restrictions on the joint error covariance of $(e, u){}$).

**Note.** Asks for a proof of the necessity of $\mathop{\mathrm{rank}}\nolimits(\Gamma) = k$ for structural identification in Result (12.8 rank condition and identification of structural parameters from reduced form). Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3474-3474; manuscript p. 407.
