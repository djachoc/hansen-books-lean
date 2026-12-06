[Econometrics: records](../README.md) / [`exercises_ch24`](README.md)

### Exercise 24.11

**Depends on:** Definition (24.4 linear quantile regression model), Theorem 24.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.11** Show under correct specification that $\Omega _ {\tau}=𝔼\left[X X^{\prime} \psi _ {\tau}^{2}\right]$ satisfies the simplification $\Omega _ {\tau}=$ $\tau(1-\tau) 𝑸$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to correct conditional quantile specification $ℚ _ {\tau}[Y \mid X] = X^{\prime}\beta _ {\tau}$ ($P _ {X}$-a.s.) for $\tau \in (0, 1)$, assume $𝔼\Vert X\Vert^{2} \lt \infty$ (so $𝑸 = 𝔼[XX^{\prime}]$ is finite) and conditional continuity at zero $ℙ[Y = X^{\prime}\beta _ {\tau} \mid X] = 0$ $P _ {X}$-a.s. (as guaranteed by `Theorem 24.3`'s conditional density $f _ {\tau}(\cdot \mid X)$; if $Y \mid X$ has an atom at $X^{\prime}\beta _ {\tau}$, $ℙ[Y \lt X^{\prime}\beta _ {\tau} \mid X] \ne \tau$ and $\Omega _ {\tau} = \tau(1 - \tau)𝑸$ fails for ${\tau \ne 0.5}$).

**Note.** Here $𝑸=𝔼[X X^{\prime}]$. Asks for a proof of the correct-specification covariance simplification stated in Result (24.7 simplified asymptotic covariance matrices). Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 763-763; manuscript p. 810.
