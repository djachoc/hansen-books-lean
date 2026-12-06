[Econometrics: records](../README.md) / [`exercises_ch24`](README.md)

### Exercise 24.10

**Depends on:** Definition (24.7 quantile regression error density), Theorem 24.3, Definition (24.7 quantile independence)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.10** Show (24.19).

**Referenced equations:**

$$
    𝑸 _ {\tau} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 \qquad (24.18)
$$

$$
    𝑸 _ {\tau}=𝔼\left[X X^{\prime}\right] f _ {\tau}(0) . \qquad (24.19)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\Vert X\Vert^{2} \lt \infty$ (so $𝔼[XX^{\prime}]$ is finite) and quantile independence $f _ {\tau}(0 \mid X) = f _ {\tau}(0)$ $P _ {X}$-a.s. (correcting the Section 24.7 typo $\text{"}f _ {\tau}(0 \mid x) = f _ {\tau}(e)$\", with $u \mapsto f _ {\tau}(u \mid x)$ bounded and continuous at ${0}$ so $f _ {\tau}(0) = 𝔼[f _ {\tau}(0 \mid X)]$ is uniquely defined; strict positive definiteness $𝑸 _ {\tau} \gt 0$ in (24.18) further requires $𝔼[XX^{\prime}] \gt 0$ and $f _ {\tau}(0) \gt 0$).

**Note.** Asks for a derivation of (24.19) from (24.18) under quantile independence ($f _ {\tau}(0 \mid x)=f _ {\tau}(0){}$). Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 761-761; manuscript p. 810.
