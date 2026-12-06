[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.17

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.17** Suppose that for the random variables $(Y, X)$ with $X\gt0$ an economic model implies

$$
    𝔼[Y \mid X]=(\gamma+\theta X)^{1 / 2} . \qquad (4.64)
$$

A friend suggests that you estimate $\gamma$ and $\theta$ by the linear regression of $Y^{2}$ on $X$, that is, to estimate the equation

$$
    Y^{2}=\alpha+\beta X+e . \qquad (4.65)
$$

(a) Investigate your friend's suggestion. Define $u=Y-(\gamma+\theta X)^{1 / 2}$. Show that $𝔼[u \mid X]=0$ is implied by (4.64).

(b) Use $Y=(\gamma+\theta X)^{1 / 2}+u$ to calculate $𝔼\left[Y^{2} \mid X\right]$. What does this tell you about the implied equation (4.65)?

(c) Can you recover either $\gamma$ and/or $\theta$ from estimation of (4.65)? Are additional assumptions required?

(d) Is this a reasonable suggestion?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $(\gamma + \theta X)^{1/2} \in ℝ$ in (4.64) requires $ℙ(\gamma + \theta X \ge 0) = 1$ on the support of $X \gt 0$, together with $𝔼[Y^{2}] \lt \infty$, $𝔼[X^{2}] \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ so that $𝔼[Y^{2} \mid X]$ exists and the linear regression (4.65) is identified.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1845-1863; manuscript p. 136.
