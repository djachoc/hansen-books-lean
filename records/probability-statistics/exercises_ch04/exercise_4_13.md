[Probability and Statistics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.13

**Depends on:** Definition 4.5, Definition 4.9, Theorem 4.24, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.13** Suppose that $X$ and $Y$ are jointly normal, i.e. they have the joint PDF:

$$
    f(x, y)=\frac{1}{2 \pi \sigma _ {X} \sigma _ {Y} \sqrt{1-\rho^{2}}} \exp \left(-\frac{1}{2\left(1-\rho^{2}\right)}\left(\frac{x^{2}}{\sigma _ {X}^{2}}-2 \frac{\rho x y}{\sigma _ {X} \sigma _ {Y}}+\frac{y^{2}}{\sigma _ {Y}^{2}}\right)\right) .
$$

(a) Derive the marginal distribution of $X$ and $Y$ and observe that both are normal distributions.

(b) Derive the conditional distribution of $Y$ given $X=x$. Observe that it is also a normal distribution.

(c) Derive the joint distribution of $(X, Z)$ where $Z=\left(Y / \sigma _ {Y}\right)-\left(\rho X / \sigma _ {X}\right)$, and then show that $X$ and $Z$ are independent.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\sigma _ {X} \gt 0$, $\sigma _ {Y} \gt 0$, and $\rho \in (-1, 1)$ ($1 - \rho^{2} \gt 0$) with $(x, y) \in ℝ^{2}$, so that the joint PDF $f(x, y)$ and transformation $Z$ are real, finite, and free of division by zero.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1667-1677; manuscript p. 111.
