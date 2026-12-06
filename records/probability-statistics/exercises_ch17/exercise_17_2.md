[Probability and Statistics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.2

**Depends on:** Definition (17.7 asymptotic integrated mean squared error)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.2** Show that (17.11) minimizes (17.10).

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

$$
    \text { AIMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h} \qquad (17.10)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Differentiate (17.10) with respect to $h$ and set to 0. This is the first-order condition for optimization. Solve for $h$. Check the second-order condition to verify that this is a minimum.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $0 \lt R _ K \lt \infty$, and $0 \lt R(f'') \lt \infty$ (so the denominator in (17.11) is strictly positive), and minimize $\mathop{\mathrm{AIMSE}}\nolimits$ over the open half-line $h \in (0, \infty)$ (`Definition 17.3`).

**Note.** Asks for a proof of the bandwidth-minimization claim in Theorem 17.3. Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 733-733; manuscript p. 355.
