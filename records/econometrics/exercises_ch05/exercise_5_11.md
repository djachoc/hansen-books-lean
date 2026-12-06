[Econometrics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.11

**Depends on:** Definition (5.14 likelihood scores), Definition (5.5 normal regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.11** Show (5.20).

**Referenced equations:**

$$
    ℐ=\mathop{\mathrm{var}}\nolimits\left[\begin{array}{c}
    \frac{\partial}{\partial\beta}\ell(\beta,\sigma^{2})\cr
    \frac{\partial}{\partial\sigma^{2}}\ell(\beta,\sigma^{2})
    \end{array}\thinspace\middle\vert\thinspace 𝑿\right]
    =\left(\begin{array}{cc}
    \frac{1}{\sigma^{2}}𝑿^{\prime}𝑿 & 0\cr
    0 & \frac{2\sigma^{4}}{n}
    \end{array}\right) \qquad (5.20)
$$

**Note (printed slip).** Equation (5.20) as printed has $\frac{2 \sigma^{4}}{n}$ as the lower-right entry of the information matrix, which cannot be shown: the variance of the $\sigma^{2}$ score is $\frac{n}{2 \sigma^{4}}$. Read that entry as $\frac{n}{2 \sigma^{4}}$; the other three entries are as printed.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$ mutually independent observations in `Definition (5.5 normal regression model)` with $\sigma^{2} \gt 0$ (reading $\ell _ {n}(\beta, \sigma^{2})$ for $\ell(\beta, \sigma^{2})$ and $\frac{n}{2\sigma^{4}}$ for the lower-right entry of (5.20), as noted in the printed-slip remark).

**Note.** Asks for a proof of the information identity printed in (5.20). Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 733-733; manuscript p. 154.
