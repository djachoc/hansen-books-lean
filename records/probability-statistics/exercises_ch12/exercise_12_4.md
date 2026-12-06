[Probability and Statistics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.4

**Depends on:** Result (12.8 principle of nested minimization)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.4** Take the function $f(x, y)=-x^{3} y+\frac{1}{2} y^{2} x^{2}+x^{4}-2 x$. You want to find the joint minimizer ( $x _ {0}, y _ {0}$ ) over $x \geq 0, y \geq 0$.

(a) Try nested minimization. Given $x$, find the minimizer of $f(x, y)$ over $y$. Write this solution as $y(x)$.

(b) Substitute $y(x)$ into $f(x, y)$. Find the minimizer $x _ {0}$.

(c) Find $y _ {0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), the inner minimization over $y$ for a given $x \ge 0$ (`Result (12.8 principle of nested minimization)`) inherits the non-negativity constraint $y \ge 0$. Note also a boundary degeneracy at $x = 0$: since $f(0, y) = 0$ for every $y \ge 0$, $\mathop{\mathrm{argmin}}\nolimits _ {y \ge 0}f(0, y) = [0, \infty)$ is set-valued rather than a unique scalar $y(0)$, whereas $y(x)$ is uniquely determined for every $x \gt 0$ and any selection $y(0) \ge 0$ (such as the continuous limit as $x \downarrow 0$) produces the same concentrated objective value $f^{\ast}(0) = \min _ {y \ge 0}f(0, y) = 0$ in part (b).

**Note.** Section 12.10 Exercises. Source passage: Ch_12/Ch_12.md, lines 810-816; manuscript p. 269-270.
