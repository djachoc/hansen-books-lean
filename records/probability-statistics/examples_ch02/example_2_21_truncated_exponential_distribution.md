[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.21 truncated exponential distribution)

**Depends on:** Definition (2.21 truncated distribution)

**Statement.**
An interesting example is the exponential $F(x)=1-e^{-x / \lambda}$ with density $f(x)=\lambda^{-1} e^{-x / \lambda}$ and mean $\lambda$. The truncated density is

$$
    f(x \mid X \geq c)=\frac{\lambda^{-1} e^{-x / \lambda}}{e^{-c / \lambda}}=\lambda^{-1} e^{-(x-c) / \lambda} .
$$

This is also the expontial distribution, but shifted by $c$. The mean of this distribution is $c+\lambda$, which is the same as the original exponential distribution shifted by $c$. This is a "memoryless" property of the exponential distribution.

**Note (addendum).** Mathematical completion: Requires ${\lambda \gt 0}$ and truncation threshold $c \ge 0$ (for $c \lt 0$, $F(c) = 0$ so $1 - F(c) = 1 \ne e^{-c/\lambda}$ and truncation at $X \ge c$ leaves the original density on $[0, \infty)$ unchanged), with the truncated density supported on $x \ge c$ ($f(x \mid X \ge c) = \lambda^{-1}e^{-(x-c)/\lambda}\mathbb{1} _ {[c, \infty)}(x){}$). Substituting $u = x - c \ge 0$ verifies the stated conditional mean: $𝔼[X \mid X \ge c] = \int _ {c}^{\infty}x\lambda^{-1}e^{-(x-c)/\lambda}\thinspace dx = \int _ {0}^{\infty}(c + u)\lambda^{-1}e^{-u/\lambda}\thinspace du = c\int _ {0}^{\infty}\lambda^{-1}e^{-u/\lambda}\thinspace du + \int _ {0}^{\infty}u\lambda^{-1}e^{-u/\lambda}\thinspace du = c + \lambda$.

**Note.** Section 2.21 Truncated Distributions. Source passage: Ch_02/Ch_02.md, lines 1092-1098; manuscript p. 47.
