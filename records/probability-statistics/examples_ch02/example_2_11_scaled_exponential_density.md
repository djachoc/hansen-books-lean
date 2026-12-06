[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.11 scaled exponential density)

**Depends on:** Theorem 2.4

**Statement.**
**Example**: $f _ {X}(x)=\exp (-x)$ for $x \geq 0$. Set $Y=\lambda X$ for some ${\lambda\gt0}$. This means $g(x)=\lambda x$. $Y$ has support $𝒴=[0, \infty)$. The function $g(x)$ is monotonically increasing with inverse function $h(y)=y / \lambda$. The Jacobian is the derivative

$$
    J(y)=\left\vert\frac{d}{d y} h(y)\right\vert=\frac{1}{\lambda} .
$$

the density of $Y$ is

$$
    f _ {Y}(y)=f _ {X}\left(g^{-1}(y)\right) J(y)=\exp \left(-\frac{y}{\lambda}\right) \frac{1}{\lambda}
$$

for $y \geq 0$. This is a valid density since

$$
    \int _ {0}^{\infty} f _ {Y}(y) d y=\int _ {0}^{\infty} \exp \left(-\frac{y}{\lambda}\right) \frac{1}{\lambda} d y=\int _ {0}^{\infty} \exp (-x) d x=1
$$

where the second equality makes the change of variables $x=y / \lambda$.

**Note (addendum).** Mathematical completion: Implicitly $f _ {X}(x) = 0$ for $x \lt 0$ and $f _ {Y}(y) = 0$ for $y \lt 0$ (`Definition (3.9 exponential distribution)`); restricting to the open $\text{probability-}{1}$ half-lines $𝒳 = 𝒴 = (0, \infty)$ ensures two-sided differentiability of $h(y) = y/\lambda$ and $F _ {X}$ in Theorem 2.4, while ${\lbrace0\rbrace}$ has Lebesgue measure zero.

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 464-482; manuscript p. 35.
