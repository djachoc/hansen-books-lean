[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.11 negative log uniform)

**Depends on:** Theorem 2.4

**Statement.**
**Example**: $f _ {X}(x)=1$ for $0 \leq x \leq 1$. Set $Y=g(X)$ where $g(x)=-\log (x)$. Since $X$ has support $[0,1]$, $Y$ has support $𝒴=(0, \infty)$. The function $g(x)$ is monotonically decreasing with inverse function

$$
    h(y)=g^{-1}(y)=\exp (-y) .
$$

Take the derivative to obtain the Jacobian:

$$
    J(y)=\left\vert\frac{d}{d y} h(y)\right\vert=\vert-\exp (-y)\vert=\exp (-y) .
$$

Notice that $f _ {X}\left(g^{-1}(y)\right)=1$ for $y \geq 0$. We find that the density of $Y$ is

$$
    f _ {Y}(y)=f _ {X}\left(g^{-1}(y)\right) J(y)=\exp (-y)
$$

for $y \geq 0$. This is the exponential density. We have shown that if $X$ is uniformly distributed, then $Y=-\log (X)$ has an exponential distribution.

**Note (addendum).** Mathematical completion: On the closed interval $[0, 1]$, $g(0) = -\log 0$ is undefined and $g(1) = 0$; restricting $X \sim U[0, 1]$ to the open interval $𝒳 = (0, 1)$ (which carries probability ${1}$ since $ℙ[X \in \lbrace0, 1\rbrace] = 0$) makes $g : (0, 1) \to (0, \infty)$ a smooth strictly decreasing bijection satisfying Theorem 2.4, and since ${\lbrace0\rbrace}$ has Lebesgue measure zero, $f _ {Y}(y) = e^{-y}$ on $y \gt 0$ and on $y \ge 0$ (zero for $y \lt 0$) define the same exponential distribution (`Result (3.9 negative log of a uniform variable)`).

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 484-502; manuscript p. 35.
