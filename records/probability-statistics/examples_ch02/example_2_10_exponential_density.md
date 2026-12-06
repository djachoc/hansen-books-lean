[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.10 exponential density)

**Depends on:** Definition 2.9, Theorem 2.3, Result (2.10 interval probability from a density)

**Statement.**
**Example**: Exponential Distribution. $F(x)=1-\exp (-x)$ for $x \geq 0$. The density is

$$
    f(x)=\frac{d}{d x} F(x)=\frac{d}{d x}(1-\exp (-x))=\exp (-x)
$$

on $x \geq 0$, 0 elsewhere. This density function is non-negative and satisfies

$$
    \int _ {-\infty}^{\infty} f(x) d x=\int _ {0}^{\infty} \exp (-x) d x=1
$$

and so satisfies the properties of a density function. We can use it for probability calculations. For example

$$
    ℙ[1 \leq X \leq 2]=\int _ {1}^{2} \exp (-x) d x=\exp (-1)-\exp (-2) \simeq 0.23.
$$

**Note (addendum).** Mathematical completion: At the boundary point $x = 0$, $F(x)$ has left derivative $F' _ {-}(0) = 0$ and right derivative $F' _ {+}(0) = 1$, so $F$ is differentiable on $ℝ \setminus \lbrace0\rbrace$ rather than at $x = 0$; since ${\lbrace0\rbrace}$ has Lebesgue measure zero, setting $f(0) = 1$ (on $x \ge 0$) or $f(0) = 0$ (on $x \gt 0$) yields identical integrals $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ for all $x \in ℝ$.

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 359-375; manuscript p. 33.
