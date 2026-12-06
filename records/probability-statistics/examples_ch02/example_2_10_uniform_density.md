[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.10 uniform density)

**Depends on:** Definition 2.9, Theorem 2.3

**Statement.**
**Example**: Uniform Distribution. $F(x)=x$ for $0 \leq x \leq 1$. The density is

$$
    f(x)=\frac{d}{d x} F(x)=\frac{d}{d x} x=1
$$

on for $0 \leq x \leq 1$, 0 elsewhere. This density function is non-negative and satisfies

$$
    \int _ {-\infty}^{\infty} f(x) d x=\int _ {0}^{1} 1 d x=1
$$

and so satisfies the properties of a density function.

**Note (addendum).** Mathematical completion: Strictly speaking, $F(x)$ is not two-sided differentiable at the corners $x = 0$ ($F' _ {-}(0) = 0 \ne 1 = F' _ {+}(0){}$) and $x = 1$ ($F' _ {-}(1) = 1 \ne 0 = F' _ {+}(1){}$). Because a probability density in $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ is determined only up to Lebesgue-null sets (Definition 2.9; Bass (2024, Corollary 8.3)) and ${\lbrace0, 1\rbrace}$ has Lebesgue measure zero, setting $f(x) = 1$ on $[0, 1]$ or on $(0, 1)$ (and ${0}$ elsewhere) defines the exact same $U[0, 1]$ distribution.

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 345-357; manuscript p. 32-33.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
