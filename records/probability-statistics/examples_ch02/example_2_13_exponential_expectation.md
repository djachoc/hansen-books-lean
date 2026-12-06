[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.13 exponential expectation)

**Depends on:** Definition 2.11

**Statement.**
**Example**: $f(x)=\exp (-x)$ on $x \geq 0$. We can show that $𝔼[X]=1$. Calculation takes two steps. First,

$$
    𝔼[X]=\int _ {0}^{\infty} x \exp (-x) d x.
$$

Apply integration by parts with $u=x$ and $v=\exp (-x)$. We find

$$
    𝔼[X]=\int _ {0}^{\infty} \exp (-x) d x=1.
$$

Thus $𝔼[X]=1$ as stated.

**Note (printed slip).** The text says to integrate by parts with u = x and v = exp(−x). In the formula ∫ u dv = uv − ∫ v du the factor exp(−x) dx is dv, so v = −exp(−x). The boundary term is then zero and E[X] equals the integral of exp(−x) over x ≥ 0, as displayed.

**Note (addendum).** Mathematical completion: Rigorously on $[0, \infty)$, improper integration by parts (Theorem A.21) evaluates $\lim _ {b\to\infty}(\int _ {0}^{b}xe^{-x}\thinspace dx) = \lim _ {b\to\infty}([-xe^{-x}] _ {0}^{b} + \int _ {0}^{b}e^{-x}\thinspace dx) = \lim _ {b\to\infty}(-be^{-b} + 1 - e^{-b}) = 1$, where $\lim _ {b\to\infty}be^{-b} = 0$ holds because $e^{b} \ge b^{2}/2$ for $b \gt 0$ (Definition A.10) implies $0 \lt be^{-b} \le 2/b \to 0$.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 585-597; manuscript p. 37-38.
