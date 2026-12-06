[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.13 scaled exponential expectation)

**Depends on:** Theorem 2.5, Example (2.13 exponential expectation), Example (2.11 scaled exponential density)

**Statement.**
**Example**: $f(x)=\exp (-x)$ on $x \geq 0$. Make the transformation $Y=\lambda X$. By the linearity of expectations and our previous calculation $𝔼[X]=1$

$$
    𝔼[Y]=𝔼[\lambda X]=\lambda 𝔼[X]=\lambda .
$$

Alternatively, by transformation of variables we have previous shown that $Y$ has density $\exp (-y / \lambda) / \lambda$. By direct calculation we can show that that

$$
    𝔼[Y]=\int _ {0}^{\infty} y \exp \left(-\frac{y}{\lambda}\right) \frac{1}{\lambda} d y=\lambda.
$$

Either calculation shows that the expected value of $Y$ is $\lambda$.

**Note (addendum).** Mathematical completion: The second calculation (via the transformed density $\exp(-y/\lambda)/\lambda$ on $y \ge 0$ from `Example (2.11 scaled exponential density)`) implicitly requires ${\lambda \gt 0}$, whereas the first calculation ($𝔼[\lambda X] = \lambda 𝔼[X] = \lambda$ by Theorem 2.5) holds for every $\lambda \in ℝ$.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 633-645; manuscript p. 38.
