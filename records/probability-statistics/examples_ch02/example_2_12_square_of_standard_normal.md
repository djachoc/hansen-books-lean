[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.12 square of standard normal)

**Depends on:** Result (2.12 density of a squared variable)

**Statement.**
To further the example, suppose that $f _ {X}(x)=\frac{1}{\sqrt{2 \pi}} \exp \left(-x^{2} / 2\right)$ (the standard normal density). It follows that the density of $Y=X^{2}$ is

$$
    f _ {Y}(y)=\frac{1}{\sqrt{2 \pi y}} \exp (-y / 2)
$$

for $y \geq 0$. This is known as the chi-square density with 1 degree of freedom, written $\chi _ {1}^{2}$. We have shown that if $X$ is standard normal then $Y=X^{2}$ is $\chi _ {1}^{2}$.

**Note (addendum).** Mathematical completion: Because $(2\pi y)^{-1/2}\exp(-y/2) \to +\infty$ as $y \downarrow 0$, the $\chi _ {1}^{2}$ density formula is defined on the open half-line $y \gt 0$ (with $f _ {Y}(y) = 0$ for $y \le 0$), rather than at $y = 0$; the improper singularity $y^{-1/2}$ near ${0}$ is Lebesgue integrable since $\int _ {0}^{1}y^{-1/2}\thinspace dy = 2 \lt \infty$ and $\int _ {0}^{\infty}f _ {Y}(y)\thinspace dy = \lim _ {y\to\infty}F _ {Y}(y) - F _ {Y}(0) = 1$, matching `Definition (3.16 chi-square distribution)` at $r = 1$ via $\Gamma(1/2) = \sqrt{\pi}$ (Theorem A.28; see also Davidson (1994, Example 8.16)).

**Note.** Section 2.12 Non-Monotonic Transformations. Source passage: Ch_02/Ch_02.md, lines 554-560; manuscript p. 36.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
