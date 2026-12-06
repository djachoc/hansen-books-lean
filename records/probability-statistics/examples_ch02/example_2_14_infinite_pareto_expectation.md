[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.14 infinite Pareto expectation)

**Depends on:** Definition 2.11

**Statement.**
**Example**: $f(x)=x^{-2}$ for $x\gt1$. This is a valid density since $\int _ {1}^{\infty} f(x) d x=\int _ {1}^{\infty} x^{-2} d x=-\left.x^{-1}\right\vert _ {1} ^{\infty}=1$. However the expectation is

$$
    𝔼[X]=\int _ {1}^{\infty} x f(x) d x=\int _ {1}^{\infty} x^{-1} d x=\left.\log (x)\right\vert _ {1} ^{\infty}=\infty .
$$

Thus the expectation is infinite. The reason is because the integral $\int _ {1}^{\infty} x^{-1} d x$ is not convergent. The density $f(x)=x^{-2}$ is a special case of the Pareto distribution, which is used to model heavy-tailed distributions.

**Note (addendum).** Mathematical completion: Implicitly $f(x) = 0$ for $x \le 1$ (`Definition (3.21 Pareto distribution)` with $\alpha = 1$). Because $X \gt 1 \gt 0$ $ℙ$-almost surely, its negative-half integral vanishes ($I _ {2} = 0$ in Definition 2.23) while $I _ {1} = +\infty$, so $𝔼[X] = +\infty$ exists as an extended real value (`MeasureTheory.lintegral`), in contrast to the Cauchy distribution where $I _ {1} = +\infty$ and $I _ {2} = -\infty$.

**Note.** Section 2.14 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 651-657; manuscript p. 39.
