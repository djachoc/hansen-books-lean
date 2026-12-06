[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.6 conditional density)

**Depends on:** Definition (2.2 probability density function)

**Statement.**
In the previous sections we implicitly assumed that the conditioning variables are discrete. However, many conditioning variables are continuous. In this section, we take up this case and assume that the variables $(Y, X)$ are continuously distributed with a joint density function $f(y, x)$.

Given the joint density $f(y, x)$ the variable $x$ has the marginal density

$$
    f _ {X}(x)=\int _ {-\infty}^{\infty} f(y, x) d y.
$$

For any $x$ such that $f _ {X}(x)\gt0$ the conditional density of $Y$ given $X$ is defined as

$$
    f _ {Y \mid X}(y \mid x)=\frac{f(y, x)}{f _ {X}(x)} . \qquad (2.5)
$$

The conditional density is a renormalized slice of the joint density $f(y, x)$ holding $x$ fixed. The slice is renormalized (divided by $f _ {X}(x)$ so that it integrates to one) and is thus a density. We can visualize this by slicing the joint density function at a specific value of $x$ parallel with the $y$-axis.

**Note (addendum).** Mathematical completion: Assume $(Y, X)$ is absolutely continuous with respect to Lebesgue measure $\lambda _ {1+k}$ on $ℝ \times ℝ^{k}$ with nonnegative Borel joint density $f \in L^{1}(ℝ \times ℝ^{k})$ satisfying $\int _ {ℝ^{k}}\int _ {ℝ} f(y, x)\thinspace dy\thinspace dx = 1$ (`hansen_2022_probabilitystatistics :: Definition 4.9`). By Tonelli's theorem (`hansen_2022_probabilitystatistics :: Theorem A.23`), $f _ {X}(x) = \int _ {-\infty}^{\infty} f(y, x)\thinspace dy \in [0, \infty]$ is Borel-measurable with $\int _ {ℝ^{k}} f _ {X}(x)\thinspace dx = 1$, so $\lambda _ {k}(\lbrace f _ {X} = \infty\rbrace) = 0$ and $ℙ[f _ {X}(X) = 0] = \int _ {\lbrace f _ {X} = 0\rbrace} f _ {X}(x)\thinspace dx = 0$. For $y \mapsto f _ {Y \mid X}(y \mid x) = f(y, x)/f _ {X}(x)$ to be a valid probability density integrating to ${1}$, $x$ must belong to $S _ {X} := \lbrace x \in ℝ^{k} : 0 \lt f _ {X}(x) \lt \infty\rbrace$ (excluding both $f _ {X}(x) = 0$ and $f _ {X}(x) = \infty$, with $ℙ[X \in S _ {X}] = 1$; setting $f _ {Y \mid X}(\cdot \mid x)$ to an arbitrary reference density outside $S _ {X}$ yields a global Markov kernel). Note also the Borel–Kolmogorov paradox: conditioning on a probability-zero slice $\lbrace X = x\rbrace$ depends on the random map $X$, not on the null event $\lbrace X = x\rbrace$ alone.

**Note.** Section 2.6 Continuous Variables. Source passage: Ch_02/Ch_02.md, lines 264-264, 268-278, 280-280; manuscript p. 19.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
