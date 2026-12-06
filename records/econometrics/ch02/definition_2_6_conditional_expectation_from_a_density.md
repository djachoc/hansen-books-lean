[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.6 conditional expectation from a density)

**Depends on:** Definition (2.6 conditional density), Definition (2.5 conditional expectation function)

**Statement.**
The CEF of $Y$ given $X=x$ is the expectation of the conditional density (2.5)

$$
    m(x)=𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y. \qquad (2.6)
$$

Intuitively, $m(x)$ is the expectation of $Y$ for the idealized subpopulation where the conditioning variables are fixed at $x$. When $X$ is continuously distributed this subpopulation is infinitely small.

This definition (2.6) is appropriate when the conditional density (2.5) is well defined. However, Theorem 2.13 in Section 2.31 will show that $m(x)$ can be defined for any random variables ( $Y, X$ ) so long as $𝔼\vert Y\vert\lt\infty$.

**Referenced equations:**

$$
    f _ {Y \mid X}(y \mid x)=\frac{f(y, x)}{f _ {X}(x)} . \qquad (2.5)
$$

**Note (addendum).** Mathematical completion: For (2.6) to define a finite real number at $x \in ℝ^{k}$, $x$ must lie in $S _ {X}^{\circ} := \lbrace x \in ℝ^{k} : 0 \lt f _ {X}(x) \lt \infty \text{ and } \int _ {-\infty}^{\infty} \vert y\vert f(y, x)\thinspace dy \lt \infty\rbrace$. Whenever $𝔼\vert Y\vert = \int _ {ℝ^{k}}\int _ {ℝ} \vert y\vert f(y, x)\thinspace dy\thinspace dx \lt \infty$, Tonelli's theorem (`hansen_2022_probabilitystatistics :: Theorem A.23`) implies $\int _ {ℝ} \vert y\vert f(y, x)\thinspace dy \lt \infty$ for $\lambda _ {k}$-almost every $x$ and hence $ℙ[X \in S _ {X}^{\circ}] = 1$; setting $m(x) := 0$ for $x \notin S _ {X}^{\circ}$ defines a Borel-measurable function on all of $ℝ^{k}$ that satisfies (2.57) in `Theorem 2.13` by Fubini's theorem: for every $A \in ℬ(ℝ^{k})$, $𝔼[\mathbb{1}\lbrace X \in A\rbrace m(X)] = \int _ {A \cap S _ {X}^{\circ}}\bigl(\int _ {ℝ} y\frac{f(y, x)}{f _ {X}(x)}\thinspace dy\bigr)f _ {X}(x)\thinspace dx = \int _ {A}\int _ {ℝ} yf(y, x)\thinspace dy\thinspace dx = 𝔼[\mathbb{1}\lbrace X \in A\rbrace Y]$.

**Note.** Section 2.6 Continuous Variables. Source passage: Ch_02/Ch_02.md, lines 289-297; manuscript p. 20.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
