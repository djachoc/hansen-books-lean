[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.14

**Depends on:** Definition 4.7, Definition 4.8, Definition 4.9, Definition 4.10

**Statement.**
**Definition 4.14** The **conditional expectation** of $Y$ given $X=x$ is the expected value of the conditional distribution $F _ {Y \mid X}(y \mid x)$ and is written as $m(x)=𝔼[Y \mid X=x]$. For discrete random variables this is

$$
    𝔼[Y \mid X=x]=\frac{\sum _ {j=1}^{\infty} \tau _ {j} \pi\left(x, \tau _ {j}\right)}{\pi _ {X}(x)} .
$$

For continuous $Y$ this is

$$
    𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y.
$$

**Note (addendum).** Mathematical completion: Requires $\pi _ {X}(x) \gt 0$ in the discrete formula and $0 \lt f _ {X}(x) \lt \infty$ in the joint-density formula (or $ℙ[X = x] \gt 0$ with conditional density $f _ {Y \mid X}(\cdot \mid x)$ as in `Definition 4.8`; cf. `hansen_2022_econometrics :: Definition (2.5 conditional expectation function)` and `hansen_2022_econometrics :: Definition (2.6 conditional expectation from a density)`), together with absolute conditional integrability: $\sum _ {j=1}^{\infty} \vert\tau _ {j}\vert\pi(x, \tau _ {j}) \lt \infty$ in the discrete case and $\int _ {-\infty}^{\infty} \vert y\vert f _ {Y \mid X}(y \mid x)\thinspace dy \lt \infty$ in the $\text{continuous-}Y$ case. Whenever $𝔼\vert Y\vert \lt \infty$, Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) ensures these absolute sums/integrals are finite for every $x$ with $\pi _ {X}(x) \gt 0$ in the discrete case and for $ℙ _ {X}$-almost every $x$ in the density case (setting $m(x) := 0$ on the $ℙ _ {X}$-null set where $f _ {X}(x) \in \lbrace0, \infty\rbrace$ or $\int _ {-\infty}^{\infty} \vert y\vert f(x, y)\thinspace dy = \infty$ yields a Borel-measurable function $m : ℝ \to ℝ$ everywhere). Cases omitted here—such as discrete or mixed $Y$ given continuous $X$—are unified without density assumptions under $𝔼\vert Y\vert \lt \infty$ by `Theorem 4.26` (`hansen_2022_econometrics :: Theorem 2.13`).

**Note.** The following paragraph calls this object the conditional mean. The discrete formula sums over possible values of Y. Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 785-795; manuscript p. 94.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
