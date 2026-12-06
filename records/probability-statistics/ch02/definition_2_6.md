[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.6

**Depends on:** Definition 2.4

**Statement.**
**Definition 2.6** For a discrete random variable $X$ with support $\left\lbrace\tau _ {j}\right\rbrace$, the **expectation** of $g(X)$ is

$$
    𝔼[g(X)]=\sum _ {j=1}^{\infty} g\left(\tau _ {j}\right) \pi _ {j}
$$

if the series is convergent.

**Note (addendum).** Mathematical completion: As in Definition 2.5, 'if the series is convergent' requires *absolute* convergence $\sum _ {j=1}^{\infty}\vert g(\tau _ {j})\vert\pi _ {j} \lt \infty$ (reducing to a finite sum if $𝒳$ is finite). Moreover, since $Y = g(X)$ is itself a discrete random variable whose expectation $𝔼[Y] = \sum _ {y \in 𝒴} y\thinspace\pi _ {Y}(y)$ is already defined by Definition 2.5, Definition 2.6 states the discrete Law of the Unconscious Statistician (LOTUS; `MeasureTheory.integral_map` in Mathlib, Bass (2024, Proposition 21.3), and Davidson (1994, Theorem 9.6)), whose consistency follows from Tonelli's theorem on counting measure (for the absolute sums) and Fubini's theorem (Theorem A.23, for the signed sums) together with `Result (2.4 transformed probability mass function)`: $\sum _ {y \in 𝒴}\vert y\vert\pi _ {Y}(y) = \sum _ {y \in 𝒴}\vert y\vert\sum _ {j : g(\tau _ {j}) = y}\pi _ {j} = \sum _ {j=1}^{\infty}\vert g(\tau _ {j})\vert\pi _ {j} \lt \infty$, allowing fibers $J _ {y} = \lbrace j : g(\tau _ {j}) = y\rbrace$ to be grouped without changing the sum: $\sum _ {y \in 𝒴} y\thinspace\pi _ {Y}(y) = \sum _ {y \in 𝒴}\sum _ {j \in J _ {y}} g(\tau _ {j})\pi _ {j} = \sum _ {j=1}^{\infty} g(\tau _ {j})\pi _ {j}$.

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 141-147; manuscript p. 26.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
