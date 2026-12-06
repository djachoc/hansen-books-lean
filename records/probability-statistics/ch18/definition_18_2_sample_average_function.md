[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.2 sample average function)

**Depends on:** none

**Statement.**
Let $X _ {i} \in 𝒳 \subset ℝ^{m}$ be an i.i.d. set of random vectors, and $g(x, \theta)$ a vector function over $x \in 𝒳$ and $\theta \in ℝ^{k} \subset \Theta$. Its average is

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Note (printed slip).** The opening sentence prints $\theta \in ℝ^{k} \subset \Theta$; read $\theta \in \Theta \subset ℝ^{k}$.

**Note (addendum).** Mathematical completion: Well-posedness requires $m, k \ge 1$, a nonempty parameter set $\Theta \subset ℝ^{k}$, a codomain $ℝ^{d}$ ($d \ge 1$) for the vector function $g : 𝒳 \times \Theta \to ℝ^{d}$, and Borel measurability of $x \mapsto g(x, \theta)$ for every fixed $\theta \in \Theta$ so each $g(X _ {i}, \theta)$ and $\bar{g} _ {n}(\theta)$ is an $(\Omega, ℱ)$-measurable random vector on the underlying probability space $(\Omega, ℱ, ℙ)$ (for uncountable $\Theta$, measurability of suprema over $\theta \in \Theta$ requires additional sample-path separability or outer probability; see Definition 18.1). In the companion econometrics volume, scalar and vector sample average functions (18.1) form the sample criterion $\widehat{Q} _ {n}(\theta)$ and moment equations of M- and Z-estimators; see `hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`.

**Note.** Section 18.2 Framework. Source passage: Ch_18/Ch_18.md, lines 15-19; manuscript p. 356.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
