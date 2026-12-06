[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.15 multivariate sample mean)

**Depends on:** Definition 6.2, Definition 6.7

**Statement.**
Let $X \in ℝ^{m}$ be random vector and $\mu=𝔼[X] \in ℝ^{m}$ be its mean. Given a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ the moment estimator for $\mu$ is the $m \times 1$ multivariate sample mean

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}=\left(\begin{array}{c}
    \bar{X} _ {1 n} \cr
    \bar{X} _ {2 n} \cr
    \vdots \cr
    \bar{X} _ {m n}
    \end{array}\right) .
$$

We can write the estimator as $\widehat{\mu}=\bar{X} _ {n}$. In our empirical example $X _ {1}=\mathit{wage}$ and $X _ {2}=\mathit{education}$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ for $\bar{X} _ {n}$ to be defined and $𝔼\Vert X\Vert \lt \infty$ (equivalently coordinatewise integrability $𝔼\vert X _ {j}\vert \lt \infty$ for every $j = 1, \dots, m$ since $\max _ {j}\vert X _ {j}\vert \le \Vert X\Vert \le \sum _ {j=1}^{m}\vert X _ {j}\vert$, Theorem 4.23) for the population expectation $\mu = 𝔼[X] \in ℝ^{m}$ to exist (Definition 4.20; companion `hansen_2022_econometrics :: Definition (3.3 sample mean)`).

**Note.** Section 6.15 Multivariate Means. Source passage: Ch_06/Ch_06.md, lines 553-564; manuscript p. 141.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
