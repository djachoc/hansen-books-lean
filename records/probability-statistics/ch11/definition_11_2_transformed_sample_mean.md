[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.2 transformed sample mean)

**Depends on:** none

**Statement.**
Similarly, the expected value of any transformation $g(X)$ is $\theta=𝔼[g(X)]$. The analog estimator is

$$
    \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $g : ℝ^{m} \to ℝ^{\ell}$ to be Borel measurable (so each $g(X _ {i})$ is a random vector by `Result (6.2 transformations of an i.i.d. sample)`) and $𝔼\Vert g(X)\Vert \lt \infty$ so $\theta = 𝔼[g(X)] \in ℝ^{\ell}$ exists and is finite (cf. `hansen_2022_econometrics :: Definition (6.6 plug-in estimator)`); for identically distributed $X _ {1}, \dots, X _ {n}$ ($n \ge 1$), linearity of expectation gives $𝔼[\widehat{\theta}] = \theta$.

**Note.** Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 38-42; manuscript p. 225.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
