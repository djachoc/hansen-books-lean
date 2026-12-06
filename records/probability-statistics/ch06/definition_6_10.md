[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition 6.10

**Depends on:** Definition 6.6

**Statement.**
**Definition 6.10** The **mean squared error** of an estimator $\widehat{\theta}$ for $\theta$ is

$$
    \mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]=𝔼\left[(\widehat{\theta}-\theta)^{2}\right] .
$$

**Note (addendum).** Mathematical completion: For scalar $\widehat{\theta}, \theta \in ℝ$ with $\vert\theta\vert \lt \infty$, $(\widehat{\theta} - \theta)^{2} \ge 0$ is Borel-measurable so $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] \in [0, \infty]$ always exists, and $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] \lt \infty$ if and only if $𝔼[\widehat{\theta}^{2}] \lt \infty$ (since $(\widehat{\theta} - \theta)^{2} \le 2\widehat{\theta}^{2} + 2\theta^{2}$ and $\widehat{\theta}^{2} \le 2(\widehat{\theta} - \theta)^{2} + 2\theta^{2}$). Note the two distinct multivariate extensions used in the books: `Result (6.15 properties of multivariate sample means)` defines the $m \times m$ MSE matrix $𝔼[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}]$, whereas `Definition (15.2 weighted mean squared error)` and companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)` define scalar weighted MSE $𝔼[(\widehat{\theta} - \theta)^{\prime}𝑾(\widehat{\theta} - \theta)]$.

**Note.** Section 6.11 Mean Squared Error. Source passage: Ch_06/Ch_06.md, lines 385-389; manuscript p. 137.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
