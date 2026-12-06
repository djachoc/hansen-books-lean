[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.3 intercept-only regression)

**Depends on:** Exercise 2.15

**Statement.**
We start with the simplest setting of the intercept-only model

$$
    \begin{aligned}
    Y & =\mu+e \cr
    𝔼[e] & =0 .
    \end{aligned}
$$

which is equivalent to the regression model with $k=1$ and $X=1$. In the intercept model $\mu=𝔼[Y]$ is the expectation of $Y$. (See Exercise 2.15.) The least squares estimator $\widehat{\mu}=\bar{Y}$ equals the sample mean as shown in equation (3.8).

**Referenced equations:**

$$
    \widehat{\beta}=\frac{\sum _ {i=1}^{n} 1 Y _ {i}}{\sum _ {i=1}^{n} 1^{2}}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}=\bar{Y}, \qquad (3.8)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the population decomposition $Y = \mu + e$ with $\mu = 𝔼[Y] \in ℝ$ and $𝔼[e] = 0$ requires $Y \in L^{1}(ℙ)$ ($𝔼\vert Y\vert \lt \infty$), while well-posedness of $\widehat{\mu} = \bar{Y} = n^{-1}\sum _ {i=1}^{n} Y _ {i}$ requires $n \ge 1$ (`hansen_2022_probabilitystatistics :: Definition 6.7`). Note that for $X \equiv 1$, the ${1 \times 1}$ design matrix $𝑿 = 𝟏 _ {n}$ deterministically satisfies $𝑿'𝑿 = n \gt 0$ for every $n \ge 1$.

**Note.** Section 4.3 Sample Mean. Source passage: Ch_04/Ch_04.md, lines 27-36; manuscript p. 99.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
