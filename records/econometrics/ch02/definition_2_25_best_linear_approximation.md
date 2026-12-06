[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.25 best linear approximation)

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
We start by defining the mean-square approximation error of $X^{\prime} \beta$ to $m(X)$ as the expected squared difference between $X^{\prime} \beta$ and the conditional expectation $m(X)$

$$
    d(\beta)=𝔼\left[\left(m(X)-X^{\prime} \beta\right)^{2}\right] .
$$

The function $d(\beta)$ is a measure of the deviation of $X^{\prime} \beta$ from $m(X)$. If the two functions are identical then $d(\beta)=0$, otherwise $d(\beta)\gt0$. We can also view the mean-square difference $d(\beta)$ as a density-weighted average of the function $\left(m(X)-X^{\prime} \beta\right)^{2}$ since

$$
    d(\beta)=\int _ {ℝ^{k}}\left(m(x)-x^{\prime} \beta\right)^{2} f _ {X}(x) d x
$$

where $f _ {X}(x)$ is the marginal density of $X$.

We can then define the best linear approximation to the conditional $m(X)$ as the function $X^{\prime} \beta$ obtained by selecting $\beta$ to minimize $d(\beta)$ :

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} d(b) . \qquad (2.46)
$$

**Note (addendum).** Mathematical completion: Under `Assumption 2.1` parts 1–2, `Result (Conditional Expectation Inequality B.29)` gives $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$ and $𝔼[(X^{\prime}b)^{2}] = b^{\prime}𝑸 _ {XX}b \lt \infty$, so $d(b) = 𝔼[(m(X) - X^{\prime}b)^{2}] \in [0, \infty)$ is finite for every $b \in ℝ^{k}$. Note two measure-theoretic refinements: (1) $\text{"}d(\beta) = 0$ if the two functions are identical, otherwise $d(\beta) \gt 0$" holds modulo $ℙ _ {X}$-null sets, i.e., $d(\beta) = 0 \iff m(X) = X^{\prime}\beta$ $ℙ$-almost surely (`hansen_2022_probabilitystatistics :: Result (2.16 variance and degeneracy)`); and (2) for arbitrary regressor distributions $ℙ _ {X}$ (discrete, continuous, or mixed), $d(\beta) = \int _ {ℝ^{k}} (m(x) - x^{\prime}\beta)^{2}\thinspace dℙ _ {X}(x)$, which specializes to $\int _ {ℝ^{k}} (m(x) - x^{\prime}\beta)^{2}f _ {X}(x)\thinspace dx$ when $X$ has a Lebesgue density $f _ {X}$.

**Note.** Section 2.25 Best Linear Approximation. Source passage: Ch_02/Ch_02.md, lines 1480-1498; manuscript p. 44.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
