[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.10 regression variance)

**Depends on:** Definition (2.8 CEF error)

**Statement.**
An important measure of the dispersion about the CEF function is the unconditional variance of the CEF error $e$. We write this as

$$
    \sigma^{2}=\mathop{\mathrm{var}}\nolimits[e]=𝔼\left[(e-𝔼[e])^{2}\right]=𝔼\left[e^{2}\right] .
$$

We can call $\sigma^{2}$ the **regression variance** or the variance of the regression error. The magnitude of $\sigma^{2}$ measures the amount of variation in $Y$ which is not "explained" or accounted for in the conditional expectation $𝔼[Y \mid X]$.

**Note (addendum).** Mathematical completion: Assumes $𝔼\vert Y\vert \lt \infty$ so $e = Y - m(X)$ exists with $𝔼[e] = 0$ (`Theorem 2.4` part 2, justifying $(e - 𝔼[e])^{2} = e^{2}$), and $\sigma^{2} = 𝔼[e^{2}] \in [0, \infty)$ is finite whenever $𝔼[Y^{2}] \lt \infty$ (`Theorem 2.5`), with $\sigma^{2} = 0$ if and only if $Y = m(X)$ $ℙ$-almost surely (`hansen_2022_probabilitystatistics :: Result (2.16 variance and degeneracy)`).

**Note.** Section 2.10 Regression Variance. Source passage: Ch_02/Ch_02.md, lines 466-470, 476-476; manuscript p. 24.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
