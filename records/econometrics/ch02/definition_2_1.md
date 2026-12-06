[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition 2.1

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
**Definition 2.1** If $𝔼\left[Y^{2}\right]\lt\infty$, the **conditional variance** of $Y$ given $X=x$ is

$$
    \sigma^{2}(x)=\mathop{\mathrm{var}}\nolimits[Y \mid X=x]=𝔼\left[(Y-𝔼[Y \mid X=x])^{2} \mid X=x\right] .
$$

The conditional variance treated as a random variable is $\mathop{\mathrm{var}}\nolimits[Y \mid X]=\sigma^{2}(X)$.

**Note (addendum).** Mathematical completion: Under $𝔼[Y^{2}] \lt \infty$, `Result (Lyapunov's Inequality B.35)` gives $𝔼\vert Y\vert \lt \infty$, so $m(X) = 𝔼[Y \mid X] \in L^{2}(ℙ)$ (`Result (Conditional Expectation Inequality B.29)`) and $(Y - m(X))^{2} \in L^{1}(ℙ)$ (`Theorem 2.5`). Applying `Theorem 2.13` to the integrable random variable $(Y - m(X))^{2} \ge 0$ defines $\sigma^{2}(X) = \mathop{\mathrm{var}}\nolimits[Y \mid X] := 𝔼[(Y - m(X))^{2} \mid X] \in L^{1}(ℙ)$ uniquely up to $ℙ$-null sets (with $\sigma^{2}(X) \ge 0$ $ℙ$-a.s. by conditional monotonicity; Davidson (1994, Lemma 10.13)), and `Theorem 2.3` yields the companion moment formula $\mathop{\mathrm{var}}\nolimits[Y \mid X] = 𝔼[Y^{2} \mid X] - (𝔼[Y \mid X])^{2}$ $ℙ$-a.s. (`hansen_2022_probabilitystatistics :: Result (4.16 conditional variance in terms of conditional moments)`).

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 554-560; manuscript p. 26.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
