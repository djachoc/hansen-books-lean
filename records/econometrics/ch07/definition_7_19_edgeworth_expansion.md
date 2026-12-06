[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.19 Edgeworth expansion)

**Depends on:** Definition (7.12 t-statistic)

**Statement.**
Some insight into the accuracy of the normal approximation can be obtained by an Edgeworth expansion which is a higher-order approximation to the distribution of $T$.

**Note (addendum).** Mathematical completion: Formally, a $k$-term Edgeworth expansion of $G _ {n}(x) = ℙ[T(\theta) \le x]$ is a fixed-order *asymptotic expansion* as $n \to \infty$ satisfying $\sup _ {x \in ℝ}\vert G _ {n}(x) - \Phi(x) - \sum _ {j=1}^{k} n^{-j/2}p _ {j}(x)\phi(x)\vert = o(n^{-k/2})$ (`hansen_2022_probabilitystatistics :: Definition (9.8 Edgeworth expansion)`; Hall (1992, Section 2.2)), rather than a convergent infinite series as $k \to \infty$ at fixed $n$, and at finite $n$ the truncated signed approximation need not be monotone or take values in $[0, 1]$.

**Note.** Here the expansion approximates the distribution function of the t-ratio. Section 7.19 Edgeworth Expansion. Source passage: Ch_07/Ch_07.md, lines 1214-1214; manuscript p. 186-187.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
