[Econometrics: records](../README.md) / [`ch06`](README.md)

### Definition 6.3

**Depends on:** Definition 6.1

**Statement.**
**Definition 6.3** An estimator $\widehat{\theta}$ of $\theta$ is **consistent** if $\widehat{\theta} \xrightarrow[p]{ } \theta$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Formally, consistency is a property of a sample-size-indexed sequence of Borel-measurable estimators $\widehat{\theta} _ {n} = T _ {n}(Y _ {1}, \dots, Y _ {n}) \in ℝ^{q}$ ($n \ge 1$, $q \ge 1$) relative to a statistical model $𝒫$ and parameter map $\theta : 𝒫 \to ℝ^{q}$: $(\widehat{\theta} _ {n}) _ {n \ge 1}$ is consistent for $\theta$ on $𝒫$ if $\lim _ {n \to \infty} ℙ _ {P}[\Vert\widehat{\theta} _ {n} - \theta(P)\Vert \gt \delta] = 0$ for every ${\delta \gt 0}$ and every fixed $P \in 𝒫$ (cf. `hansen_2022_probabilitystatistics :: Definition 7.3`; pointwise consistency for each $P \in 𝒫$ is strictly weaker than uniform consistency $\sup _ {P \in 𝒫} ℙ _ {P}[\Vert\widehat{\theta} _ {n} - \theta(P)\Vert \gt \delta] \to 0$, which fails even for $\bar{Y}$ over the class of finite-mean distributions by `hansen_2022_probabilitystatistics :: Theorem 7.9`).

**Note.** Section 6.3 Weak Law of Large Numbers. Source passage: Ch_06/Ch_06.md, lines 39-39; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
