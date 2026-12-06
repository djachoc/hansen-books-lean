[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Definition 7.3

**Depends on:** Definition 7.2, Definition 6.6

**Statement.**
**Definition 7.3** An estimator $\widehat{\theta}$ of a parameter $\theta$ is **consistent** if $\widehat{\theta} \xrightarrow[p]{ } \theta$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Formally, consistency is a property of a sequence of estimators $(\widehat{\theta} _ {n}) _ {n \ge 1}$ indexed by sample size $n$, where each $\widehat{\theta} _ {n}$ is a Borel-measurable function of $(X _ {1}, \dots, X _ {n})$ taking values in $ℝ^{k}$ ($k \ge 1$, using `Definition (7.9 vector convergence in probability)` when $k \gt 1$), relative to a statistical model $𝒫$ and parameter map $\theta : 𝒫 \to ℝ^{k}$: $(\widehat{\theta} _ {n}) _ {n \ge 1}$ is pointwise consistent for $\theta$ on $𝒫$ if $\lim _ {n \to \infty} ℙ _ {P}[\Vert\widehat{\theta} _ {n} - \theta(P)\Vert \gt \delta] = 0$ for every ${\delta \gt 0}$ and every fixed $P \in 𝒫$ (companion `hansen_2022_econometrics :: Definition 6.3`; strictly weaker than uniform consistency $\sup _ {P \in 𝒫} ℙ _ {P}[\Vert\widehat{\theta} _ {n} - \theta(P)\Vert \gt \delta] \to 0$, as shown in `Theorem 7.9`).

**Note.** Section 7.5 Weak Law of Large Numbers. Source passage: Ch_07/Ch_07.md, lines 157-157; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
