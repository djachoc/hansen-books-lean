[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.22 multivariate normal sampling model)

**Depends on:** Definition 6.2

**Statement.**
Let $\left\lbrace X _ {1}, X _ {2}, \ldots, X _ {n}\right\rbrace$ be a random sample from $\mathrm{N}(\mu, \Sigma) \in ℝ^{m}$. This is called the **multivariate normal sampling model**.

**Note (addendum).** Mathematical completion: Assumes $n \ge 1$, $m \ge 1$, $\mu \in ℝ^{m}$, and symmetric positive semidefinite $\Sigma \in ℝ^{m \times m}$ (${\Sigma \gt 0}$ when a Lebesgue density on $ℝ^{m}$ is required as in Definition 5.5 and Theorem 5.11). Stacking the transposed observations as rows of $𝑿 _ {\mathrm{mat}} = [X _ {1}, \dots, X _ {n}]^{\prime} \in ℝ^{n \times m}$ places $𝑿 _ {\mathrm{mat}}$ in the matrix normal model $\mathrm{N} _ {n,m}(𝟏 _ {n}\mu^{\prime}, 𝑰 _ {n} \otimes \Sigma)$ (Gupta and Nagar (1999, Definition 2.2.1) when ${\Sigma \gt 0}$; companion `hansen_2022_econometrics :: Definition (11.17 multivariate matrix normal distribution)`).

**Note.** Section 6.22 Multivariate Normal Sampling. Source passage: Ch_06/Ch_06.md, lines 852-852; manuscript p. 146.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
