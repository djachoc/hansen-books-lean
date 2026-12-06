[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition 4.1

**Depends on:** none

**Statement.**
**Definition 4.1** An estimator $\widehat{\theta}$ for $\theta$ is **unbiased** if $𝔼[\widehat{\theta}]=\theta$.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 6.9`), given a statistical model $\lbrace P _ {\psi} : \psi \in \Psi\rbrace$ and parameter functional $\theta : \Psi \to ℝ^{m}$, a Borel-measurable statistic $\widehat{\theta}$ is unbiased for $\theta$ over $\Psi$ if and only if for **every** $\psi \in \Psi$, $𝔼 _ {\psi}\Vert\widehat{\theta}\Vert \lt \infty$ and $𝔼 _ {\psi}[\widehat{\theta}] = \theta(\psi)$ (universal quantification across $\Psi$ is essential: equality at a single parameter $\psi _ {0}$ holds trivially for the constant statistic $\widetilde{\theta} \equiv \theta(\psi _ {0})$ with zero variance). In conditional regression models (`Theorem 4.1`), conditional unbiasedness on $ℰ _ {n} := \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ means $𝔼 _ {\psi}[\Vert\widehat{\theta}\Vert \mid 𝑿] \lt \infty$ and $𝔼 _ {\psi}[\widehat{\theta} \mid 𝑿] = \theta(\psi)$ $P _ {\psi}$-almost surely on $ℰ _ {n}$ for all $\psi \in \Psi$.

**Note.** Section 4.3 Sample Mean. Source passage: Ch_04/Ch_04.md, lines 47-47; manuscript p. 99.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
