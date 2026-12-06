[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.11

**Depends on:** Definition (6.18 normal sampling model), Definition 6.7, Theorem 6.1, Theorem 6.3, Definition (6.9 population mean and variance), Theorem 5.15

**Regime.** i.i.d. univariate normal observations.

**Delivers.** Exact normal distribution of the sample mean.

**Statement.**
**Theorem 6.11** If $X _ {i}$ are i.i.d. $\mathrm{N}\left(\mu, \sigma^{2}\right)$ then $\bar{X} _ {n} \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2} / n\right)$.

**Proof.**
Consider the sample mean $\bar{X} _ {n}$. It is a linear function of the observations. Theorem 5.15 showed that linear functions of multivariate normal random vectors are normally distributed. Thus $\bar{X} _ {n}$ is normally distributed. We already know that the sample mean $\bar{X} _ {n}$ has expectation $\mu$ and variance $\sigma^{2} / n$.
We conclude that $\bar{X} _ {n}$ is distributed as $\mathrm{N}\left(\mu, \sigma^{2} / n\right)$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $\sigma^{2} \gt 0$ (also valid under the degenerate MGF convention $\mathrm{N}(\mu, 0) = \delta _ {\mu}$). To bridge from mutually independent univariate normal variables $X _ {1}, \dots, X _ {n} \sim \mathrm{N}(\mu, \sigma^{2})$ to Theorem 5.15, note that for $X = (X _ {1}, \dots, X _ {n})^{\prime} \in ℝ^{n}$ and any $t \in ℝ^{n}$, mutual independence factors the joint MGF (`Theorem 4.6` iterated over the independent scalars $t _ {i}X _ {i}$, with `Theorem 5.3` for each factor and `Theorem 5.14` identifying the product; cf. Bass (2024, Proposition 21.41) and Bass (2024, Proposition 21.45)) as $𝔼[\exp(t^{\prime}X)] = \prod _ {i=1}^{n}𝔼[\exp(t _ {i}X _ {i})] = \prod _ {i=1}^{n}\exp(\mu t _ {i} + \frac{1}{2}\sigma^{2}t _ {i}^{2}) = \exp(t^{\prime}(\mu 𝟏 _ {n}) + \frac{1}{2}t^{\prime}(\sigma^{2}𝑰 _ {n})t)$, establishing joint multivariate normality $X \sim \mathrm{N}(\mu 𝟏 _ {n}, \sigma^{2}𝑰 _ {n})$. Applying Theorem 5.15 with $𝒂 = 0$ and $𝑩 = \frac{1}{n}𝟏 _ {n}^{\prime}$ then gives $\bar{X} _ {n} = 𝑩X \sim \mathrm{N}(\mu, \sigma^{2}/n)$ (the intercept-only $k = 1$ case of `hansen_2022_econometrics :: Theorem 5.2` and `hansen_2022_econometrics :: Theorem 5.4`).

**Note.** The preceding paragraph applies normality of a linear function and identifies its mean and variance. Section 6.18 Normal Sampling Model. Source passage: Ch_06/Ch_06.md, lines 750-750; proof lines 747-748; manuscript p. 144.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1120-L1149)
