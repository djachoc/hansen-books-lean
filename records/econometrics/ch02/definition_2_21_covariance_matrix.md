[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.21 covariance matrix)

**Depends on:** none

**Statement.**
${ }^{10}$ The **covariance matrix** between vectors $X$ and $Z$ is $\mathop{\mathrm{cov}}\nolimits(X, Z)=𝔼\left[(X-𝔼[X])(Z-𝔼[Z])^{\prime}\right]$. The covariance matrix of the vector $X$ is var $[X]=\mathop{\mathrm{cov}}\nolimits(X, X)=𝔼\left[(X-𝔼[X])(X-𝔼[X])^{\prime}\right]$.

**Note (addendum).** Mathematical completion: For measurable random vectors $X \in ℝ^{k _ {1}}$ and $Z \in ℝ^{k _ {2}}$, all $k _ {1}k _ {2}$ entries of $\mathop{\mathrm{cov}}\nolimits(X, Z) \in ℝ^{k _ {1} \times k _ {2}}$ exist and are finite whenever $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert Z\Vert^{2} \lt \infty$ (`Result (Cauchy-Schwarz Inequality B.32)`), satisfying $\mathop{\mathrm{cov}}\nolimits(X, Z) = 𝔼[XZ^{\prime}] - 𝔼[X]𝔼[Z]^{\prime}$ and $\mathop{\mathrm{cov}}\nolimits(Z, X) = \mathop{\mathrm{cov}}\nolimits(X, Z)^{\prime}$, while $\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{cov}}\nolimits(X, X) \in ℝ^{k _ {1} \times k _ {1}}$ is symmetric positive semidefinite (`hansen_2022_probabilitystatistics :: Theorem 4.21`).

**Note.** This definition is footnote 10 to the centered projection calculation in Section 2.21, on manuscript folio 41. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2174-2174; manuscript p. 41.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
