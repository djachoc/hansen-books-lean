[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.14

**Depends on:** Definition (6.22 multivariate normal sampling model), Definition (6.15 multivariate sample mean), Result (6.15 properties of multivariate sample means)

**Regime.** i.i.d. multivariate normal observations in m dimensions.

**Delivers.** Exact multivariate normal distribution of the sample mean.

**Statement.**
**Theorem 6.14** If $X _ {i}$ are i.i.d. $\mathrm{N}(\mu, \Sigma) \in ℝ^{m}$ then $\bar{X} _ {n} \sim \mathrm{\nobreakspace N}\left(\mu, \frac{1}{n} \Sigma\right)$.

**Proof.**
The sample mean $\bar{X} _ {n}$ is a linear function of independent normal random vectors. Therefore it is normally distributed as well.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $m \ge 1$, $\mu \in ℝ^{m}$, and symmetric positive semidefinite $\Sigma \in ℝ^{m \times m}$ (${\Sigma \gt 0}$ under Chapter 5's density convention). To supply the omitted step in the proof, stack the observations into $𝑿 = (X _ {1}^{\prime}, \dots, X _ {n}^{\prime})^{\prime} \in ℝ^{nm}$; for any $t = (t _ {1}^{\prime}, \dots, t _ {n}^{\prime})^{\prime} \in ℝ^{nm}$ ($t _ {i} \in ℝ^{m}$), mutual independence factors the joint MGF (Theorem 5.14; `Theorem 4.6` iterated over the independent scalars $t _ {i}^{\prime}X _ {i}$) as $𝔼[\exp(t^{\prime}𝑿)] = \prod _ {i=1}^{n}𝔼[\exp(t _ {i}^{\prime}X _ {i})] = \prod _ {i=1}^{n}\exp(t _ {i}^{\prime}\mu + \frac{1}{2}t _ {i}^{\prime}\Sigma t _ {i}) = \exp(t^{\prime}(𝟏 _ {n} \otimes \mu) + \frac{1}{2}t^{\prime}(𝑰 _ {n} \otimes \Sigma)t)$, so $𝑿 \sim \mathrm{N}(𝟏 _ {n} \otimes \mu,\thinspace 𝑰 _ {n} \otimes \Sigma)$ is jointly multivariate normal. Applying Theorem 5.15 (`hansen_2022_econometrics :: Theorem 5.2`) with $𝒂 = 𝟎$ and $𝑩 = \frac{1}{n}(𝟏 _ {n}^{\prime} \otimes 𝑰 _ {m})$ via Kronecker product multiplication (Magnus and Neudecker (2019, Result (Eq. 2.3))) yields $\bar{X} _ {n} = 𝑩𝑿 \sim \mathrm{N}(\mu, \frac{1}{n}\Sigma)$. For the Wishart remark immediately below the theorem (note that "Section 11.15 of *Econometrics*" corresponds to Section 11.17 in the companion volume: `hansen_2022_econometrics :: Definition 11.2`, `hansen_2022_econometrics :: Theorem 11.10`, and `hansen_2022_econometrics :: Theorem 11.12`), when $n \ge 2$ an orthogonal Helmert transformation (Gupta and Nagar (1999, Definition 3.2.1) and Gupta and Nagar (1999, Theorem 3.3.6) for $n \gt m$ and ${\Sigma \gt 0}$; for general $n \ge 2$ and ${\Sigma \ge 0}$, with $W _ {m}$ defined via $𝒀^{\prime}𝒀$, `hansen_2022_econometrics :: Definition 11.2` and `hansen_2022_econometrics :: Theorem 11.10`) establishes $(n - 1)\widehat{\Sigma} = \sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} \sim W _ {m}(n - 1, \Sigma)$ (equivalently $\widehat{\Sigma} \sim W _ {m}(n - 1, \frac{1}{n - 1}\Sigma){}$) *independent* of $\bar{X} _ {n}$, with $\widehat{\Sigma} \gt 0$ a.s. if and only if ${\Sigma \gt 0}$ and $n \gt m$ (Gupta and Nagar (1999, Theorem 3.2.1)).

**Note.** The preceding paragraph invokes normality of a linear function of independent normal random vectors. Section 6.22 Multivariate Normal Sampling. Source passage: Ch_06/Ch_06.md, lines 856-856; proof lines 854-854; manuscript p. 146.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1437-L1493)
