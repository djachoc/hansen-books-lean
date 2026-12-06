[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition 3.1

**Depends on:** Definition (3.4 sum of squared errors)

**Statement.**
**Definition 3.1** The **least squares estimator** is $\widehat{\beta}=\underset{\beta \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} \widehat{S}(\beta)$ where $\widehat{S}(\beta)=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}$.

**Note (addendum).** Mathematical completion: Because $ℝ^{k}$ is non-compact, an `argmin` over $ℝ^{k}$ can in general be empty or multi-valued (cf. `Definition (22.1 m-estimator and criterion function)`), but for the quadratic criterion $\widehat{S}(\beta) = n^{-1}\Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2}$ ($n \ge 1$), $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{k}} \widehat{S}(\beta) = \lbrace\beta \in ℝ^{k} : 𝑿^{\prime}𝑿\beta = 𝑿^{\prime}𝒀\rbrace$ is **always nonempty** for every $(𝒀, 𝑿) \in ℝ^{n} \times ℝ^{n \times k}$ because $𝑿\beta$ ranges over the finite-dimensional closed subspace $\mathop{\mathrm{col}}\nolimits(𝑿) \subseteq ℝ^{n}$, which admits a unique closest point to $𝒀$ (Magnus and Neudecker (2019, Theorem 11.34)). The minimizer set is a singleton $\lbrace\widehat{\beta}\rbrace$ if and only if $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (`Theorem 3.1`), on which open Borel event $\lbrace\det(𝑿^{\prime}𝑿) \gt 0\rbrace$ the map $(𝒀, 𝑿) \mapsto (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ is rational and hence Borel measurable (and globally across all ranks, the minimum-Euclidean-norm least squares selector $𝑿^{-}𝒀$ via `Definition (A.6 Moore-Penrose generalized inverse)` is Borel measurable on $ℝ^{n} \times ℝ^{n \times k}$).

**Note.** The following paragraph calls the same estimator least squares (LS) and ordinary least squares (OLS). Section 3.4 Least Squares Estimator. Source passage: Ch_03/Ch_03.md, lines 118-118; manuscript p. 64.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
