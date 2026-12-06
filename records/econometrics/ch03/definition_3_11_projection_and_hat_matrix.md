[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.11 projection and hat matrix)

**Depends on:** Definition (3.10 stacked regression model), Definition (3.8 fitted value and residual)

**Statement.**
Define the matrix

$$
    𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} .
$$

The projection matrix $𝑷$ has the algebraic property that it is **idempotent**: $𝑷 𝑷=𝑷$. See Theorem 3.3.2 below. For the general properties of projection matrices see Section A.11.

The matrix $𝑷$ creates the fitted values in a least squares regression:

$$
    𝑷 𝒀=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀=𝑿 \widehat{\beta}=\widehat{𝒀} .
$$

Because of this property $𝑷$ is also known as the **hat matrix**.

**Note (addendum).** Mathematical completion: Well-posedness of $𝑷 = 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime} \in ℝ^{n \times n}$ as displayed requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. For any nonsingular reparameterization $𝒁 = 𝑿𝑪$ ($𝑪 \in ℝ^{k \times k}$, $\det 𝑪 \ne 0$), `Result (A.6 basic properties of matrix inverses)` gives $𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime} = 𝑿𝑪(𝑪^{\prime}𝑿^{\prime}𝑿𝑪)^{-1}𝑪^{\prime}𝑿^{\prime} = 𝑿𝑪𝑪^{-1}(𝑿^{\prime}𝑿)^{-1}(𝑪^{\prime})^{-1}𝑪^{\prime}𝑿^{\prime} = 𝑷$, so $𝑷$ depends only on the subspace $\mathop{\mathrm{col}}\nolimits(𝑿) \subseteq ℝ^{n}$ rather than the basis of columns (and when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑿)$ generalizes uniquely to $𝑷 = 𝑿𝑿^{-}$ via `Definition (A.6 Moore-Penrose generalized inverse)`; Magnus and Neudecker (2019, Theorem 2.7)).

**Note.** Section 3.11 Projection Matrix. Source passage: Ch_03/Ch_03.md, lines 528-532, 549-557; manuscript p. 73.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
