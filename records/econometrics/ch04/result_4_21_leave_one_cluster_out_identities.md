[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.21 leave-one-cluster-out identities)

**Depends on:** Definition (4.21 clustered OLS estimator), Definition (4.21 clustered regression model)

**Regime.** Deterministic OLS algebra with an invertible design after deleting the cluster and the displayed inverses defined.

**Delivers.** Exact cluster-deletion prediction errors and OLS coefficient updates.

**Statement.**
Alternative cluster-robust covariance matrix estimators can be constructed using cluster-level prediction errors such as $\widetilde{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta} _ {(-g)}$ where $\widehat{\beta} _ {(-g)}$ is the least squares estimator omitting cluster $g$. As in Section 3.20, we can show that

$$
    \widetilde{𝒆} _ {g}=\left(𝑰 _ {n _ {g}}-𝑿 _ {g}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿 _ {g}^{\prime}\right)^{-1} \widehat{𝒆} _ {g} \qquad (4.57)
$$

and

$$
    \widehat{\beta} _ {(-g)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿 _ {g}^{\prime} \widetilde{𝒆} _ {g} . \qquad (4.58)
$$

**Proof.** Not proved in source. The book says: "As in Section 3.20, we can show that". The leave-one-observation-out analogue proved there is Theorem 3.7.

**Note (addendum).** Mathematical completion (exact invertibility equivalence and omitted proofs of (4.57) and (4.58)): Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($𝑿'𝑿 \gt 𝟎$) and define the $n _ {g} \times n _ {g}$ cluster leverage block $𝑯 _ {g g} := 𝑿 _ {g}(𝑿'𝑿)^{-1}𝑿 _ {g}'$, which satisfies $𝟎 \le 𝑯 _ {gg} \le 𝑰 _ {n _ {g}}$ as a principal submatrix of the symmetric idempotent projector $𝑷$. First, by `Result (A.6 Woodbury matrix identity)` (and Sylvester's determinant identity $\det(𝑰 _ {k} - (𝑿'𝑿)^{-1}𝑿 _ {g}'𝑿 _ {g}) = \det(𝑰 _ {n _ {g}} - 𝑯 _ {gg}){}$), the deleted-cluster Gram matrix $𝑿 _ {(-g)}'𝑿 _ {(-g)} = 𝑿'𝑿 - 𝑿 _ {g}'𝑿 _ {g}$ is invertible ($\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-g)}) = k$) **if and only if** $𝑰 _ {n _ {g}} - 𝑯 _ {g g}$ is invertible, i.e., $\lambda _ {\max}(𝑯 _ {gg}) \lt 1$ (counterexample: if $𝑿$ includes a dummy indicator specific to cluster $g$—such as cluster fixed effects—then $𝟏 _ {n _ {g}} \in \mathop{\mathrm{col}}\nolimits(𝑿 _ {g})$ satisfies $𝑯 _ {g g}𝟏 _ {n _ {g}} = 𝟏 _ {n _ {g}}$, so both $𝑿 _ {(-g)}'𝑿 _ {(-g)}$ and $𝑰 _ {n _ {g}} - 𝑯 _ {g g}$ are singular!). *Proof of (4.58) and (4.57)* (Bell and McCaffrey (2002); MacKinnon, Nielsen, and Webb (2023)): Assuming $𝑿'𝑿 \gt 𝟎$ and $\lambda _ {\max}(𝑯 _ {gg}) \lt 1$, pre-multiplying $\widehat{\beta} _ {(-g)} = (𝑿'𝑿 - 𝑿 _ {g}'𝑿 _ {g})^{-1}(𝑿'𝒀 - 𝑿 _ {g}'𝒀 _ {g})$ by $(𝑿'𝑿)^{-1}(𝑿'𝑿 - 𝑿 _ {g}'𝑿 _ {g}) = 𝑰 _ {k} - (𝑿'𝑿)^{-1}𝑿 _ {g}'𝑿 _ {g}$ gives $\widehat{\beta} _ {(-g)} - (𝑿'𝑿)^{-1}𝑿 _ {g}'𝑿 _ {g}\widehat{\beta} _ {(-g)} = (𝑿'𝑿)^{-1}𝑿'𝒀 - (𝑿'𝑿)^{-1}𝑿 _ {g}'𝒀 _ {g} = \widehat{\beta} - (𝑿'𝑿)^{-1}𝑿 _ {g}'𝒀 _ {g}$. Rearranging yields $\widehat{\beta} _ {(-g)} = \widehat{\beta} - (𝑿'𝑿)^{-1}𝑿 _ {g}'(𝒀 _ {g} - 𝑿 _ {g}\widehat{\beta} _ {(-g)}) = \widehat{\beta} - (𝑿'𝑿)^{-1}𝑿 _ {g}'\widetilde{𝒆} _ {g}$, proving **(4.58)**. Next, premultiplying (4.58) by $-𝑿 _ {g}$ and adding $𝒀 _ {g}$ gives $\widetilde{𝒆} _ {g} = 𝒀 _ {g} - 𝑿 _ {g}\widehat{\beta} _ {(-g)} = (𝒀 _ {g} - 𝑿 _ {g}\widehat{\beta}) + 𝑿 _ {g}(𝑿'𝑿)^{-1}𝑿 _ {g}'\widetilde{𝒆} _ {g} = \widehat{𝒆} _ {g} + 𝑯 _ {gg}\widetilde{𝒆} _ {g}$, whence $(𝑰 _ {n _ {g}} - 𝑯 _ {gg})\widetilde{𝒆} _ {g} = \widehat{𝒆} _ {g}$ and inverting $𝑰 _ {n _ {g}} - 𝑯 _ {g g}$ proves **(4.57)**! (Computationally, when $n _ {g} \gg k$, premultiplying $\widetilde{𝒆} _ {g} = \widehat{𝒆} _ {g} + 𝑯 _ {gg}\widetilde{𝒆} _ {g}$ by $𝑿 _ {g}'$ gives $𝑿 _ {g}'\widetilde{𝒆} _ {g} = (𝑰 _ {k} - 𝑿 _ {g}'𝑿 _ {g}(𝑿'𝑿)^{-1})^{-1}(𝑿 _ {g}'\widehat{𝒆} _ {g})$, avoiding any $n _ {g} \times n _ {g}$ inversion!)

**Note.** The book introduces the two identities by analogy with Section 3.20. Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1496-1505; manuscript p. 127-128.

**Note (references).** (1) Bell, Robert M. and Daniel F. McCaffrey (2002): “Bias reduction in standard errors for linear regression with multi-stage samples,” *Survey Methodology*, 28, 169-181. · No DOI, ISBN or JSTOR identifier found. (2) MacKinnon, James G., Morten Ørregaard Nielsen, and Matthew D. Webb (2023): “Fast and reliable jackknife and bootstrap methods for cluster-robust inference,” *Journal of Applied Econometrics*, 38, 671-694. · [DOI 10.1002/jae.2969](https://doi.org/10.1002/jae.2969)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L3171-L3259)
