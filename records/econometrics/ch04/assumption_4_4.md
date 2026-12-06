[Econometrics: records](../README.md) / [`ch04`](README.md)

### Assumption 4.4

**Depends on:** Definition (4.21 cluster indexing and notation)

**Regime.** Mutually independent clusters with known membership. Dependence may occur within each cluster.

**Statement.**
**Assumption 4.4** The clusters $\left(𝒀 _ {g}, 𝑿 _ {g}\right)$ are mutually independent across clusters $g$.

**Note (addendum).** Mathematical completion: Formally (`ProbabilityTheory.iIndepFun`), the $G$ cluster pairs $(𝒀 _ {1}, 𝑿 _ {1}), \dots, (𝒀 _ {G}, 𝑿 _ {G})$ taking values in $\prod _ {g=1}^{G}(ℝ^{n _ {g}} \times ℝ^{n _ {g} \times k})$ are mutually independent across $g = 1, \dots, G$ ($ℙ(\bigcap _ {g=1}^{G}\lbrace(𝒀 _ {g}, 𝑿 _ {g}) \in B _ {g}\rbrace) = \prod _ {g=1}^{G}ℙ((𝒀 _ {g}, 𝑿 _ {g}) \in B _ {g})$ for all Borel $B _ {g}$), notably **without** requiring identical cluster distributions or equal cluster sizes $n _ {g}$ across $g$, while strictly excluding cross-cluster, two-way, spatial, or dyadic dependence across $g \ne g'$ (Hansen and Lee (2019, Section 2)).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1402-1402; manuscript p. 125.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2795-L2803)
