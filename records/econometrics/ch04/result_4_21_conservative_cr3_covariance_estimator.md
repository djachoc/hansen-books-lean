[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.21 conservative CR3 covariance estimator)

**Depends on:** Definition (4.21 CR3 covariance estimator), Assumption 4.4, Result (4.21 conditional variance of clustered OLS)

**Regime.** Independent clusters in the clustered linear regression model with cluster-deletion prediction errors defined. Inherited: Assumption 4.4.

**Delivers.** Conditional upward bias in the covariance-matrix ordering.

**Statement.**
Similarly to the heteroskedastic-robust case you can show that CR3 is a conservative estimator for $𝑽 _ {\widehat{\beta}}$ in the sense that the conditional expectation of $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR} 3}$ exceeds $𝑽 _ {\widehat{\beta}}$.

**Proof.** Not proved in source. The book says: "Similarly to the heteroskedastic-robust case you can show that CR3 is a conservative estimator"

**Note (addendum).** Mathematical completion (omitted proof of conditional Loewner conservativeness of CR3): Assume $G \ge 2$, `Assumption 4.4` (mutual independence across clusters), cluster-level strict exogeneity $𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$ a.s. (4.50) with $𝔼[\Vert 𝒆 _ {g}\Vert^{2} \mid 𝑿 _ {g}] = \mathop{\mathrm{tr}}\nolimits(\Sigma _ {g}) \lt \infty$ a.s., $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-g)}) = k$ ($\lambda _ {\max}(𝑯 _ {gg}) \lt 1$) for every $g = 1, \dots, G$ on the conditioning event. Write $\widetilde{𝒆} _ {g} = 𝒀 _ {g} - 𝑿 _ {g}\widehat{\beta} _ {(-g)} = 𝒆 _ {g} - 𝑿 _ {g}(\widehat{\beta} _ {(-g)} - \beta)$, where $\widehat{\beta} _ {(-g)} - \beta = (𝑿 _ {(-g)}'𝑿 _ {(-g)})^{-1}\sum _ {h \ne g}𝑿 _ {h}'𝒆 _ {h}$. Expanding the outer product gives $\widetilde{𝒆} _ {g}\widetilde{𝒆} _ {g}' = 𝒆 _ {g}𝒆 _ {g}' - 𝒆 _ {g}(\widehat{\beta} _ {(-g)} - \beta)'𝑿 _ {g}' - 𝑿 _ {g}(\widehat{\beta} _ {(-g)} - \beta)𝒆 _ {g}' + 𝑿 _ {g}(\widehat{\beta} _ {(-g)} - \beta)(\widehat{\beta} _ {(-g)} - \beta)'𝑿 _ {g}'$. Conditional on $𝑿$, for every $h \ne g$, `Assumption 4.4` and (4.50) yield $𝔼[𝒆 _ {g}𝒆 _ {h}' \mid 𝑿] = 𝔼[𝒆 _ {g} \mid 𝑿 _ {g}]𝔼[𝒆 _ {h} \mid 𝑿 _ {h}]' = 𝟎$ a.s. (`Result (4.21 conditional variance of clustered OLS)`), so `Theorem 2.3` annihilates both cross-terms: $𝔼[𝒆 _ {g}(\widehat{\beta} _ {(-g)} - \beta)' \mid 𝑿] = \sum _ {h \ne g}𝔼[𝒆 _ {g}𝒆 _ {h}' \mid 𝑿]𝑿 _ {h}(𝑿 _ {(-g)}'𝑿 _ {(-g)})^{-1} = 𝟎$ a.s.! Meanwhile, $𝑽 _ {\widehat{\beta} _ {(-g)}} := 𝔼[(\widehat{\beta} _ {(-g)} - \beta)(\widehat{\beta} _ {(-g)} - \beta)' \mid 𝑿] = (𝑿 _ {(-g)}'𝑿 _ {(-g)})^{-1}\bigl(\sum _ {h \ne g}𝑿 _ {h}'\Sigma _ {h}𝑿 _ {h}\bigr)(𝑿 _ {(-g)}'𝑿 _ {(-g)})^{-1} \ge 𝟎$. Therefore $𝔼[\widetilde{𝒆} _ {g}\widetilde{𝒆} _ {g}' \mid 𝑿] = \Sigma _ {g} + 𝑿 _ {g}𝑽 _ {\widehat{\beta} _ {(-g)}}𝑿 _ {g}' \ge \Sigma _ {g}$ in the Loewner order; conjugating each $g$-th term by $𝑿 _ {g}$ (`Theorem A.4` item 1), summing over $g = 1, \dots, G$, and conjugating by $(𝑿'𝑿)^{-1}$ gives the exact upward bias decomposition $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR3}} \mid 𝑿] = 𝑽 _ {\widehat{\beta}} + (𝑿'𝑿)^{-1}\bigl(\sum _ {g=1}^{G}𝑿 _ {g}'𝑿 _ {g}𝑽 _ {\widehat{\beta} _ {(-g)}}𝑿 _ {g}'𝑿 _ {g}\bigr)(𝑿'𝑿)^{-1} \ge 𝑽 _ {\widehat{\beta}}$ (cf. Efron and Stein (1981, Theorem 2); Bell and McCaffrey (2002)).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1512-1512; manuscript p. 128.

**Note (references).** (1) Bell, Robert M. and Daniel F. McCaffrey (2002): “Bias reduction in standard errors for linear regression with multi-stage samples,” *Survey Methodology*, 28, 169-181. · No DOI, ISBN or JSTOR identifier found. (2) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L3261-L3633)
