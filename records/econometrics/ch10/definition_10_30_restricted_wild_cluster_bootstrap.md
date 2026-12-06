[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.30 restricted wild cluster bootstrap)

**Depends on:** Definition (10.30 wild cluster bootstrap), Definition (10.29 restricted wild bootstrap)

**Statement.**
For hypothesis testing, Cameron, Gelbach and Miller (2008) recommend the **restricted wild cluster bootstrap**. For tests of $ℍ _ {0}: r(\beta)=0$ let $\widetilde{\beta}$ be a CLS or EMD estimator of $\beta$ subject to the restriction $r(\widetilde{\beta})=0$. Let $\widetilde{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widetilde{\beta}$ be the constrained cluster-level residuals. The restricted wild cluster bootstrap algorithm generates observations as

$$
    \begin{aligned}
    & 𝒀 _ {g}^{\ast}=𝑿 _ {g} \widetilde{\beta}+𝒆 _ {g}^{\ast} \cr
    & 𝒆 _ {g}^{\ast}=\widetilde{𝒆} _ {i} \xi _ {g}^{\ast} .
    \end{aligned}
$$

On each bootstrap sample the test statistic for $ℍ _ {0}$ (t-ratio, Wald, LR, or F) is applied. Since the bootstrap algorithm satisfies $ℍ _ {0}$ these statistics are centered at the hypothesized value. p-values are then calculated conventionally and used to assess the significance of the test statistic.

**Note (printed slip).** The second line of the display prints $𝒆 _ {g}^{\ast}=\widetilde{𝒆} _ {i} \xi _ {g}^{\ast}$. Read $𝒆 _ {g}^{\ast}=\widetilde{𝒆} _ {g} \xi _ {g}^{\ast}$, with $\widetilde{𝒆} _ {g}$ the constrained residual vector of cluster $g$ defined just before the display.

**Note (addendum).** Mathematical completion: Under $ℍ _ 0 : r(\beta _ 0) = \theta _ 0$, Djogbenou, MacKinnon, and Nielsen (2019, Theorem 3.1) prove first-order asymptotic validity of the restricted wild cluster bootstrap (WCR) as $G \to \infty$ under heterogeneous cluster sizes, and Djogbenou, MacKinnon, and Nielsen (2019, Theorem 5.1) give Edgeworth expansions under bounded cluster sizes (no specific refinement order follows for two-point multipliers such as Rademacher or Mammen, which violate the bootstrap Cramér condition). In the $\text{finite-}G$ simulations of MacKinnon, Nielsen, and Webb (2023), the classical restricted bootstrap WCR-C usually performs better than the unrestricted WCU-C (`Definition (10.30 wild cluster bootstrap)`), although variants built on jackknife variance estimators or jackknife bootstrap DGPs can change this ranking. Furthermore, in the **$\text{fixed-}G$ regime** ($G$ small and fixed while $n _ g \to \infty$), Canay, Santos, and Shaikh (2021, Theorem 3.1) prove that WCR with **Rademacher** multipliers ($\xi _ g^\ast \in \lbrace-1, +1\rbrace$) remains asymptotically $\text{level-}\alpha$ via sign-randomization theory provided cluster-level score vectors converge jointly to independent symmetric zero-mean normals and the tested regressors satisfy a cluster-homogeneity alignment condition (which fails for unstudentized or WCU Rademacher tests when $G$ is fixed!).

**Note.** Section 10.30 Bootstrap for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 1601-1610; manuscript p. 297.

**Note (references).** (1) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (2) Canay, Ivan A., Andres Santos, and Azeem M. Shaikh (2021): “The wild bootstrap with a “small” number of “large” clusters,” *Review of Economics and Statistics*, 103, 346-363. · [DOI 10.1162/rest_a_00887](https://doi.org/10.1162/rest_a_00887) (3) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (4) MacKinnon, James G., Morten Ørregaard Nielsen, and Matthew D. Webb (2023): “Fast and reliable jackknife and bootstrap methods for cluster-robust inference,” *Journal of Applied Econometrics*, 38, 671-694. · [DOI 10.1002/jae.2969](https://doi.org/10.1002/jae.2969)
