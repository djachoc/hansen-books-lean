[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.21 conditional variance of clustered OLS)

**Depends on:** Definition (4.21 clustered regression model), Definition (4.21 clustered OLS estimator), Assumption 4.4

**Regime.** Independent clusters with within-cluster conditional error covariance matrices and an invertible sample cross-product. Inherited: Assumption 4.4.

**Delivers.** Conditional covariance of OLS with within-cluster dependence.

**Statement.**
It follows that

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1} \Omega _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.52)
$$

**Proof.**
Now consider the covariance matrix of $\widehat{\beta}$. Let $\Sigma _ {g}=𝔼\left[𝒆 _ {g} 𝒆 _ {g}^{\prime} \mid 𝑿 _ {g}\right]$ denote the $n _ {g} \times n _ {g}$ conditional covariance matrix of the errors within the $g^{t h}$ cluster. Since the observations are independent across clusters,

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒆 _ {g}\right) \mid 𝑿\right] & =\sum _ {g=1}^{G} \mathop{\mathrm{var}}\nolimits\left[𝑿 _ {g}^{\prime} 𝒆 _ {g} \mid 𝑿 _ {g}\right] \cr
    & =\sum _ {g=1}^{G} 𝑿 _ {g}^{\prime} 𝔼\left[𝒆 _ {g} 𝒆 _ {g}^{\prime} \mid 𝑿 _ {g}\right] 𝑿 _ {g} \cr
    & =\sum _ {g=1}^{G} 𝑿 _ {g}^{\prime} \Sigma _ {g} 𝑿 _ {g} \cr
    & \stackrel{\text { def }}{=} \Omega _ {n} . \qquad (4.51)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires $G \ge 1$, `Assumption 4.4`, (4.50), $𝔼[\Vert 𝒆 _ {g}\Vert^{2} \mid 𝑿 _ {g}] = \mathop{\mathrm{tr}}\nolimits(\Sigma _ {g}) \lt \infty$ a.s. for each $g = 1, \dots, G$, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event. To justify the key additivity step in (4.51) rigorously: for any distinct clusters $g \ne g'$, mutual independence of $(𝒆 _ {g}, 𝑿 _ {g})$ and $(𝒆 _ {g'}, 𝑿 _ {g'})$ across clusters (`Assumption 4.4`) implies via product-measure factorization on $\sigma(𝑿 _ {1}, \dots, 𝑿 _ {G})$ that $𝔼[𝒆 _ {g}𝒆 _ {g'}' \mid 𝑿] = 𝔼[𝒆 _ {g} \mid 𝑿 _ {g}]𝔼[𝒆 _ {g'} \mid 𝑿 _ {g'}]' = 𝟎\cdot 𝟎' = 𝟎$ a.s. by (4.50) (whereas if cross-cluster independence fails—for instance under common macro/time shocks across clusters—omitted cross-cluster covariances $\sum _ {g \ne g'}𝑿 _ {g}'𝔼[𝒆 _ {g}𝒆 _ {g'}' \mid 𝑿]𝑿 _ {g'}$ invalidate (4.51)–(4.52); Hansen and Lee (2019, Section 2)). Thus $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \mathop{\mathrm{diag}}\nolimits(\Sigma _ {1}, \dots, \Sigma _ {G})$ is block-diagonal and `Theorem 2.3` yields $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] = (𝑿'𝑿)^{-1}\Omega _ {n}(𝑿'𝑿)^{-1} \ge 𝟎$.

**Note.** The preceding page derives the middle matrix by summing the conditional covariances of the independent cluster contributions. Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1455-1459; proof lines 1444-1453; manuscript p. 127.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2938-L3011). Also: [`result_4_21_conditional_variance_clustered_ols_of_uncorrelated`](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L3013-L3109)
