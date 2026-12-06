[Econometrics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.7

**Depends on:** Assumption 4.4, Definition (4.21 clustered regression model), Definition (4.21 clustered OLS estimator), Definition (4.21 cluster indexing and notation)

**Regime.** Independent clusters, linear conditional mean given the cluster regressors, invertible sample cross-product as used in (4.49). Inherited: Assumption 4.4.

**Delivers.** Unbiasedness of clustered OLS conditional on all regressors.

**Statement.**
**Theorem 4.7** In the clustered linear regression model (Assumption 4.4 and (4.50)) $𝔼[\widehat{\beta} \mid 𝑿]=\beta$.

**Referenced equations:**

$$
    𝔼\left[𝒆 _ {g} \mid 𝑿 _ {g}\right]=0 . \qquad (4.50)
$$

$$
    𝒀 _ {g}=𝑿 _ {g} \beta+𝒆 _ {g} \qquad (4.48)
$$

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} X _ {i g} X _ {i g}^{\prime}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} X _ {i g} Y _ {i g}\right) \cr
    & =\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒀 _ {g}\right)  \qquad (4.49)\cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) .
    \end{aligned}
$$

**Proof.**
Given (4.50) we can calculate the expectation of the OLS estimator. Substituting (4.48) into (4.49) we find

$$
    \widehat{\beta}-\beta=\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒆 _ {g}\right) .
$$

The mean of $\widehat{\beta}-\beta$ conditioning on all the regressors is

$$
    \begin{aligned}
    𝔼[\widehat{\beta}-\beta \mid 𝑿] & =\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝔼\left[𝒆 _ {g} \mid 𝑿\right]\right) \cr
    & =\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝔼\left[𝒆 _ {g} \mid 𝑿 _ {g}\right]\right) \cr
    & =0 .
    \end{aligned}
$$

The first equality holds by linearity, the second by Assumption 4.4, and the third by (4.50).

This shows that OLS is unbiased under clustering if the conditional expectation is linear.

**Note (addendum).** Mathematical completion: Exact `Mathlib` / `StatLean` hypotheses require $G \ge 1$, `Assumption 4.4`, $𝔼\Vert 𝒆 _ {g}\Vert \lt \infty$ and $𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$ a.s. (4.50) for every $g = 1, \dots, G$, restricted to the $\sigma(𝑿)$-measurable full-rank event $ℰ _ {n} = \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (assuming $ℙ(ℰ _ {n}) = 1$). Formally, for any Borel sets $B _ {h} \in ℬ(ℝ^{n _ {h} \times k})$ ($h = 1, \dots, G$), `Assumption 4.4` factors $𝔼\bigl[𝒆 _ {g}\prod _ {h=1}^{G}\mathbb{1} _ {B _ {h}}(𝑿 _ {h})\bigr] = 𝔼[𝒆 _ {g}\mathbb{1} _ {B _ {g}}(𝑿 _ {g})]\prod _ {h \ne g}ℙ(𝑿 _ {h} \in B _ {h}) = 𝟎$ by (4.50), so Dynkin's $\pi\text{-}\lambda$ theorem yields $𝔼[𝒆 _ {g} \mid 𝑿] = 𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$ a.s., and `Theorem 2.3` gives $𝔼[\widehat{\beta} - \beta \mid 𝑿] = 𝟎$ on $ℰ _ {n}$. Dropping either (4.50) (e.g. omitted within-cluster peer averages $\bar{X} _ {g}$ correlated with $X _ {i g}$) or `Assumption 4.4` (e.g. spatial spillover $𝒆 _ {g}$ correlated with $𝑿 _ {g+1}$) renders $𝔼[\widehat{\beta} \mid 𝑿] \ne \beta$.

**Note.** The calculation immediately before the box substitutes the cluster model into OLS and conditions on the full design. Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1442-1442; proof lines 1422-1440; manuscript p. 126.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L4022-L4110). Also: [`theorem_4_7`](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2807-L2934)
