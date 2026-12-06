[Econometrics: records](../README.md) / [`ch04`](../ch04.md) / part 6 of 6

### Definition (4.21 clustered OLS estimator)

**Depends on:** Definition (4.21 cluster indexing and notation)

**Statement.**
Using this notation we can write the sums over the observations using the double sum $\sum _ {g=1}^{G} \sum _ {i=1}^{n _ {g}}$. This is the sum across clusters of the sum across observations within each cluster. The OLS estimator can be written as

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} X _ {i g} X _ {i g}^{\prime}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} X _ {i g} Y _ {i g}\right) \cr
    & =\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒀 _ {g}\right)  \qquad (4.49)\cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) .
    \end{aligned}
$$

The residuals are $\widehat{e} _ {i g}=Y _ {i g}-X _ {i g}^{\prime} \widehat{\beta}$ in individual level notation and $\widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta}$ in cluster level notation.

**Note (addendum).** Mathematical completion: Well-posedness of (4.49) requires $n = \sum _ {g=1}^{G} n _ {g} \ge k \ge 1$ and full column rank of the *pooled* design matrix, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, equivalently $\sum _ {g=1}^{G}𝑿 _ {g}'𝑿 _ {g} = 𝑿'𝑿 \gt 𝟎$ (individual cluster matrices $𝑿 _ {g}'𝑿 _ {g} \ge 𝟎$ need **not** be invertible—for instance when $n _ {g} \lt k$ or when $𝑿 _ {g}$ contains cluster-invariant regressors such as $\mathit{Tracking} _ {g}$ in (4.46)).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1388-1398; manuscript p. 125.

---

### Assumption 4.4

**Depends on:** Definition (4.21 cluster indexing and notation)

**Regime.** Mutually independent clusters with known membership. Dependence may occur within each cluster.

**Statement.**
**Assumption 4.4** The clusters $\left(𝒀 _ {g}, 𝑿 _ {g}\right)$ are mutually independent across clusters $g$.

**Note (addendum).** Mathematical completion: Formally (`ProbabilityTheory.iIndepFun`), the $G$ cluster pairs $(𝒀 _ {1}, 𝑿 _ {1}), \dots, (𝒀 _ {G}, 𝑿 _ {G})$ taking values in $\prod _ {g=1}^{G}(ℝ^{n _ {g}} \times ℝ^{n _ {g} \times k})$ are mutually independent across $g = 1, \dots, G$ ($ℙ(\bigcap _ {g=1}^{G}\lbrace(𝒀 _ {g}, 𝑿 _ {g}) \in B _ {g}\rbrace) = \prod _ {g=1}^{G}ℙ((𝒀 _ {g}, 𝑿 _ {g}) \in B _ {g})$ for all Borel $B _ {g}$), notably **without** requiring identical cluster distributions or equal cluster sizes $n _ {g}$ across $g$, while strictly excluding cross-cluster, two-way, spatial, or dyadic dependence across $g \ne g'$ (Hansen and Lee (2019, Section 2)).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1402-1402; manuscript p. 125.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2795-L2803)

---

### Definition (4.21 clustered regression model)

**Depends on:** Definition (4.21 cluster indexing and notation)

**Statement.**
The model is a linear regression under the assumption

$$
    𝔼\left[𝒆 _ {g} \mid 𝑿 _ {g}\right]=0 . \qquad (4.50)
$$

This is the same as assuming that the individual errors are conditionally mean zero

$$
    𝔼\left[e _ {i g} \mid 𝑿 _ {g}\right]=0
$$

or that the conditional expectation of $𝒀 _ {g}$ given $𝑿 _ {g}$ is linear. As in the independent case equation (4.50) means that the linear regression model is correctly specified. In the clustered regression model this requires that all interaction effects within clusters have been accounted for in the specification of the individual regressors $X _ {i g}$.

**Note (addendum).** Mathematical completion: Cluster-level strict exogeneity $𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$ a.s. in (4.50) (requiring $𝔼[e _ {ig} \mid X _ {1g}, \dots, X _ {n _ {g}g}] = 0$ a.s. for every $i = 1, \dots, n _ {g}$, with $𝔼\Vert 𝒆 _ {g}\Vert \lt \infty$) is **strictly stronger** than individual-level CEF linearity $𝔼[e _ {ig} \mid X _ {ig}] = 0$: if $n _ {g} \ge 2$, $X _ {1g}, \dots, X _ {n _ {g}g} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, and $Y _ {ig} = \beta X _ {ig} + \delta\bar{X} _ {g} + u _ {ig}$ (${\delta \ne 0}$, $u _ {ig} \perp 𝑿 _ {g}$, $𝔼[u _ {i g}] = 0$), then the individual CEF $𝔼[Y _ {ig} \mid X _ {ig}] = (\beta + n _ {g}^{-1}\delta)X _ {ig}$ is linear in $X _ {i g}$ alone, yet omitting the peer mean $\bar{X} _ {g}$ yields $𝔼[Y _ {ig} - (\beta + n _ {g}^{-1}\delta)X _ {ig} \mid 𝑿 _ {g}] = \delta(\bar{X} _ {g} - n _ {g}^{-1}X _ {ig}) \ne 0$, violating (4.50).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1406-1418; manuscript p. 126.

---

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

---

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

---

### Result (4.21 Moulton variance formula)

**Depends on:** Result (4.21 conditional variance of clustered OLS)

**Regime.** Independent equal-sized clusters with equal conditional error variances, equicorrelated errors and regressors constant within each cluster. Inherited: Assumption 4.4.

**Delivers.** Exact multiplicative adjustment to the conventional OLS variance.

**Statement.**
This differs from the formula in the independent case due to the correlation between observations within clusters. The magnitude of the difference depends on the degree of correlation between observations within clusters and the number of observations within clusters. To see this, suppose that all clusters have the same number of observations $n _ {g}=N, 𝔼\left[e _ {i g}^{2} \mid 𝑿 _ {g}\right]=\sigma^{2}, 𝔼\left[e _ {i g} e _ {\ell g} \mid 𝑿 _ {g}\right]=\sigma^{2} \rho$ for $i \neq \ell$, and the regressors $X _ {i g}$ do not vary within a cluster. In this case the exact variance of the OLS estimator $\text{equals}{ }^{5}$ (after some calculations)

$$
    𝑽 _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}(1+\rho(N-1)) . \qquad (4.53)
$$

If ${\rho\gt0}$ the exact variance is appropriately a multiple $\rho N$ of the conventional formula.

${ }^{5}$ This formula is due to Moulton (1990).

**Proof.** Not proved in source. The book attributes the formula in footnote 5: “This formula is due to Moulton (1990).”

**Note (printed slip).** The sentence after (4.53) prints “the exact variance is appropriately a multiple ρN of the conventional formula”. Read “approximately”: by (4.53) the exact multiple is 1 + ρ(N − 1), which is close to ρN when ρN is large (12.75 against 12 for N = 48 and ρ = 0.25).

**Note (addendum).** Mathematical completion (omitted proof of Moulton (1990) formula (4.53) and feasibility bounds on $\rho$): Assume $G \ge k \ge 1$ clusters of identical size $n _ {g} = N \ge 1$, `Assumption 4.4`, (4.50), equicorrelated within-cluster covariance $\Sigma _ {g} = \sigma^{2}[(1 - \rho)𝑰 _ {N} + \rho 𝟏 _ {N}𝟏 _ {N}']$ ($0 \le \sigma^{2} \lt \infty$; note that positive semidefiniteness $\Sigma _ {g} \ge 𝟎$ when $\sigma^{2} \gt 0$ and $N \ge 2$ requires $-\frac{1}{N - 1} \le \rho \le 1$, because the eigenvalues of $(1 - \rho)𝑰 _ {N} + \rho 𝟏 _ {N}𝟏 _ {N}'$ are $1 - \rho$ on $\ker(𝟏 _ {N}')$ of multiplicity $N - 1$ and $1 + (N - 1)\rho$ on $\mathop{\mathrm{span}}\nolimits\lbrace 𝟏 _ {N}\rbrace$ of multiplicity ${1}$), and cluster-invariant regressors $X _ {ig} = x _ {g} \in ℝ^{k}$ for $i = 1, \dots, N$ ($𝑿 _ {g} = 𝟏 _ {N}x _ {g}'$) with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. *Proof*: First, $𝑿'𝑿 = \sum _ {g=1}^{G}𝑿 _ {g}'𝑿 _ {g} = \sum _ {g=1}^{G}x _ {g}(𝟏 _ {N}'𝟏 _ {N})x _ {g}' = N\sum _ {g=1}^{G}x _ {g}x _ {g}'$. Second, using $𝟏 _ {N}'𝑰 _ {N}𝟏 _ {N} = N$ and $𝟏 _ {N}'(𝟏 _ {N}𝟏 _ {N}')𝟏 _ {N} = N^{2}$, each cluster's score variance in (4.51) evaluates to $𝑿 _ {g}'\Sigma _ {g}𝑿 _ {g} = \sigma^{2}x _ {g}𝟏 _ {N}'[(1 - \rho)𝑰 _ {N} + \rho 𝟏 _ {N}𝟏 _ {N}']𝟏 _ {N}x _ {g}' = \sigma^{2}[N(1 - \rho) + N^{2}\rho]x _ {g}x _ {g}' = \sigma^{2}[1 + \rho(N - 1)]Nx _ {g}x _ {g}'$. Summing over $g = 1, \dots, G$ yields $\Omega _ {n} = \sigma^{2}[1 + \rho(N - 1)]\bigl(N\sum _ {g=1}^{G}x _ {g}x _ {g}'\bigr) = \sigma^{2}[1 + \rho(N - 1)] (𝑿'𝑿)$, and substituting into (4.52) cancels one $(𝑿'𝑿)$ to give $𝑽 _ {\widehat{\beta}} = \sigma^{2}[1 + \rho(N - 1)] (𝑿'𝑿)^{-1}$ (4.53) (Moulton (1990)). Remarkably, because $\mathop{\mathrm{diag}}\nolimits(\Sigma _ {1}, \dots, \Sigma _ {G})𝑿 = \sigma^{2}[1 + \rho(N - 1)]𝑿$ maps $\mathop{\mathrm{col}}\nolimits(𝑿)$ into itself, Zyskind (1967, Theorem 2) implies that **OLS is algebraically identical to exact GLS** whenever $\sigma^{2} \gt 0$ and either $N = 1$ or $-(N - 1)^{-1} \lt \rho \lt 1$ (exactly when each $\Sigma _ {g}$ is positive definite, so that GLS is defined; at $\rho = 1$ each $\Sigma _ {g} = \sigma^{2}𝟏 _ {N}𝟏 _ {N}^{\prime}$ is singular), even though conventional standard errors $\sigma(𝑿'𝑿)^{-1/2}$ understate true uncertainty whenever ${\rho \gt 0}$!

**Note.** Hansen attributes this formula to Moulton (1990) in footnote 5 and states it after “some calculations”. Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1461-1465, 1467-1467, 1948-1948; manuscript p. 127.

**Note (references).** (1) Moulton, Brent R. (1990): “An illustration of a pitfall in estimating the effects of aggregate variables on micro units,” *Review of Economics and Statistics*, 72, 334-338. · [DOI 10.2307/2109724](https://doi.org/10.2307/2109724) (2) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L3111-L3169)

---

### Definition (4.21 cluster-robust covariance estimator)

**Depends on:** Definition (4.21 clustered regression model), Definition (4.21 clustered OLS estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Statement.**
Arellano (1987) proposed a cluster-robust covariance matrix estimator which is an extension of the White estimator. Recall that the insight of the White covariance estimator is that the squared error $e _ {i}^{2}$ is unbiased for $𝔼\left[e _ {i}^{2} \mid X _ {i}\right]=\sigma _ {i}^{2}$. Similarly, with cluster dependence the matrix $𝒆 _ {g} 𝒆 _ {g}^{\prime}$ is unbiased for $𝔼\left[𝒆 _ {g} 𝒆 _ {g}^{\prime} \mid 𝑿 _ {g}\right]=\Sigma _ {g}$. This means that an unbiased estimator for (4.51) is $\widetilde{\Omega} _ {n}=\sum _ {g=1}^{G} 𝑿 _ {g}^{\prime} 𝒆 _ {g} 𝒆 _ {g}^{\prime} 𝑿 _ {g}$. This is not feasible, but we can replace the unknown errors by the OLS residuals to obtain Arellano's estimator:

$$
    \begin{aligned}
    \widehat{\Omega} _ {n} & =\sum _ {g=1}^{G} 𝑿 _ {g}^{\prime} \widehat{𝒆} _ {g} \widehat{𝒆} _ {g}^{\prime} 𝑿 _ {g} \cr
    & =\sum _ {g=1}^{G} \sum _ {i=1}^{n _ {g}} \sum _ {\ell=1}^{n _ {g}} X _ {i g} X _ {\ell g}^{\prime} \widehat{e} _ {i g} \widehat{e} _ {\ell g} \cr
    & =\sum _ {g=1}^{G}\left(\sum _ {i=1}^{n _ {g}} X _ {i g} \widehat{e} _ {i g}\right)\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \widehat{e} _ {\ell g}\right)^{\prime} . \qquad (4.54)
    \end{aligned}
$$

The three expressions in (4.54) give three equivalent formulae which could be used to calculate $\widehat{\Omega} _ {n}$. The final expression writes $\widehat{\Omega} _ {n}$ in terms of the cluster sums $\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \widehat{e} _ {\ell g}$ which is the basis for our example R and MATLAB codes shown below.

Given the expressions (4.51)-(4.52) a natural cluster covariance matrix estimator takes the form

$$
    \widehat{𝑽} _ {\widehat{\beta}}=a _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{\Omega} _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.55)
$$

where $a _ {n}$ is a possible finite-sample adjustment. The Stata `cluster` command uses

$$
    a _ {n}=\left(\frac{n-1}{n-k}\right)\left(\frac{G}{G-1}\right) . \qquad (4.56)
$$

The factor $G /(G-1)$ was derived by Chris Hansen (2007) in the context of equal-sized clusters to improve performance when the number of clusters $G$ is small. The factor $(n-1) /(n-k)$ is an *ad hoc* generalization which nests the adjustment used in (4.37) since $G=n$ implies the simplification $a _ {n}=n /(n-k)$.

**Referenced equations:**

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒆 _ {g}\right) \mid 𝑿\right] & =\sum _ {g=1}^{G} \mathop{\mathrm{var}}\nolimits\left[𝑿 _ {g}^{\prime} 𝒆 _ {g} \mid 𝑿 _ {g}\right] \cr
    & =\sum _ {g=1}^{G} 𝑿 _ {g}^{\prime} 𝔼\left[𝒆 _ {g} 𝒆 _ {g}^{\prime} \mid 𝑿 _ {g}\right] 𝑿 _ {g} \cr
    & =\sum _ {g=1}^{G} 𝑿 _ {g}^{\prime} \Sigma _ {g} 𝑿 _ {g} \cr
    & \stackrel{\text { def }}{=} \Omega _ {n} . \qquad (4.51)
    \end{aligned}
$$

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1} \Omega _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.52)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.37)
$$

**Note (addendum).** Mathematical completion (existence, exact rank bound $\le \min(k, G - 1)$, and cluster-FE rank reduction): Well-posedness of (4.55) with Stata's adjustment $a _ {n} = \frac{n-1}{n-k}\frac{G}{G-1}$ in (4.56) requires $G \ge 2$, $n \gt k \ge 1$, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (Arellano (1987)). Writing the cluster score vectors as $𝒔 _ {g} := 𝑿 _ {g}'\widehat{𝒆} _ {g} = \sum _ {i=1}^{n _ {g}}X _ {ig}\widehat{e} _ {ig} \in ℝ^{k}$ and $𝑺 := [𝒔 _ {1}, \dots, 𝒔 _ {G}] \in ℝ^{k \times G}$, we have $\widehat{\Omega} _ {n} = 𝑺𝑺' \ge 𝟎$. Crucially, the OLS normal equations (`Theorem 3.2`) force $𝑺𝟏 _ {G} = \sum _ {g=1}^{G}𝑿 _ {g}'\widehat{𝒆} _ {g} = 𝑿'\widehat{𝒆} = 𝟎$, so $𝟏 _ {G} \in \ker(𝑺) \setminus \lbrace 𝟎\rbrace$ and rank-nullity yields the **exact finite-sample rank ceiling** $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽} _ {\widehat{\beta}}) = \mathop{\mathrm{rank}}\nolimits(\widehat{\Omega} _ {n}) = \mathop{\mathrm{rank}}\nolimits(𝑺) \le \min(k,\thinspace G - 1)$! Consequently, $\widehat{𝑽} _ {\widehat{\beta}}$ is *deterministically singular* whenever $G \le k$ (and cannot invert joint Wald tests of $q \gt G - 1$ restrictions; moreover, if $G$ cluster fixed-effect dummies are included in $𝑿$, then $𝟏 _ {n _ {g}}'\widehat{𝒆} _ {g} = 0$ for every $g = 1, \dots, G$ annihilates all $G$ fixed-effect rows of $𝑺$, bounding the rank on the remaining $k _ {w} = k - G$ within-cluster slopes by $\min(k _ {w}, G - 1)$; Cameron, Gelbach, and Miller (2011, Section 2.3)). Asymptotically as $G \to \infty$, self-normalized consistency $(R _ {n}'V _ {n}R _ {n})^{-1/2}(R _ {n}'\widehat{V} _ {n}R _ {n})(R _ {n}'V _ {n}R _ {n})^{-1/2} \xrightarrow{p} 𝑰 _ {q}$ holds under the cluster-size and moment conditions of Hansen and Lee (2019, Theorem 9).

**Note.** The middle matrix uses fitted residuals. Equation (4.56) gives the small-sample factor used by Stata. Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1470-1494; manuscript p. 127.

**Note (references).** (1) Arellano, Manuel (1987): “Computing standard errors for robust within-groups estimators,” *Oxford Bulletin of Economics and Statistics*, 49, 431-434. · [DOI 10.1111/j.1468-0084.1987.mp49004006.x](https://doi.org/10.1111/j.1468-0084.1987.mp49004006.x) (2) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (3) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (4) Hansen, Christian B. (2007): “Asymptotic properties of a robust variance matrix estimator for panel data when *T* is large,” *Journal of Econometrics*, 141, 597-620. · [DOI 10.1016/j.jeconom.2006.10.009](https://doi.org/10.1016/j.jeconom.2006.10.009)

---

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

---

### Definition (4.21 CR3 covariance estimator)

**Depends on:** Definition (4.21 clustered OLS estimator), Definition (4.21 clustered regression model), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Statement.**
We then have the robust covariance matrix estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR} 3}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} \widetilde{𝒆} _ {g} \widetilde{𝒆} _ {g}^{\prime} 𝑿 _ {g}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.59)
$$

The label "CR" refers to "cluster-robust" and "CR3" refers to the analogous formula for the HC3 estimator.

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR3}}$ in (4.59) requires $G \ge 2$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-g)}) = k$ (equivalently $\lambda _ {\max}(𝑿 _ {g}(𝑿'𝑿)^{-1}𝑿 _ {g}') \lt 1$) for **every** cluster $g = 1, \dots, G$ (note that if $𝑿$ contains raw cluster fixed effects, those fixed effects must first be partialled out via `Theorem 3.5` on the within-cluster regressors, or generalized inverses used as in MacKinnon, Nielsen, and Webb (2023)). By (4.58), $\widehat{\beta} - \widehat{\beta} _ {(-g)} = (𝑿'𝑿)^{-1}𝑿 _ {g}'\widetilde{𝒆} _ {g}$, so $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR3}} = \sum _ {g=1}^{G}(\widehat{\beta} - \widehat{\beta} _ {(-g)})(\widehat{\beta} - \widehat{\beta} _ {(-g)})'$ is the exact delete-one-cluster uncentered jackknife covariance estimator (Bell and McCaffrey (2002); MacKinnon, Nielsen, and Webb (2023), whose CV3 multiplies this sum by $(G-1)/G$).

**Note.** The cluster-deletion prediction errors used here are displayed in (4.57). Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1506-1510; manuscript p. 128.

**Note (references).** (1) Bell, Robert M. and Daniel F. McCaffrey (2002): “Bias reduction in standard errors for linear regression with multi-stage samples,” *Survey Methodology*, 28, 169-181. · No DOI, ISBN or JSTOR identifier found. (2) MacKinnon, James G., Morten Ørregaard Nielsen, and Matthew D. Webb (2023): “Fast and reliable jackknife and bootstrap methods for cluster-robust inference,” *Journal of Applied Econometrics*, 38, 671-694. · [DOI 10.1002/jae.2969](https://doi.org/10.1002/jae.2969)

---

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

---

### Result (4.22 inference with few heterogeneous clusters)

**Depends on:** Assumption 4.4, Definition (4.21 cluster-robust covariance estimator)

**Regime.** Independent clusters, few clusters and heterogeneous cluster sizes. The discussion states no moment condition.

**Delivers.** A qualitative finite-sample caution for inference based on cluster-robust standard errors.

**Statement.**
Put together, if the number of clusters $G$ is small and the number of observations per cluster is highly varied then we should interpret inferential statements with a great degree of caution. Unfortunately, small $G$ with heterogeneous cluster sizes is commonplace.

**Proof.**
In many respects cluster-robust inference should be viewed similarly to heteroskedaticity-robust inference where a "cluster" in the cluster-robust case is interpreted similarly to an "observation" in the heteroskedasticity-robust case. In particular, the effective sample size should be viewed as the number of clusters, not the "sample size" $n$. This is because the cluster-robust covariance matrix estimator effectively treats each cluster as a single observation and estimates the covariance matrix based on the variation across cluster means. Hence if there are only $G=50$ clusters inference should be viewed as (at best) similar to heteroskedasticity-robust inference with $n=50$ observations. This is a bit unsettling when the number of regressors is large (say $k=20$ ) for then the covariance matrix will be estimated imprecisely.

Furthermore, most cluster-robust theory (for example, the work of Chris Hansen (2007)) assumes that the clusters are homogeneous including the assumption that the cluster sizes are all identical. This turns out to be a very important simplication. When this is violated – when, for example, cluster sizes are highly heterogeneous – the regression should be viewed as roughly equivalent to the heteroskedastic case with an extremely high degree of heteroskedasticity. Cluster sums have variances which are proportional to the cluster sizes so if the latter is heterogeneous so will be the variances of the cluster sums. This also has a large effect on finite sample inference. When clusters are heterogeneous then cluster-robust inference is similar to heteroskedasticity-robust inference with highly heteroskedastic observations.

**Note (addendum).** Mathematical completion: Formalizing this finite-sample and asymptotic caution via Hansen and Lee (2019, Assumption 2, Theorem 2, and Theorem 9) and Djogbenou, MacKinnon, and Nielsen (2019): (1) *Degrees-of-freedom & rank bottleneck*: $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽} _ {\widehat{\beta}}) \le \min(k, G - 1)$ (`Definition (4.21 cluster-robust covariance estimator)`), so $k/G$ plays the role of $k/n$ in heteroskedastic regression (`Section 4.14`), making $\widehat{𝑽} _ {\widehat{\beta}}$ singular for $G \le k$ and noisy when $k/G$ is non-negligible; and (2) *Cluster-size heterogeneity & Lindeberg failure*: Writing $\widehat{\beta} - \beta = (𝑿'𝑿)^{-1}\sum _ {g=1}^{G}𝒖 _ {g}$ ($𝒖 _ {g} = 𝑿 _ {g}'𝒆 _ {g}$), when within-cluster correlation is bounded away from zero so $\mathop{\mathrm{var}}\nolimits[c'𝒖 _ {g} \mid 𝑿 _ {g}] \asymp n _ {g}^{2}$, the multivariate Lindeberg condition (`Theorem 6.4`) requires $\max _ {1 \le g \le G} n _ {g}^{2}/\sum _ {h=1}^{G} n _ {h}^{2} \to 0$ (cf. Hansen and Lee (2019, eq. (12): $\max _ {g \le G} n _ {g}^{2}/(n\lambda _ {n}) \to 0$)): if a few large clusters account for a substantial share of $\sum _ {h=1}^{G} n _ {h}^{2}$, $\text{normal/}\chi^{2}$ approximations fail and those clusters carry high cluster leverage $𝑯 _ {g g} = 𝑿 _ {g}(𝑿'𝑿)^{-1}𝑿 _ {g}'$, severely downward-biasing unadjusted/CR1 standard errors (Carter, Schnepel, and Steigerwald (2017)).

**Note.** Informal discussion, not a derivation: the preceding paragraphs explain that the cluster-robust estimator treats each cluster as one observation, so the number of clusters and the spread of cluster sizes play the roles of sample size and heteroskedasticity. Section 4.22 Inference with Clustered Samples. Source passage: Ch_04/Ch_04.md, lines 1605-1605; proof lines 1601-1603; manuscript p. 131.

**Note (references).** (1) Carter, Andrew V., Kevin T. Schnepel, and Douglas G. Steigerwald (2017): “Asymptotic behavior of a t-test robust to cluster heterogeneity,” *Review of Economics and Statistics*, 99, 698-709. · [DOI 10.1162/rest_a_00639](https://doi.org/10.1162/rest_a_00639) (2) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (3) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (4) Hansen, Christian B. (2007): “Asymptotic properties of a robust variance matrix estimator for panel data when *T* is large,” *Journal of Econometrics*, 141, 597-620. · [DOI 10.1016/j.jeconom.2006.10.009](https://doi.org/10.1016/j.jeconom.2006.10.009)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L3637-L3876)

---

### Result (4.23 clustering level and covariance estimation)

**Depends on:** Definition (4.21 cluster-robust covariance estimator), Assumption 4.4

**Regime.** Within-group dependence and a cluster-robust variance estimator. The direction discussed for omission assumes typically positive correlation.

**Delivers.** Bias and precision implications of using finer or coarser groups.

**Statement.**
These considerations show that there is a trade-off between bias and variance in the estimation of the covariance matrix by cluster-robust methods.

**Proof.**
First, suppose cluster dependence is ignored or imposed at too fine a level (e.g. clustering by households instead of villages). Then variance estimators will be biased as they will omit covariance terms. As correlation is typically positive, this suggests that standard errors will be too small giving rise to spurious indications of significance and precision.

Second, suppose cluster dependence is imposed at too aggregate a measure (e.g. clustering by states rather than villages). This does not cause bias. But the variance estimators will contain many extra components so the precision of the covariance matrix estimator will be poor. This means that reported standard errors will be imprecise – more random – than if clustering had been less aggregate.

**Note (addendum).** Mathematical completion (exact bias–variance decomposition across nested fine vs coarse clusterings): Let a fine partition $\lbrace1, \dots, n\rbrace = \bigsqcup _ {c=1}^{C} 𝒥 _ {c}$ be nested inside a coarse partition $\lbrace1, \dots, n\rbrace = \bigsqcup _ {g=1}^{G} ℐ _ {g}$ via $ℐ _ {g} = \bigsqcup _ {c \in 𝒞 _ {g}} 𝒥 _ {c}$ ($G \lt C$), and write subcluster scores $𝒔 _ {c} := 𝑿 _ {(c)}'𝒆 _ {(c)}$, $\widehat{𝒔} _ {c} := 𝑿 _ {(c)}'\widehat{𝒆} _ {(c)}$ so $𝒔 _ {g} = \sum _ {c \in 𝒞 _ {g}}𝒔 _ {c}$ and $\widehat{𝒔} _ {g} = \sum _ {c \in 𝒞 _ {g}}\widehat{𝒔} _ {c}$. Algebraically, $\widehat{\Omega} _ {\mathrm{coarse}} = \sum _ {g=1}^{G}\widehat{𝒔} _ {g}\widehat{𝒔} _ {g}' = \widehat{\Omega} _ {\mathrm{fine}} + \sum _ {g=1}^{G}\sum _ {c \ne c' \in 𝒞 _ {g}}\widehat{𝒔} _ {c}\widehat{𝒔} _ {c'}'$ (and identically for the infeasible error-score matrices $\widetilde{\Omega} _ {\mathrm{coarse}} = \widetilde{\Omega} _ {\mathrm{fine}} + \sum _ {g=1}^{G}\sum _ {c \ne c' \in 𝒞 _ {g}}𝒔 _ {c}𝒔 _ {c'}'$). (1) *Too-fine bias*: If coarse clusters $g = 1, \dots, G$ are mutually independent (`Assumption 4.4`, $𝔼[𝒔 _ {c} \mid 𝑿] = 𝟎$) but subclusters within $g$ covary with $\Delta _ {n} := \sum _ {g=1}^{G}\sum _ {c \ne c' \in 𝒞 _ {g}}𝔼[𝒔 _ {c}𝒔 _ {c'}' \mid 𝑿] \ne 𝟎$, then $𝔼[\widetilde{\Omega} _ {\mathrm{coarse}} \mid 𝑿] = \Omega _ {n}$ whereas $𝔼[\widetilde{\Omega} _ {\mathrm{fine}} \mid 𝑿] = \Omega _ {n} - \Delta _ {n}$ (strictly downward-biased in the Loewner order whenever $\Delta _ {n} \gt 𝟎$). (2) *Too-coarse variance inflation*: Conversely, if the fine subclusters $c = 1, \dots, C$ are already mutually independent ($\Delta _ {n} = 𝟎$) with $𝔼[\Vert 𝒔 _ {c}\Vert^{4} \mid 𝑿] \lt \infty$ a.s., then $𝔼[\widetilde{\Omega} _ {\mathrm{coarse}} \mid 𝑿] = 𝔼[\widetilde{\Omega} _ {\mathrm{fine}} \mid 𝑿] = \Omega _ {n}$, yet for every $v \in ℝ^{k}$, mutual independence and zero mean of $u _ {c} := v'𝒔 _ {c}$ make $\lbrace u _ {c}^{2}\rbrace _ {c=1}^{C}$ and $\lbrace u _ {c}u _ {c'}\rbrace _ {g,\thinspace c \lt c' \in 𝒞 _ {g}}$ mutually uncorrelated conditional on $𝑿$, yielding the **exact conditional variance inflation identity** $\mathop{\mathrm{var}}\nolimits[v'\widetilde{\Omega} _ {\mathrm{coarse}}v \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[v'\widetilde{\Omega} _ {\mathrm{fine}}v \mid 𝑿] + 4\sum _ {g=1}^{G}\sum _ {\substack{c, c' \in 𝒞 _ {g} \cr c \lt c'}}\mathop{\mathrm{var}}\nolimits[v'𝒔 _ {c} \mid 𝑿]\thinspace\mathop{\mathrm{var}}\nolimits[v'𝒔 _ {c'} \mid 𝑿] \ge \mathop{\mathrm{var}}\nolimits[v'\widetilde{\Omega} _ {\mathrm{fine}}v \mid 𝑿]$ (strictly larger whenever any coarse cluster merges at least two subclusters with positive score variance, while also shrinking rank from $\le C - 1$ to $\le G - 1$).

**Note.** Informal discussion, not a derivation: the two preceding paragraphs describe the bias from clustering too finely (omitted covariance terms) and the imprecision from clustering too coarsely (extra estimated components). Section 4.23 At What Level to Cluster? Source passage: Ch_04/Ch_04.md, lines 1618-1618; proof lines 1614-1616; manuscript p. 131-132.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L3878-L4019)

---

[Previous part](part_05.md) · End of [`ch04`](../ch04.md)
