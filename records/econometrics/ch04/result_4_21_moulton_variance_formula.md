[Econometrics: records](../README.md) / [`ch04`](README.md)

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
