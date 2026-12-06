[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.4 cluster-robust covariance estimator for pooled regression)

**Depends on:** Definition (17.4 pooled regression model and estimator)

**Statement.**
In general, however, we expect the errors $e _ {i t}$ to be correlated across time $t$ for a given individual. This does not necessarily violate (17.2) but invalidates classical covariance matrix estimation. The conventional solution is to use a cluster-robust covariance matrix estimator which allows arbitrary within-cluster dependence. Cluster-robust covariance matrix estimators for pooled regression equal

$$
    \widehat{𝑽} _ {\text {pool }}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \widehat{𝒆} _ {i} \widehat{𝒆} _ {i}^{\prime} 𝑿 _ {i}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

As in (4.55) this can be multiplied by a degree-of-freedom adjustment. The adjustment used by the Stata regress command is

$$
    \widehat{𝑽} _ {\text {pool }}=\left(\frac{n-1}{n-k}\right)\left(\frac{N}{N-1}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \widehat{𝒆} _ {i} \widehat{𝒆} _ {i}^{\prime} 𝑿 _ {i}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

The pooled regression estimator with cluster-robust standard errors can be obtained using the Stata command regress cluster(id) where id indicates the individual.

**Referenced equations:**

$$
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.2)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}=a _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{\Omega} _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.55)
$$

**Note (addendum).** Mathematical completion: Both cluster-robust variance formulas require $𝑿^{\prime}𝑿 \gt 0$ (and $N \ge 2, n \gt k$ for Stata's finite-sample multiplier $\frac{n-1}{n-k}\frac{N}{N-1}$) and produce symmetric positive semidefinite matrices of rank at most $\min(k, N)$, since $\sum _ {i=1}^{N}\widehat{𝒔} _ {i}\widehat{𝒔} _ {i}^{\prime} \ge 𝟎$ for $\widehat{𝒔} _ {i} := 𝑿 _ {i}^{\prime}\widehat{𝒆} _ {i} \in ℝ^{k}$ (with $\sum _ {i=1}^{N}\widehat{𝒔} _ {i} = 𝑿^{\prime}\widehat{𝒆} = 𝟎$, so $\mathop{\mathrm{rank}}\nolimits(\sum _ {i=1}^{N}\widehat{𝒔} _ {i}\widehat{𝒔} _ {i}^{\prime}) \le \min(k, N - 1)$ whenever an intercept is included or residuals sum to zero across clusters, requiring $N \ge k + 1$ for nonsingularity). Asymptotic validity of cluster-robust Wald and $t$-inference under mutually independent clusters (Section 4.21; Liang and Zeger (1986); Hansen and Lee (2019, Theorem 9)) holds as $N \to \infty$ without assuming (17.2) or identical cluster sizes $T _ {i}$, provided $𝔼[𝑿 _ {i}^{\prime}𝒆 _ {i}] = 𝟎$, $\max _ {1 \le i \le N} T _ {i}^{2}/n \to 0$, $(\sum _ {i=1}^{N} T _ {i}^{r})^{2/r}/n \le C \lt \infty$ for some $r \ge 2$ with uniform ${2}s$-th moments $\sup _ {i,t}𝔼[\Vert X _ {it}\Vert^{2s} + \vert e _ {it}\vert^{2s}] \lt \infty$ for some $s \gt r$ (or $s = r$ with identical marginal distributions), $n^{-1}𝑿^{\prime}𝑿$ has uniformly positive minimum eigenvalue, and $\lambda _ {\min}(n^{-1}\sum _ {i=1}^{N}𝔼[𝑿 _ {i}^{\prime}𝒆 _ {i}𝒆 _ {i}^{\prime}𝑿 _ {i}]) \ge \lambda \gt 0$.

**Note.** Section 17.4 Pooled Regression. Source passage: Ch_17/Ch_17.md, lines 123-135; manuscript p. 604.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (2) Liang, Kung-Yee and Scott L. Zeger (1986): “Longitudinal data analysis using generalized linear models,” *Biometrika*, 73, 13-22. · [DOI 10.1093/biomet/73.1.13](https://doi.org/10.1093/biomet/73.1.13)
