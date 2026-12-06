[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 1 of 12

### Definition (17.1 panel data)

**Depends on:** none

**Statement.**
Economists traditionally use the term **panel data** to refer to data structures consisting of observations on individuals for multiple time periods. Other fields such as statistics typically call this structure **longitudinal data**. The observed "individuals" can be, for example, people, households, workers, firms, schools, production plants, industries, regions, states, or countries. The distinguishing feature relative to cross-sectional data sets is the presence of multiple observations for each individual. More broadly, panel data methods can be applied to any context with cluster-type dependence.

**Note (addendum).** Mathematical completion: Formally, on a probability space $(\Omega, ℱ, ℙ)$, a panel (longitudinal) sample is an indexed family of random elements $\lbrace W _ {it} : i \in \lbrace1, \dots, N\rbrace,\thinspace t \in S _ {i}\rbrace$ partitioning the $n = \sum _ {i=1}^{N} \vert S _ {i}\vert$ observations into $N$ individual clusters $𝑾 _ {i} := (W _ {it}) _ {t \in S _ {i}}$ (`Definition (4.21 cluster indexing and notation)`). Micro-panel asymptotic theory in this chapter maintains mutual independence of $\lbrace 𝑾 _ {1}, \dots, 𝑾 _ {N}\rbrace$ across individuals $i$ as $N \to \infty$ while leaving temporal dependence across $t \in S _ {i}$ within each cluster $𝑾 _ {i}$ unrestricted (Hansen and Lee (2019, Section 2)); in macro panels where common aggregate shocks induce cross-unit dependence across $i$, one-way individual clustering is invalid unless common shocks are absorbed by time effects (Section 17.27) or spatial/time-series HAC methods (such as Driscoll and Kraay (1998)) are used.

**Note.** Section 17.1 Introduction. Source passage: Ch_17/Ch_17.md, lines 7-7; manuscript p. 601.

**Note (references).** (1) Driscoll, John C. and Aart C. Kraay (1998): “Consistent covariance matrix estimation with spatially dependent panel data,” *The Review of Economics and Statistics*, 80, 549-560. · [DOI 10.1162/003465398557825](https://doi.org/10.1162/003465398557825) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Definition (17.2 balanced and unbalanced panel data)

**Depends on:** Definition (17.1 panel data)

**Statement.**
It is typical to index observations by both the individual $i$ and the time period $t$, thus $Y _ {i t}$ denotes a variable for individual $i$ in period $t$. We index individuals as $i=1, \ldots, N$ and time periods as $t=1, \ldots T$. Thus $N$ is the number of individuals in the panel and $T$ is the number of time series periods.

Panel data sets can involve data at any time series frequency though the typical application involves annual data. The observations in a data set will be indexed by calendar time which for the case of annual observations is the year. For notational convenience it is customary to denote the time periods as $t=$ $1, \ldots, T$, so that $t=1$ is the first time period observed and $T$ is the final time period.

When observations are available on all individuals for the same time periods we say that the panel is **balanced**. In this case there are an equal number $T$ of observations for each individual and the total number of observations is $n=N T$.

When different time periods are available for the individuals in the sample we say that the panel is **unbalanced**. This is the most common type of panel data set. It does not pose a problem for applications but does make the notation cumbersome and also complicates computer programming.

For unbalanced panels the time index $t=1, \ldots, T$ denotes the full set of time periods. For example, in the data set Invest1993 there are observations for the years 1960 through 1991, so the total number of time periods is $T=32$. Each individual is observed for a subset of $T _ {i}$ periods. The set of time periods for individual $i$ is denoted as $S _ {i}$ so that individual-specific sums (over time periods) are written as $\sum _ {t \in S _ {i}}$.

The observed time periods for a given individual are typically contiguous (for example, in Table 17.1, firm \#32 is observed for each year from 1970 through 1977) but in some cases are non-continguous (if, for example, 1973 was missing for firm \#32). The total number of observations in the sample is $n=\sum _ {i=1}^{N} T _ {i}$.

**Note (addendum).** Mathematical completion: For each individual $i \in \lbrace1, \dots, N\rbrace$, the observed period set $S _ {i} \subseteq \lbrace1, \dots, T\rbrace$ is non-empty with cardinality $T _ {i} := \vert S _ {i}\vert \in \lbrace1, \dots, T\rbrace$ (a balanced panel corresponds to $S _ {i} = \lbrace1, \dots, T\rbrace$ and $T _ {i} = T$ for all $i$, giving $n = N T$). Two structural distinctions matter for unbalanced panels: first, transformations that eliminate additive individual effects $u _ {i}$ require $T _ {i} \ge 2$ (Section 17.8 and Section 17.10), since any singleton cluster with $T _ {i} = 1$ is annihilated by within-demeaning and yields zero first differences; second, non-contiguous $S _ {i}$ (internal gaps) leaves the within transformation $\dot{Y} _ {it} = Y _ {it} - T _ {i}^{-1}\sum _ {s \in S _ {i}} Y _ {is}$ well-defined on all $T _ {i}$ observations, whereas first-differencing $\Delta Y _ {it} = Y _ {it} - Y _ {i,t-1}$ (Section 17.10) and lag-dependent dynamic specifications (Section 17.36) are defined only at periods $t \in S _ {i}$ for which the required adjacent lags $\lbrace t - 1, \dots, t - p\rbrace$ also belong to $S _ {i}$.

**Note.** Section 17.2 Time Indexing and Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 25-31, 35-37; manuscript p. 602.

---

### Definition (17.3 stacked individual and full-sample panel notation)

**Depends on:** Definition (17.2 balanced and unbalanced panel data)

**Statement.**
This chapter focuses on panel data regression models whose observations are pairs ( $Y _ {i t}, X _ {i t}$ ) where $Y _ {i t}$ is the dependent variable and $X _ {i t}$ is a $k$-vector of regressors. These are the observations on individual $i$ for time period $t$.

It will be useful to cluster the observations at the level of the individual. We borrow the notation from Section 4.21 to write $𝒀 _ {i}$ as the $T _ {i} \times 1$ stacked observations on $Y _ {i t}$ for $t \in S _ {i}$, stacked in chronological order. Similarly, we write $𝑿 _ {i}$ as the $T _ {i} \times k$ matrix of stacked $X _ {i t}^{\prime}$ for $t \in S _ {i}$, stacked in chronological order.

We will also sometimes use matrix notation for the full sample. To do so, let $𝒀=\left(𝒀 _ {1}^{\prime}, \ldots, 𝒀 _ {N}^{\prime}\right)^{\prime}$ denote the $n \times 1$ vector of stacked $𝒀 _ {i}$, and set $𝑿=\left(𝑿 _ {1}^{\prime}, \ldots, 𝑿 _ {N}^{\prime}\right)^{\prime}$ similarly.

**Note (addendum).** Mathematical completion: Writing each observed index set in strictly increasing chronological order $S _ {i} = \lbrace t _ {i,1} \lt t _ {i,2} \lt \dots \lt t _ {i,T _ {i}}\rbrace \subseteq \lbrace1, \dots, T\rbrace$, the stacked cluster pair is $𝒀 _ {i} = (Y _ {i,t _ {i,1}}, \dots, Y _ {i,t _ {i,T _ {i}}})^{\prime} \in ℝ^{T _ {i}}$ and $𝑿 _ {i} = (X _ {i,t _ {i,1}}, \dots, X _ {i,t _ {i,T _ {i}}})^{\prime} \in ℝ^{T _ {i} \times k}$, with full-sample stacks $𝒀 \in ℝ^{n}$ and $𝑿 \in ℝ^{n \times k}$ ($n = \sum _ {i=1}^{N} T _ {i}$) satisfying the exact block additivity identities $𝑿^{\prime}𝑿 = \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} = \sum _ {i=1}^{N}\sum _ {t \in S _ {i}} X _ {it}X _ {it}^{\prime}$ and $𝑿^{\prime}𝒀 = \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝒀 _ {i} = \sum _ {i=1}^{N}\sum _ {t \in S _ {i}} X _ {it}Y _ {it}$. When $S _ {i}$ is random (Section 17.21), $T _ {i}$ has variable dimension across $\omega \in \Omega$, so in Lean 4 / `Mathlib` formalization one embeds $(𝒀 _ {i}, 𝑿 _ {i})$ into fixed-dimension $ℝ^{T} \times ℝ^{T \times k}$ via multiplication by the diagonal selection matrix $𝑺 _ {i} = \mathop{\mathrm{diag}}\nolimits(s _ {i1}, \dots, s _ {iT})$ with $s _ {it} = \mathbb{1}\lbrace t \in S _ {i}\rbrace$, leaving all quadratic forms and cross-products unchanged.

**Note.** Section 17.3 Notation. Source passage: Ch_17/Ch_17.md, lines 59-63; manuscript p. 603.

---

### Definition (17.4 pooled regression model and estimator)

**Depends on:** Definition (17.3 stacked individual and full-sample panel notation)

**Statement.**
The simplest model in panel regresion is pooled regresssion

$$
    \begin{aligned}
    Y _ {i t} & =X _ {i t}^{\prime} \beta+e _ {i t} \cr
    𝔼\left[X _ {i t} e _ {i t}\right] & =0 . \qquad (17.1)
    \end{aligned}
$$

where $\beta$ is a $k \times 1$ coefficient vector and $e _ {i t}$ is an error. The model can be written at the level of the individual as

$$
    \begin{aligned}
    𝒀 _ {i} & =𝑿 _ {i} \beta+𝒆 _ {i} \cr
    𝔼\left[𝑿 _ {i}^{\prime} 𝒆 _ {i}\right] & =0
    \end{aligned}
$$

where $𝒆 _ {i}$ is $T _ {i} \times 1$. The equation for the full sample is $𝒀=𝑿 \beta+𝒆$ where $𝒆$ is $n \times 1$.

The standard estimator of $\beta$ in the pooled regression model is least squares, which can be written as

$$
    \begin{aligned}
    \widehat{\beta} _ {\text {pool }} & =\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} X _ {i t} X _ {i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} X _ {i t} Y _ {i t}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝒀 _ {i}\right) \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) .
    \end{aligned}
$$

In the context of panel data $\widehat{\beta} _ {\text {pool }}$ is called the **pooled regression estimator**. The vector of residuals for the $i^{t h}$ individual is $\widehat{𝒆} _ {i}=𝒀 _ {i}-𝑿 _ {i} \widehat{\beta} _ {\text {pool }}$.

The pooled regression model is ideally suited for the context where the errors $e _ {i t}$ satisfy **strict mean independence**:

$$
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.2)
$$

This occurs when the errors $e _ {i t}$ are mean independent of all regressors $X _ {i j}$ for all time periods $j=1, \ldots, T$. Strict mean independence is stronger than pairwise mean independence $𝔼\left[e _ {i t} \mid X _ {i t}\right]=0$ as well as projection (17.1). Strict mean independence requires that neither lagged nor future values of $X _ {i t}$ help to forecast $e _ {i t}$. It excludes lagged dependent variables (such as $Y _ {i t-1}$ ) from $X _ {i t}$ (otherwise $e _ {i t}$ would be predictable given $X _ {i t+1}$ ). It also requires that $X _ {i t}$ is exogenous in the sense discussed in Chapter 12.

**Note (addendum).** Mathematical completion: Finite-sample existence and uniqueness of $\widehat{\beta} _ {\mathrm{pool}}$ require $𝑿^{\prime}𝑿 = \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, hence $n \ge k$; `Theorem 3.1`), while population identification of $\beta$ from (17.1) requires $𝔼[\Vert X _ {it}\Vert^{2}] \lt \infty$, $𝔼[e _ {it}^{2}] \lt \infty$, and $\sum _ {t \in S _ {i}}𝔼[X _ {it}X _ {it}^{\prime}] \gt 0$ (under i.i.d. clusters, giving $\beta = (𝔼[𝑿 _ {i}^{\prime}𝑿 _ {i}])^{-1}𝔼[𝑿 _ {i}^{\prime}𝒀 _ {i}]$). In (17.2) $𝔼[e _ {it} \mid 𝑿 _ {i}] = 0$, conditioning is on the observed cluster regressor matrix $𝑿 _ {i} = (X _ {is}^{\prime}) _ {s \in S _ {i}}$ (with $𝔼\vert e _ {it}\vert \lt \infty$), yielding the strict implication chain $(17.2)\nobreakspace 𝔼[e _ {it} \mid 𝑿 _ {i}] = 0 \implies 𝔼[e _ {it} \mid X _ {it}] = 0 \implies (17.1)\nobreakspace 𝔼[X _ {it}e _ {it}] = 0$ by `Theorem 2.2` and `Theorem 2.3`. Notably, while finite-sample conditional unbiasedness $𝔼[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿] = \beta$ requires (17.2) (plus cross-cluster mean independence), $\text{large-}N$ consistency $\widehat{\beta} _ {\mathrm{pool}} \xrightarrow{p} \beta$ requires only contemporaneous orthogonality $𝔼[𝑿 _ {i}^{\prime}𝒆 _ {i}] = \sum _ {t=1}^{T}𝔼[X _ {it}e _ {it}] = 0$ (for example, pooled OLS on a stationary AR(1) $Y _ {it} = \alpha Y _ {i,t-1} + \varepsilon _ {it}$ with $u _ {i} \equiv 0$ violates (17.2) because $Y _ {i t}$ depends on $\varepsilon _ {it}$, yet satisfies $𝔼[Y _ {i,t-1}\varepsilon _ {it}] = 0$ and is consistent as $N \to \infty$; inconsistency in panels arises specifically when omitted heterogeneity $u _ {i}$ in $e _ {it} = u _ {i} + \varepsilon _ {it}$ satisfies $\sum _ {t=1}^{T}𝔼[X _ {it}u _ {i}] \ne 0$).

**Note.** Section 17.4 Pooled Regression. Source passage: Ch_17/Ch_17.md, lines 67-105; manuscript p. 603.

---

### Result (17.4 unbiasedness of pooled regression estimator)

**Depends on:** Definition (17.4 pooled regression model and estimator)

**Regime.** panel regression model under strict mean independence (17.2); conditional on full-sample regressor matrix X (implicitly full column rank)

**Delivers.** finite-sample conditional unbiasedness of the pooled OLS estimator

**Statement.**
Using (17.2)

$$
    𝔼\left[\widehat{\beta} _ {\text {pool }} \mid 𝑿\right]=\beta+\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝔼\left[𝒆 _ {i} \mid 𝑿 _ {i}\right]\right)=\beta
$$

so $\widehat{\beta} _ {\text {pool }}$ is unbiased for $\beta$.

**Referenced equations:**

$$
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.2)
$$

**Proof.**
We now describe some statistical properties of $\widehat{\beta} _ {\text {pool }}$ under (17.2). First, notice that by linearity and the cluster-level notation we can write the estimator as

$$
    \widehat{\beta} _ {\text {pool }}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime}\left(𝑿 _ {i} \beta+𝒆 _ {i}\right)\right)=\beta+\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝒆 _ {i}\right) .
$$

**Note (addendum).** Mathematical completion (complete hypotheses and proof): Assume $𝒀 = 𝑿\beta + 𝒆$ on $(\Omega, ℱ, ℙ)$ with deterministic observation sets $S _ {i}$ (or selection indicators conditioned upon alongside $𝑿$ with $𝔼[𝒆 _ {i} \mid 𝑿, 𝑺] = 𝟎$), integrability $𝔼\Vert 𝒆 _ {i}\Vert \lt \infty$ for $i = 1, \dots, N$, full column rank $𝑿^{\prime}𝑿 = \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} \gt 0$ on the conditioning event, and *full-sample* strict conditional mean independence $𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$ a.s. for every $i = 1, \dots, N$: note that (17.2) states $𝔼[e _ {it} \mid 𝑿 _ {i}] = 0$ given unit $i$'s own regressors $𝑿 _ {i}$, which equals $𝔼[e _ {it} \mid 𝑿] = 0$ when $(𝒆 _ {1}, 𝑿 _ {1}), \dots, (𝒆 _ {N}, 𝑿 _ {N})$ are mutually independent across individuals, whereas without cross-individual independence (17.2) alone does not imply $𝔼[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿] = \beta$ (for instance, if $N = 2, T = 1$, $X _ {1}, X _ {2} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $e _ {1} = X _ {2}$, and $e _ {2} = 0$, then $𝔼[e _ {i} \mid X _ {i}] = 0$ for $i = 1, 2$ yet $𝔼[\widehat{\beta} _ {\mathrm{pool}} \mid X _ {1}, X _ {2}] = \beta + X _ {1}X _ {2}/(X _ {1}^{2} + X _ {2}^{2}) \ne \beta$). Under $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} \gt 0$ and $𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$, $𝑸 _ {n} := \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i}$ is $\sigma(𝑿)$-measurable and invertible, so `Theorem 2.3` (pulling out $\sigma(𝑿)$-measurable factors) gives $𝔼[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿] = \beta + 𝑸 _ {n}^{-1}\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝔼[𝒆 _ {i} \mid 𝑿] = \beta$ a.s.; if additionally $𝔼\Vert\widehat{\beta} _ {\mathrm{pool}}\Vert \lt \infty$ (e.g., $𝔼\Vert 𝑸 _ {n}^{-1}𝑿^{\prime}\Vert \lt \infty$ under independent errors), `Theorem 2.1` yields unconditional unbiasedness $𝔼[\widehat{\beta} _ {\mathrm{pool}}] = \beta$.

**Note.** Derived immediately preceding the conditional expectation display via the cluster-level linear expansion of the pooled estimator. Section 17.4 Pooled Regression. Source passage: Ch_17/Ch_17.md, lines 113-119; proof lines 107-111; manuscript p. 603-604.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FiniteMoments.lean#L13-L26)

---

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

---

### Definition (17.5 one-way error component model)

**Depends on:** Definition (17.3 stacked individual and full-sample panel notation)

**Statement.**
One approach to panel data regression is to model the correlation structure of the regression error $e _ {i t}$. The most common choice is an error-components structure. The simplest takes the form

$$
    e _ {i t}=u _ {i}+\varepsilon _ {i t} \qquad (17.4)
$$

where $u _ {i}$ is an individual-specific effect and $\varepsilon _ {i t}$ are idiosyncratic (i.i.d.) errors. This is known as a **one-way error component model**.

In vector notation we can write $𝒆 _ {i}=𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i}$ where $𝟏 _ {i}$ is a $T _ {i} \times 1$ vector of 1's.

The one-way error component regression model is

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}
$$

written at the level of the observation, or $𝒀 _ {i}=𝑿 _ {i} \beta+𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i}$ written at the level of the individual.

**Note (addendum).** Mathematical completion: Writing $e _ {it} = u _ {i} + \varepsilon _ {it}$ in $Y _ {it} = X _ {it}^{\prime}\beta + u _ {i} + \varepsilon _ {it}$ requires two normalizations for statistical well-posedness: (1) if $X _ {i t}$ contains a constant ${1}$ with intercept $\alpha$, shifting $(u _ {i}, \alpha) \mapsto (u _ {i} - c, \alpha + c)$ leaves $X _ {it}^{\prime}\beta + u _ {i}$ invariant, so location is normalized by $𝔼[u _ {i}] = 0$ (alongside $𝔼[\varepsilon _ {it}] = 0$); and (2) for finite $T _ {i}$, the decomposition of a single composite vector $𝒆 _ {i} \in ℝ^{T _ {i}}$ into $𝟏 _ {i}u _ {i} + \boldsymbol{\varepsilon} _ {i}$ is underdetermined without cross-period covariance or conditioning restrictions (`Assumption 17.1` or `Definition 17.1`), while the prose parenthetical "idiosyncratic (i.i.d.) errors" is relaxed throughout the fixed-effects sections (`Sections 17.9, 17.12, 17.20`) to allow $\varepsilon _ {it}$ to be heteroskedastic and serially correlated across $t$ within individual $i$.

**Note.** Section 17.5 One-Way Error Component Model. Source passage: Ch_17/Ch_17.md, lines 151-157, 175-183; manuscript p. 604-605.

---

### Assumption 17.1

**Depends on:** Definition (17.5 one-way error component model)

**Regime.** one-way error component model with conditionally mean-zero, homoskedastic, mutually and serially uncorrelated individual and idiosyncratic errors given X_i

**Statement.**
**Assumption 17.1 Random Effects.** Model (17.4) holds with

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0  \qquad (17.5)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {\varepsilon}^{2}  \qquad (17.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t} \varepsilon _ {j s} \mid 𝑿 _ {i}\right] & =0  \qquad (17.7)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[u _ {i} \mid 𝑿 _ {i}\right] & =0  \qquad (17.8)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[u _ {i}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {u}^{2}  \qquad (17.9)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[u _ {i} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.10)
    \end{aligned}
$$

where (17.7) holds for all $s \neq t$.

**Referenced equations:**

$$
    e _ {i t}=u _ {i}+\varepsilon _ {i t} \qquad (17.4)
$$

**Note (printed slip).** Equation (17.7) prints $𝔼[\varepsilon _ {i t} \varepsilon _ {j s} \mid 𝑿 _ {i}] = 0$ with 'where (17.7) holds for all $s \neq t$'; read $\varepsilon _ {i s}$ for $\varepsilon _ {j s}$ (serial uncorrelation across time periods within individual $i$, as used immediately below in $𝔼[𝒆 _ i 𝒆 _ i' \mid 𝑿 _ i]$).

**Note (addendum).** Mathematical completion: Formalization requires finite second moments $𝔼[\varepsilon _ {it}^{2}] \lt \infty$ and $𝔼[u _ {i}^{2}] \lt \infty$ with $\sigma _ {\varepsilon}^{2} \gt 0$ (strictly positive so $\boldsymbol{\Omega} _ {i}$ is nonsingular) and $\sigma _ {u}^{2} \ge 0$, reading (17.7) as $𝔼[\varepsilon _ {it}\varepsilon _ {is} \mid 𝑿 _ {i}] = 0$ for all $s \ne t$ in $S _ {i}$. For full-sample finite-sample GLS theory (`Result (17.6 conditional unbiasedness and variance of random effects GLS)` and `Result (17.6 Gauss-Markov efficiency of random effects GLS Eq. 17.13)`), conditioning on $𝑿 _ {i}$ in (17.5)–(17.10) must be supplemented by mutual independence across individuals $i = 1, \dots, N$ (or conditioning on the full sample $𝑿 = (𝑿 _ {1}^{\prime}, \dots, 𝑿 _ {N}^{\prime})^{\prime}$ with $𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿] = 𝟎$ for $i \ne j$) so that $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma _ {\varepsilon}^{2}\mathop{\mathrm{diag}}\nolimits(\boldsymbol{\Omega} _ {1}, \dots, \boldsymbol{\Omega} _ {N})$.

**Note.** Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 191-229; manuscript p. 605.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FiniteMoments.lean#L28-L41)

---

### Definition (17.6 random effects error covariance and equi-correlation model)

**Depends on:** Assumption 17.1

**Statement.**
Assumption 17.1 is known as a **random effects** specification. It implies that the vector of errors $𝒆 _ {i}$ for individual $i$ has the covariance structure

$$
    \begin{aligned}
    𝔼\left[𝒆 _ {i} \mid 𝑿 _ {i}\right] & =0 \cr
    𝔼\left[𝒆 _ {i} 𝒆 _ {i}^{\prime} \mid 𝑿 _ {i}\right] & =𝟏 _ {i} 𝟏 _ {i}^{\prime} \sigma _ {u}^{2}+𝑰 _ {i} \sigma _ {\varepsilon}^{2} \cr
    & =\left(\begin{array}{cccc}
    \sigma _ {u}^{2}+\sigma _ {\varepsilon}^{2} & \sigma _ {u}^{2} & \cdots & \sigma _ {u}^{2} \cr
    \sigma _ {u}^{2} & \sigma _ {u}^{2}+\sigma _ {\varepsilon}^{2} & \cdots & \sigma _ {u}^{2} \cr
    \vdots & \vdots & \ddots & \vdots \cr
    \sigma _ {u}^{2} & \sigma _ {u}^{2} & \cdots & \sigma _ {u}^{2}+\sigma _ {\varepsilon}^{2}
    \end{array}\right) \cr
    & =\sigma _ {\varepsilon}^{2} \Omega _ {i},
    \end{aligned}
$$

say, where $𝑰 _ {i}$ is an identity matrix of dimension $T _ {i}$. The matrix $\Omega _ {i}$ depends on $i$ since its dimension depends on the number of observed time periods $T _ {i}$.

Assumptions 17.1.1 and 17.1.4 state that the idiosyncratic error $\varepsilon _ {i t}$ and individual-specific error $u _ {i}$ are strictly mean independent so the combined error $e _ {i t}$ is strictly mean independent as well.

The random effects model is equivalent to an **equi-correlation** model. That is, suppose that the error $e _ {i t}$ satisfies

$$
    \begin{aligned}
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right] & =0 \cr
    𝔼\left[e _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma^{2}
    \end{aligned}
$$

and

$$
    𝔼\left[e _ {i s} e _ {i t} \mid 𝑿 _ {i}\right]=\rho \sigma^{2}
$$

for $s \neq t$. These conditions imply that $e _ {i t}$ can be written as (17.4) with the components satisfying Assumption 17.1 with $\sigma _ {u}^{2}=\rho \sigma^{2}$ and $\sigma _ {\varepsilon}^{2}=(1-\rho) \sigma^{2}$. Thus random effects and equi-correlation are identical.

The random effects regression model is

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}
$$

or $𝒀 _ {i}=𝑿 _ {i} \beta+𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i}$ where the errors satisfy Assumption 17.1.

**Referenced equations:**

$$
    e _ {i t}=u _ {i}+\varepsilon _ {i t} \qquad (17.4)
$$

**Note (printed slip).** The text refers to 'Assumptions 17.1.1 and 17.1.4', meaning conditions (17.5) and (17.8) of Assumption 17.1.

**Note (addendum).** Mathematical completion: (1) *Covariance derivation*: Under `Assumption 17.1` (reading $\varepsilon _ {is}$ in (17.7)), linearity gives $𝔼[𝒆 _ {i} \mid 𝑿 _ {i}] = 𝟏 _ {i}𝔼[u _ {i} \mid 𝑿 _ {i}] + 𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿 _ {i}] = 𝟎$ and $𝔼[𝒆 _ {i}𝒆 _ {i}^{\prime} \mid 𝑿 _ {i}] = 𝟏 _ {i}𝟏 _ {i}^{\prime}𝔼[u _ {i}^{2} \mid 𝑿 _ {i}] + 𝟏 _ {i}𝔼[u _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}] + 𝔼[\boldsymbol{\varepsilon} _ {i}u _ {i} \mid 𝑿 _ {i}]𝟏 _ {i}^{\prime} + 𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}] = 𝟏 _ {i}𝟏 _ {i}^{\prime}\sigma _ {u}^{2} + 𝑰 _ {i}\sigma _ {\varepsilon}^{2} = \sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i}$ where $\boldsymbol{\Omega} _ {i} := 𝑰 _ {i} + (\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2})𝟏 _ {i}𝟏 _ {i}^{\prime}$ (well-defined whenever $\sigma _ {\varepsilon}^{2} \gt 0$). (2) *Exact domain of the equi-correlation equivalence*: The text's claim that random effects and equi-correlation are "identical" holds *if and only if* the intra-class correlation satisfies $\rho \in [0, 1]$ (with $\rho \in [0, 1)$ when $\sigma _ {\varepsilon}^{2} \gt 0$). Indeed, for $T _ {i} \ge 2$ and $\sigma^{2} \gt 0$, the equi-correlation matrix $\boldsymbol{\Sigma} _ {i}(\rho) := \sigma^{2}[(1 - \rho)𝑰 _ {i} + \rho 𝟏 _ {i}𝟏 _ {i}^{\prime}] = \sigma^{2}(1 - \rho)𝑴 _ {i} + \sigma^{2}[1 + (T _ {i} - 1)\rho]𝑷 _ {i}$ has eigenvalues $\sigma^{2}(1 - \rho)$ (multiplicity $T _ {i} - 1$) and $\sigma^{2}[1 + (T _ {i} - 1)\rho]$ (multiplicity ${1}$), so $\boldsymbol{\Sigma} _ {i}(\rho) \gt 𝟎$ for all $\rho \in (-(T _ {i} - 1)^{-1}, 1)$; however, for negative correlation $\rho \in (-(T _ {i} - 1)^{-1}, 0)$, setting $\sigma _ {u}^{2} = \rho\sigma^{2} \lt 0$ violates nonnegativity $𝔼[u _ {i}^{2} \mid 𝑿 _ {i}] \ge 0$ in (17.9), so no real additive representation $e _ {it} = u _ {i} + \varepsilon _ {it}$ exists! Conversely, when $\rho \in [0, 1]$ and $\sigma^{2} \gt 0$, setting $\sigma _ {u}^{2} := \rho\sigma^{2} \ge 0$, $\sigma _ {\varepsilon}^{2} := (1 - \rho)\sigma^{2} \ge 0$, and augmenting the probability space with an auxiliary random variable $\eta _ {i}$ satisfying $𝔼[\eta _ {i} \mid 𝑿 _ {i}, 𝒆 _ {i}] = 0$ and $𝔼[\eta _ {i}^{2} \mid 𝑿 _ {i}, 𝒆 _ {i}] = 1$, the explicit construction $u _ {i} := \frac{T _ {i}\rho}{1 + (T _ {i} - 1)\rho}\bar{e} _ {i} + \sigma\sqrt{\frac{\rho(1 - \rho)}{1 + (T _ {i} - 1)\rho}}\thinspace\eta _ {i}$ (for $1 + (T _ {i} - 1)\rho \gt 0$) and $\varepsilon _ {it} := e _ {it} - u _ {i}$ satisfies all six equations (17.5)–(17.10) of `Assumption 17.1` identically (note that for finite $T _ {i}$ and $\rho \in (0, 1)$, $u _ {i}$ cannot be chosen $\sigma(𝒆 _ {i}, 𝑿 _ {i})$-measurable because $T _ {i} + 1$ mutually orthogonal nonzero components $(u _ {i}, \varepsilon _ {i1}, \dots, \varepsilon _ {iT _ {i}})$ cannot lie in the $T _ {i}$-dimensional span of $𝒆 _ {i}$).

**Note.** Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 231-274; manuscript p. 606.

---

### Definition (17.6 random effects GLS estimator and cluster-robust variance estimator)

**Depends on:** Definition (17.6 random effects error covariance and equi-correlation model)

**Statement.**
Given the error structure the natural estimator for $\beta$ is GLS. Suppose $\sigma _ {u}^{2}$ and $\sigma _ {\varepsilon}^{2}$ are known. The GLS estimator of $\beta$ is

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝒀 _ {i}\right) .
$$

A feasible GLS estimator replaces the unknown $\sigma _ {u}^{2}$ and $\sigma _ {\varepsilon}^{2}$ with estimators. See Section 17.15.

Under the assumption that the random effects model is a useful approximation but not literally true then we may consider a cluster-robust covariance matrix estimator such as

$$
    \widehat{𝑽} _ {\text {gls }}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} \widehat{𝒆} _ {i} \widehat{𝒆} _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1} \qquad (17.14)
$$

where $\widehat{𝒆} _ {i}=𝒀 _ {i}-𝑿 _ {i} \widehat{\beta} _ {\text {gls }}$. This may be re-scaled by a degree of freedom adjustment if desired.

**Note (printed slip).** In equation (17.14), the third factor sums over $i = 1, \ldots, n$ instead of $i = 1, \ldots, N$.

**Note (addendum).** Mathematical completion: For $\sigma _ {\varepsilon}^{2} \gt 0$ and $\sigma _ {u}^{2} \ge 0$, $\boldsymbol{\Omega} _ {i} = 𝑴 _ {i} + \rho _ {i}^{-2}𝑷 _ {i}$ (Section 17.15, with $\rho _ {i}^{2} = \sigma _ {\varepsilon}^{2}/(\sigma _ {\varepsilon}^{2} + T _ {i}\sigma _ {u}^{2}) \in (0, 1]$) is symmetric positive definite with $\lambda _ {\min}(\boldsymbol{\Omega} _ {i}^{-1}) = \rho _ {i}^{2} \gt 0$. Consequently, $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} = \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} + \sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \ge (\min _ {1 \le i \le N}\rho _ {i}^{2})𝑿^{\prime}𝑿$, so $\widehat{\beta} _ {\mathrm{gls}}$ is uniquely defined if and only if $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$—unlike fixed effects, random effects GLS identifies coefficients on time-invariant regressors whenever $\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 0$. In (17.14) (reading upper limit $N$ in the third factor), the sandwich estimator $\widehat{𝑽} _ {\mathrm{gls}}$ is consistent for $\mathop{\mathrm{var}}\nolimits(\widehat{\beta} _ {\mathrm{gls}} \mid 𝑿)$ under arbitrary conditional heteroskedasticity and within-individual serial correlation of $𝒆 _ {i}$ (Hansen and Lee (2019, Theorem 9) applied to transformed data $(\boldsymbol{\Omega} _ {i}^{-1/2}𝒀 _ {i}, \boldsymbol{\Omega} _ {i}^{-1/2}𝑿 _ {i}){}$), *provided* the orthogonality condition $𝔼[𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝒆 _ {i}] = 𝟎$ continues to hold (which fails if $\mathop{\mathrm{cov}}\nolimits(\bar{X} _ {i}, u _ {i}) \ne 0$).

**Note.** Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 276-282, 316-322; manuscript p. 606-607.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Result (17.6 conditional unbiasedness and variance of random effects GLS)

**Depends on:** Assumption 17.1, Definition (17.6 random effects GLS estimator and cluster-robust variance estimator)

**Regime.** known variance components; conditional on X across independent individuals; inherited: Assumption 17.1

**Delivers.** finite-sample conditional unbiasedness and conditional variance matrix (17.11) of the random effects GLS estimator

**Statement.**
Thus $\widehat{\beta} _ {\text {gls }}$ is conditionally unbiased for $\beta$. The conditional variance of $\widehat{\beta} _ {\text {gls }}$ is

$$
    𝑽 _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1} \sigma _ {\varepsilon}^{2} . \qquad (17.11)
$$

**Proof.**
We now describe some statistical properties of the estimator under Assumption 17.1. By linearity

$$
    \widehat{\beta} _ {\mathrm{gls}}-\beta=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝒆 _ {i}\right) .
$$

Thus

$$
    𝔼\left[\widehat{\beta} _ {\text {gls }}-\beta \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝔼\left[𝒆 _ {i} \mid 𝑿 _ {i}\right]\right)=0 .
$$

**Note (printed slip).** Equation (17.11) prints upper summation limit $n$ instead of $N$ in the sum over individuals $i$.

**Note (addendum).** Mathematical completion (complete hypotheses and omitted proof of (17.11)): Assume $𝒀 _ {i} = 𝑿 _ {i}\beta + 𝒆 _ {i}$ ($i = 1, \dots, N$) with known $\sigma _ {\varepsilon}^{2} \gt 0, \sigma _ {u}^{2} \ge 0$, full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (hence $𝑮 _ {N} := \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} \gt 𝟎$), and `Assumption 17.1` strengthened to condition on the full-sample regressor matrix $𝑿$ with cross-individual conditional orthogonality $𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$, $𝔼[𝒆 _ {i}𝒆 _ {i}^{\prime} \mid 𝑿] = \sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i}$, and $𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿] = 𝟎$ for all $i \ne j$ (which follows automatically from `Assumption 17.1` when $(𝒆 _ {i}, 𝑿 _ {i}) _ {i=1}^{N}$ are mutually independent across individuals). Since $𝑮 _ {N}$ and $𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}$ are $\sigma(𝑿)$-measurable, `Theorem 2.3` gives $𝔼[\widehat{\beta} _ {\mathrm{gls}} - \beta \mid 𝑿] = 𝑮 _ {N}^{-1}\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$ a.s. Using this zero conditional mean, the conditional covariance matrix is $𝑽 _ {\mathrm{gls}}$ ${} := 𝔼[(\widehat{\beta} _ {\mathrm{gls}} - \beta)(\widehat{\beta} _ {\mathrm{gls}} - \beta)^{\prime} \mid 𝑿]$ ${} = 𝑮 _ {N}^{-1}\bigl(\sum _ {i=1}^{N}\sum _ {j=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿]\boldsymbol{\Omega} _ {j}^{-1}𝑿 _ {j}\bigr)𝑮 _ {N}^{-1}$ ${} = 𝑮 _ {N}^{-1}\bigl(\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}(\sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i})\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i}\bigr)𝑮 _ {N}^{-1}$ ${} = \sigma _ {\varepsilon}^{2}𝑮 _ {N}^{-1}𝑮 _ {N}𝑮 _ {N}^{-1}$ ${} = \sigma _ {\varepsilon}^{2}\bigl(\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i}\bigr)^{-1}$, establishing (17.11) (with upper summation limit $N$ in place of printed $n$).

**Note.** Conditional unbiasedness is derived in the two displays immediately preceding the statement; the variance formula (17.11) is deferred to Exercise 17.1(a). Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 296-300; proof lines 284-294; manuscript p. 606.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FiniteMoments.lean#L72-L127)

---

[Next part](part_02.md)
