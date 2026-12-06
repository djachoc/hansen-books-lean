[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 7 of 14

### Definition (12.23 Hall-Horowitz recentered bootstrap 2SLS estimator)

**Depends on:** Procedure (12.23 pairs bootstrap for 2SLS)

**Statement.**
An alternative suggested by Hall and Horowitz (1996) is to recenter the bootstrap 2SLS estimator so that it satisfies the correct orthogonality condition. Define

$$
    \widehat{\beta} _ {2 \mathrm{sls}}^{\ast \ast}=\left(𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1} 𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(𝒁^{\ast \prime} 𝒀 _ {1}^{\ast}-𝒁^{\prime} \widehat{𝒆}\right) .
$$

We can see that

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {2 \text { sls }}^{\ast \ast}-\widehat{\beta} _ {2 \text { sls }}\right) & =\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} \frac{1}{n} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1} \cr
    & \times\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(Z _ {i}^{\ast} \mkern0mu e _ {i}^{\ast}-𝔼^{\ast}\left[Z^{\ast} e^{\ast}\right]\right)\right)
    \end{aligned}
$$

which converges to the $\mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ distribution without special handling. Hall and Horowitz (1996) show that percentile-t methods applied to $\widehat{\beta} _ {2 \text { sls }}^{\ast \ast}$ achieve an asymptotic refinement and are thus preferred to the unadjusted bootstrap estimator.

**Note (addendum).** Mathematical completion: Substituting $𝒀 _ {1}^{\ast} = 𝑿^{\ast}\widehat{\beta} _ {2\mathrm{sls}} + 𝒆^{\ast}$ into $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast}$ shows that subtracting $𝒁^{\prime}\widehat{𝒆} = n𝔼^{\ast}[Z _ {i}^{\ast}e _ {i}^{\ast}]$ eliminates the uncentered term (12.47) *identically* in every finite sample rather than merely at $o _ {p^{\ast}}(1)$! Specifically, in unadjusted pairs bootstrap (`Theorem 12.8`), the remainder $(\widehat{𝑮} _ {n}^{\ast} - \widehat{𝑮} _ {n})(n^{-1/2}𝒁^{\prime}\widehat{𝒆})$ in (12.47) is $O _ {p^{\ast}}(n^{-1/2}) \cdot O _ {p}(1) = O _ {p^{\ast}}(n^{-1/2})$ whenever $\ell \gt k$, which enters at the exact $n^{-1/2}$ Edgeworth skewness/kurtosis order and prevents symmetric $\text{percentile-}t$ tests based on $\widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ from achieving $O(n^{-1})$ size refinements (Hall and Horowitz (1996, Theorem 2); Andrews (2002, Theorem 1)). By contrast, $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast}$ (together with recentering the bootstrap covariance residual orthogonality) aligns the conditional bootstrap Edgeworth cumulants with the population cumulants up to $o _ {p}(n^{-1})$ under smooth Cramér and higher-moment conditions; when $\ell = k$ (just-identified IV), $𝒁^{\prime}\widehat{𝒆} = 0$ by (12.25), so $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast} \equiv \widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ identically.

**Note.** Defines the Hall-Horowitz (1996) moment-recentered bootstrap 2SLS estimator $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast}$, which restores Edgeworth alignment for asymptotic refinements. Section 12.23 Bootstrap for 2SLS. Source passage: Ch_12/Ch_12.md, lines 1478-1493; manuscript p. 362.

**Note (references).** (1) Andrews, Donald W. K. (2002): “Higher-order improvements of a computationally attractive k-step bootstrap for extremum estimators,” *Econometrica*, 70, 119-162. · [DOI 10.1111/1468-0262.00271](https://doi.org/10.1111/1468-0262.00271) (2) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849) (3) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimators,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)

---

### Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)

**Depends on:** Theorem 12.7, Procedure (12.23 pairs bootstrap for 2SLS)

**Regime.** finite-sample 2SLS with ell_2 - k_2 < 2 under joint normality (and Cauchy-like ratio behavior more generally)

**Delivers.** infinite finite-sample variance of 2SLS when ell_2 - k_2 < 2, rendering bootstrap variance and standard-error estimators unstable

**Statement.**
It is tempting to use the bootstrap algorithm to estimate variance matrices and standard errors for the 2SLS estimator. In fact this is one of the most common uses of bootstrap methods in current econometric practice. Unfortunately this is an unjustified and ill-conceived idea and should not be done. In finite samples the 2SLS estimator may not have a finite second moment, meaning that bootstrap variance estimates are unstable and unreliable.

**Proof.**
Theorem 12.7 shows that under joint normality the 2SLS estimator will have a finite variance if and only if the number of overidentifying restrictions is two or larger. Thus for just-identified IV, and 2SLS with one degree of overidentification, the finite sample variance is infinite. The bootstrap will be attempting to estimate this value - infinity - and will yield nonsensical answers. When the observations are not jointly normal there is no finite sample theory (so it is possible that the finite sample variance is actually finite) but this is unknown and unverifiable.

In overidentified settings when the number of overidentifying restrictions is two or larger the bootstrap can be applied for standard error estimation. However this is not the most common application of IV methods in econometric practice and thus should be viewed as the exception rather than the norm.

To understand what is going on consider the simplest case of a just-identified model with a single endogenous regressor and no included exogenous regressors. In this case the estimator can be written as a ratio of means

$$
    \widehat{\beta} _ {\mathrm{iv}}-\beta=\frac{\sum _ {i=1}^{n} Z _ {i} e _ {i}}{\sum _ {i=1}^{n} Z _ {i} X _ {i}} .
$$

Under joint normality of $(e, X)$ this has a Cauchy-like distribution which does not possess any finite integer moments. The trouble is that the denominator can be either positive or negative, and arbitrarily close to zero. This means that the ratio can take arbitrarily large values.

**Note (addendum).** Mathematical completion: Two distinct mathematical mechanisms establish the failure of bootstrap variance/standard-error estimators for 2SLS when $\ell _ {2} - k _ {2} \lt 2$ (contrast `Theorem 12.8`, which establishes *distributional* convergence $\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{d^{\ast}} \mathrm{N}(0, 𝑽 _ {\beta})$, noting that convergence in distribution never implies convergence of second moments without uniform integrability, `hansen_2022_probabilitystatistics :: Definition (8.2 asymptotic distribution)`!): (1) *Exact conditional non-existence on discrete empirical support*: For any fixed sample of size $n \ge 2$ with non-degenerate regressor/instrument variation, the $n^{n}$ equally likely pairs-bootstrap resamples include singular configurations where $\mathop{\mathrm{rank}}\nolimits(𝒁^{\ast\prime}𝑿^{\ast}) \lt k$ (for instance, when $k \ge 2$, drawing one and the same observation all $n$ times, which has conditional probability $n^{-(n-1)} \gt 0$, and for a binary excluded instrument $Z _ {2i} \in \lbrace0, 1\rbrace$ with $n _ {1} \in \lbrace1, \dots, n - 1\rbrace$ treated units, $\text{all-}{0}$ or $\text{all-}{1}$ bootstrap draws occur with probability $(n _ {0}/n)^{n} + (n _ {1}/n)^{n} \gt 0$), on which $\widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ is infinite/undefined so $𝔼^{\ast}\Vert\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}}\Vert^{2}$ does not exist without ad-hoc trimming (Hahn and Liao (2021, Section 2)). (2) *Heavy-tailed denominator density near zero even on nonsingular draws*: In the scalar just-identified ratio $\widehat{\beta} _ {\mathrm{iv}} - \beta = \bar{V} _ {n}/\bar{W} _ {n}$ where $(\bar{V} _ {n}, \bar{W} _ {n})$ has a positive continuous joint density $f(\cdot, \cdot)$ on a neighborhood of $(0, \gamma)$ with $f _ {\bar{W} _ {n}}(0) \gt 0$ and $𝔼[\bar{V} _ {n}^{2} \mid \bar{W} _ {n} = 0] \gt 0$ (as under joint normality in `Theorem 12.7`, Sawa (1969, Theorem 2), Fieller (1954, Section 3)), $𝔼[\vert\bar{V} _ {n}/\bar{W} _ {n}\vert^{r}] \ge \int _ {-\delta}^{\delta}\vert w\vert^{-r}𝔼[\vert\bar{V} _ {n}\vert^{r} \mid \bar{W} _ {n} = w]f _ {\bar{W} _ {n}}(w)\thinspace dw = +\infty$ for all $r \ge 1$ ($\vert\widehat{\beta} _ {\mathrm{iv}}\vert$ has Pareto(${1}$) tail $ℙ(\vert\widehat{\beta} _ {\mathrm{iv}}\vert \gt t) \asymp c/t$, so $(\widehat{\beta} _ {\mathrm{iv}})^{2}$ has infinite-mean Pareto(${1}/2$) tail!). Consequently, Monte Carlo bootstrap variance $(B - 1)^{-1}\sum _ {b=1}^{B}(\widehat{\beta}^{\ast(b)} - \bar{\beta}^{\ast})^{2}$ fails to stabilize as $B \to \infty$ whenever near-zero first-stage draws occur, whereas quantile-based percentile, BC, and studentized $\text{percentile-}t$ intervals (using analytical sandwich $s(\widehat{\beta} _ {2\mathrm{sls}}^{\ast}){}$) depend only on CDFs (`Theorem 12.8`) rather than moments (though they still require strong instruments, `Section 12.38`).

**Note.** The argument deducing infinite finite-sample variance from Theorem 12.7 and the Cauchy-like ratio representation in the scalar just-identified case immediately follows the opening paragraph. Section 12.24 The Peril of Bootstrap 2SLS Standard Errors. Source passage: Ch_12/Ch_12.md, lines 1499-1499; proof lines 1501-1511; manuscript p. 362.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x) (2) Hahn, Jinyong and Zhipeng Liao (2021): “Bootstrap standard error estimates and inference,” *Econometrica*, 89, 1963-1977. · [DOI 10.3982/ecta17912](https://doi.org/10.3982/ecta17912) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Sawa, Takamitsu (1969): “The exact sampling distribution of ordinary least squares and two-stage least squares estimators,” *Journal of the American Statistical Association*, 64, 923-937. · [DOI 10.1080/01621459.1969.10501024](https://doi.org/10.1080/01621459.1969.10501024)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L13338-L13409). Also: [`result_12_24_bootstrap_singular`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L13414-L13461)

---

### Definition (12.25 cluster-robust 2SLS covariance matrix estimator)

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)

**Statement.**
In Section 4.21 we introduced clustered dependence. We can also use the methods of clustered dependence for 2SLS estimation. Recall, the $g^{t h}$ cluster has the observations $𝒀 _ {g}=\left(Y _ {1 g}, \ldots, Y _ {n _ {g} g}\right)^{\prime}, 𝑿 _ {g}=$ $\left(X _ {1 g}, \ldots, X _ {n _ {g} g}\right)^{\prime}$, and $𝒁 _ {g}=\left(Z _ {1 g}, \ldots, Z _ {n _ {g} g}\right)^{\prime}$. The structural equation for the $g^{t h}$ cluster can be written as the matrix system $𝒀 _ {g}=𝑿 _ {g} \beta+𝒆 _ {g}$. Using this notation the centered 2SLS estimator can be written as

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒆 \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝒁 _ {g}^{\prime} 𝒆 _ {g}\right) .
    \end{aligned}
$$

The cluster-robust covariance matrix estimator for $\widehat{\beta} _ {2 \text { sls }}$ thus takes the form

$$
    \widehat{𝑽} _ {\beta}=\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} \widehat{𝑺}\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1}
$$

with

$$
    \widehat{𝑺}=\sum _ {g=1}^{G} 𝒁 _ {g}^{\prime} \widehat{𝒆} _ {g} \widehat{𝒆} _ {g}^{\prime} 𝒁 _ {g}
$$

and the clustered residuals $\widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta} _ {2 \text { sls }}$.

The difference between the heteroskedasticity-robust estimator and the cluster-robust estimator is the covariance estimator $\widehat{𝑺}$.

**Note (addendum).** Mathematical completion: Observe the scaling convention in Section 12.25 (matching Section 4.21 rather than the $O _ {p}(1)$ matrix $\widehat{𝑽} _ {\beta}$ in (12.40)): because $\widehat{𝑽} _ {\beta} = (𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}\widehat{𝑺}(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}$ carries no $n$ factors, $\widehat{𝑽} _ {\beta}$ directly estimates the unscaled finite-sample covariance $\mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2\mathrm{sls}})$ (of order $O _ {p}(G^{-1})$ under balanced cluster sizes, so cluster-robust standard errors are the square roots of the diagonal entries of $\widehat{𝑽} _ {\beta}$ itself without dividing by $n$, and software such as Stata multiplies $\widehat{𝑺}$ by the small-cluster adjustment $\frac{G}{G - 1}\frac{n - 1}{n - k}$, Cameron, Gelbach, and Miller (2011, Section 2.1)). Note also that $\widehat{𝑺} = \sum _ {g=1}^{G}(𝒁 _ {g}^{\prime}\widehat{𝒆} _ {g})(𝒁 _ {g}^{\prime}\widehat{𝒆} _ {g})^{\prime} \ge 0$ is a sum of $G$ rank-at-most-1 outer products, so $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽} _ {\beta}) \le \mathop{\mathrm{rank}}\nolimits(\widehat{𝑺}) \le G$, necessitating $G \ge k$ (in practice $G \gg k$) for $\widehat{𝑽} _ {\beta}$ to be invertible! Rigorous asymptotic normality of $\widehat{\beta} _ {2\mathrm{sls}}$ and consistency of studentized cluster-robust inference under heterogeneous cluster sizes $(n _ {g}) _ {g=1}^{G}$ as $G \to \infty$ are proved in Hansen and Lee (2019, Theorem 8) and Hansen and Lee (2019, Theorem 9): assuming independent clusters $(𝒀 _ {g}, 𝑿 _ {g}, 𝒁 _ {g}) _ {g=1}^{G}$, $\sum _ {g=1}^{G}𝔼[𝒁 _ {g}^{\prime}𝒆 _ {g}] = 0$, uniform $L^{r}$ ($r \gt 2$) bounds, full-rank limits of $n^{-1}\sum _ {g=1}^{G}𝔼[𝒁 _ {g}^{\prime}𝒁 _ {g}]$ and $n^{-1}\sum _ {g=1}^{G}𝔼[𝒁 _ {g}^{\prime}𝑿 _ {g}]$, nondegenerate cluster score variance $\boldsymbol{\Omega} _ {G} := \mathop{\mathrm{Var}}\nolimits(\sum _ {g=1}^{G}𝒁 _ {g}^{\prime}𝒆 _ {g})$, and vanishing maximal squared cluster share $\max _ {1 \le g \le G}n _ {g}^{2}/\sum _ {h=1}^{G}n _ {h}^{2} \to 0$ (which rules out a single dominant cluster), $(\widehat{𝑽} _ {\beta})^{-1/2}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$.

**Note.** Defines the cluster-robust 2SLS covariance estimator using the clustered outer-product sum $\widehat{𝑺} = \sum _ {g=1}^G 𝒁 _ g'\widehat{𝒆} _ g\widehat{𝒆} _ g'𝒁 _ g$. Section 12.25 Clustered Dependence. Source passage: Ch_12/Ch_12.md, lines 1530-1553; manuscript p. 363-364.

**Note (references).** (1) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Definition (12.26 generated regressors model and two-step OLS estimator)

**Depends on:** none

**Statement.**
The "two-stage" form of the 2SLS estimator is an example of what is called "estimation with generated regressors". We say a regressor is a **generated** if it is an estimate of an idealized regressor or if it is a function of estimated parameters. Typically, a generated regressor $\widehat{W}$ is an estimate of an unobserved ideal regressor $W$. As an estimate, $\widehat{W} _ {i}$ is a function of the full sample not just observation $i$. Hence it is not "i.i.d." as it is dependent across observations which invalidates the conventional regression assumptions. Consequently, the sampling distribution of regression estimates is affected. Unless this is incorporated into our inference methods, covariance matrix estimates and standard errors will be incorrect.

The econometric theory of generated regressors was developed by Pagan (1984) for linear models and extended to nonlinear models and more general two-step estimators by Pagan (1986). Independently, similar results were obtained by Murphy and Topel (1985). Here we focus on the linear model:

$$
    \begin{aligned}
    Y & =W^{\prime} \beta+v  \qquad (12.48)\cr
    W & =𝑨^{\prime} Z \cr
    𝔼[Z v] & =0 .
    \end{aligned}
$$

The observables are $(Y, Z)$. We also have an estimate $\widehat{𝑨}$ of $𝑨$.

Given $\widehat{𝑨}$ we construct the estimate $\widehat{W} _ {i}=\widehat{𝑨}^{\prime} Z _ {i}$ of $W _ {i}$, replace $W _ {i}$ in (12.48) with $\widehat{W} _ {i}$, and then estimate $\beta$ by least squares, resulting in the estimator

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} Y _ {i}\right) . \qquad (12.49)
$$

The regressors $\widehat{W} _ {i}$ are called **generated regressors**. The properties of $\widehat{\beta}$ are different than least squares with i.i.d. observations because the generated regressors are themselves estimates.

**Note (addendum).** Mathematical completion: In the linear generated-regressor model (12.48) ($Y = W^{\prime}\beta + v$, $W = 𝑨^{\prime}Z \in ℝ^{k}$, $𝔼[Z v] = 0$ with $Z \in ℝ^{\ell}$ and $𝑨 \in ℝ^{\ell \times k}$), assuming $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert Z\Vert^{2} \lt \infty$, note that $𝔼[Wv] = 𝑨^{\prime}𝔼[Zv] = 0$ automatically, and $\beta$ is uniquely identified from $𝔼[Z(Y - Z^{\prime}𝑨\beta)] = 0$ (when $𝑨$ is identified) if and only if $𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$, which requires $\ell \ge k$ and $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$ when $𝔼[ZZ^{\prime}] \gt 0$. In finite samples, the two-step OLS estimator $\widehat{\beta}$ in (12.49) exists and is unique if and only if $\sum _ {i=1}^{n}\widehat{W} _ {i}\widehat{W} _ {i}^{\prime} = \widehat{𝑨}^{\prime}(\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime})\widehat{𝑨} \gt 0$ (requiring $\mathop{\mathrm{rank}}\nolimits(𝒁\widehat{𝑨}) = k$). Because $\widehat{W} _ {i} = \widehat{𝑨}^{\prime}Z _ {i}$ depends on the full sample through $\widehat{𝑨}$, when $\sqrt{n}(\widehat{𝑨} - 𝑨) = O _ {p}(1)$ the centered expansion $\sqrt{n}(\widehat{\beta} - \beta) = (\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\widehat{𝑨})^{-1}\big[\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\sqrt{n}(𝑨 - \widehat{𝑨})\beta + \widehat{𝑨}^{\prime}(n^{-1/2}\sum _ {i=1}^{n}Z _ {i}v _ {i})\big]$ from (12.50) contains an $O _ {p}(1)$ first-stage estimation term $\sqrt{n}(𝑨 - \widehat{𝑨})\beta$ whenever ${\beta \neq 0}$, which is an instance of general two-step M/GMM plug-in asymptotics (Pagan (1984, Theorem 3); Murphy and Topel (1985, Theorem 1); Newey and McFadden (1994, Theorem 6.1)).

**Note.** Defines generated regressors $\widehat{W} _ i = \widehat{𝑨}'Z _ i$ in the linear model (12.48) and the two-step OLS estimator $\widehat{\beta}$ in (12.49). Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1557-1577; manuscript p. 364.

**Note (references).** (1) Murphy, Kevin M. and Robert H. Topel (1985): “Estimation and inference in two-step econometric models,” *Journal of Business and Economic Statistics*, 3, 370-379. · [DOI 10.1080/07350015.1985.10509471](https://doi.org/10.1080/07350015.1985.10509471) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877) (4) Pagan, Adrian (1986): “Two stage and related estimators and their applications,” *Review of Economic Studies*, 53, 517-538. · [DOI 10.2307/2297604](https://doi.org/10.2307/2297604)

---

### Theorem 12.9

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator)

**Regime.** i.i.d.; model (12.48) with E[Y^4] < inf, E&#124;&#124;Z&#124;&#124;^4 < inf, A' E[ZZ'] A > 0, A_hat ->\_p A, W_hat_i = (W_1i, W_hat_2i), under H_0: beta_2 = 0

**Delivers.** null asymptotic normality sqrt(n)(beta_hat - beta) ->\_d N(0, V_beta) with unadjusted sandwich estimator V_hat_beta ->\_p V_beta and chi^2_q limit of W

**Statement.**
**Theorem 12.9** Take model (12.48) with $𝔼\left[Y^{4}\right]\lt\infty, 𝔼\Vert Z\Vert^{4}\lt\infty, 𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\gt$ $0, \widehat{𝑨} \rightarrow _ {p} 𝑨$, and $\widehat{W} _ {i}=\left(W _ {1 i}, \widehat{W} _ {2 i}\right)$. Under $ℍ _ {0}: \beta _ {2}=0$, as $n \rightarrow \infty, \sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ }$ $\mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}$ is given in (12.51). For $\widehat{𝑽} _ {\beta}$ given in (12.52), $\widehat{𝑽} _ {\beta} \underset{p}{\longrightarrow} 𝑽 _ {\beta}$. Furthermore, $W \underset{d}{\longrightarrow} \chi _ {q}^{2}$ where $q=\mathop{\mathrm{dim}}\nolimits\left(\beta _ {2}\right)$. For $c$ satisfying $\alpha=1-G _ {q}(c)$, $ℙ\left[W\gt c \mid ℍ _ {0}\right] \rightarrow \alpha$, so the test "Reject $ℍ _ {0}$ if $W\gt c$ " has asymptotic size $\alpha$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =W^{\prime} \beta+v  \qquad (12.48)\cr
    W & =𝑨^{\prime} Z \cr
    𝔼[Z v] & =0 .
    \end{aligned}
$$

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} Y _ {i}\right) . \qquad (12.49)
$$

**Proof.**
The goal is to obtain a distributional approximation for $\widehat{\beta}$ in order to construct standard errors, confidence intervals, and tests. Start by substituting equation (12.48) into (12.49). We obtain

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i}\left(W _ {i}^{\prime} \beta+v _ {i}\right)\right) .
$$

Next, substitute $W _ {i}^{\prime} \beta=\widehat{W} _ {i}^{\prime} \beta+\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta$. We obtain

$$
    \widehat{\beta}-\beta=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i}\left(\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta+v _ {i}\right)\right) . \qquad (12.50)
$$

Effectively, this shows that the distribution of $\widehat{\beta}-\beta$ has two random components, one due to the conventional regression component and the second due to the generated regressor. Conventional variance estimators do not address this second component and thus will be biased.

Interestingly, the distribution in (12.50) dramatically simplifies in the special case that the "generated regressor term" $\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta$ disappears. This occurs when the slope coefficients on the generated regressors are zero. To be specific, partition $W _ {i}=\left(W _ {1 i}, W _ {2 i}\right), \widehat{W} _ {i}=\left(W _ {1 i}, \widehat{W} _ {2 i}\right)$, and $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ so that $W _ {1 i}$ are the conventional observed regressors and $\widehat{W} _ {2 i}$ are the generated regressors. Then $\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta=$ $\left(W _ {2 i}-\widehat{W} _ {2 i}\right)^{\prime} \beta _ {2}$. Thus if $\beta _ {2}=0$ this term disappears. In this case (12.50) equals

$$
    \widehat{\beta}-\widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} v _ {i}\right) .
$$

This is a dramatic simplification.

Furthermore, since $\widehat{W} _ {i}=\widehat{𝑨}^{\prime} Z _ {i}$ we can write the estimator as a function of sample moments:

$$
    \sqrt{n}(\widehat{\beta}-\beta)=\left(\widehat{𝑨}^{\prime}\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}\right) \widehat{𝑨}\right)^{-1} \widehat{𝑨}^{\prime}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} v _ {i}\right) .
$$

If $\widehat{𝑨} \xrightarrow[p]{ } 𝑨$ we find from standard manipulations that $\sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1}\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime} v^{2}\right] 𝑨\right)\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1} . \qquad (12.51)
$$

The conventional asymptotic covariance matrix estimator for $\widehat{\beta}$ takes the form

$$
    \widehat{𝑽} _ {\beta}=\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime} \mkern0mu \widehat{v} _ {i}^{2}\right)\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1} \qquad (12.52)
$$

where $\widehat{v} _ {i}=Y _ {i}-\widehat{W} _ {i}^{\prime} \widehat{\beta}$. Under the given assumptions, $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$. Thus inference using $\widehat{𝑽} _ {\beta}$ is asymptotically valid. This is useful when we are interested in tests of $\beta _ {2}=0$. Often this is of major interest in applications.

To test $ℍ _ {0}: \beta _ {2}=0$ we partition $\widehat{\beta}=\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ and construct a conventional Wald statistic

$$
    W=n \widehat{\beta} _ {2}^{\prime}\left(\left[\widehat{𝑽} _ {\beta}\right] _ {22}\right)^{-1} \widehat{\beta} _ {2} .
$$

**Note (printed slip).** In the proof, the simplified centered display under $\beta _ 2 = 0$ prints $\widehat{\beta} - \widehat{\beta}$ on the left-hand side; read $\widehat{\beta} - \beta$.

**Note (addendum).** Mathematical completion: Two omitted regularity conditions and a complete proof of $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ are needed for Lean 4 formalization (Pagan (1984, Theorem 3(i))): (1) *Exact hypotheses*: In addition to i.i.d. observations $(Y _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfying (12.48) with $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert Z\Vert^{4} \lt \infty$, $𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$, and $\widehat{𝑨} \xrightarrow{p} 𝑨$, non-degeneracy and well-posedness of the Wald statistic $W = n\widehat{\beta} _ {2}^{\prime}([\widehat{𝑽} _ {\beta}] _ {22})^{-1}\widehat{\beta} _ {2}$ require $[𝑽 _ {\beta}] _ {22} \gt 0$ (for example, $𝑨^{\prime}𝔼[ZZ^{\prime}v^{2}]𝑨 \gt 0$; counterexample if omitted: if $v \equiv 0$ $ℙ$-a.s., all printed assumptions hold when $Y = W _ {1}^{\prime}\beta _ {1}$ has $𝔼[Y^{4}] \lt \infty$, yet $\widehat{𝑽} _ {\beta} = 0$ identically so $W$ is undefined!). Also, writing $\widehat{W} _ {i} = (W _ {1i}^{\prime}, \widehat{W} _ {2i}^{\prime})^{\prime} = \widehat{𝑨}^{\prime}Z _ {i}$ means $W _ {1i} = 𝑨 _ {1}^{\prime}Z _ {i}$ is a known linear sub-block of $Z _ {i}$ so the first $k _ {1}$ columns of $\widehat{𝑨}$ equal the deterministic matrix $𝑨 _ {1}$ while the remaining $q = \mathop{\mathrm{dim}}\nolimits(\beta _ {2})$ columns $\widehat{𝑨} _ {2} \xrightarrow{p} 𝑨 _ {2}$. (2) *Moment verification and consistency of* $\widehat{𝑽} _ {\beta}$ *under* $ℍ _ {0} : \beta _ {2} = 0$: Under $\beta _ {2} = 0$, $W _ {i}^{\prime}\beta = W _ {1i}^{\prime}\beta _ {1} = Z _ {i}^{\prime}𝑨 _ {1}\beta _ {1} = Z _ {i}^{\prime}𝑨\beta$, so $v _ {i} = Y _ {i} - Z _ {i}^{\prime}𝑨\beta$ satisfies $(𝔼[v^{4}])^{1/4} \le (𝔼[Y^{4}])^{1/4} + \Vert 𝑨\beta\Vert(𝔼\Vert Z\Vert^{4})^{1/4} \lt \infty$ (`Result (Minkowski's Inequality B.34)`) and $𝔼\Vert Zv\Vert^{2} \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[v^{4}])^{1/2} \lt \infty$ (`Result (Cauchy-Schwarz Inequality B.32)`). By Khinchin's WLLN (`Theorem 6.1`) and the Lindeberg–Lévy CLT (`Theorem 6.3`), $\widehat{𝑸} _ {ZZ} := n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime} \xrightarrow{p} 𝔼[ZZ^{\prime}]$ and $n^{-1/2}\sum _ {i=1}^{n}Z _ {i}v _ {i} \xrightarrow{d} \mathrm{N}(0, 𝔼[ZZ^{\prime}v^{2}])$; since $\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\widehat{𝑨} \xrightarrow{p} 𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$, Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`) yields $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$. Next, write $\widehat{v} _ {i} = Y _ {i} - \widehat{W} _ {i}^{\prime}\widehat{\beta} = v _ {i} - Z _ {i}^{\prime}\delta _ {n}$ where $\delta _ {n} := \widehat{𝑨}\widehat{\beta} - 𝑨\beta \xrightarrow{p} 0$. By the exact Frobenius bound of `Theorem 12.3`, $\Vert n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}(\widehat{v} _ {i}^{2} - v _ {i}^{2})\Vert _ {F} \le 2\Vert\delta _ {n}\Vert(n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{3}\vert v _ {i}\vert) + \Vert\delta _ {n}\Vert^{2}(n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{4}) \xrightarrow{p} 0$ because $𝔼[\Vert Z\Vert^{3}\vert v\vert] \le (𝔼\Vert Z\Vert^{4})^{3/4}(𝔼[v^{4}])^{1/4} \lt \infty$ (`Result (Hölder's Inequality B.31)`). Multiplying on left and right by $\widehat{𝑨}^{\prime}$ and $\widehat{𝑨}$ gives $n^{-1}\sum _ {i=1}^{n}\widehat{W} _ {i}\widehat{W} _ {i}^{\prime}\widehat{v} _ {i}^{2} \xrightarrow{p} 𝑨^{\prime}𝔼[ZZ^{\prime}v^{2}]𝑨$, hence $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, $[\widehat{𝑽} _ {\beta}] _ {22} \xrightarrow{p} [𝑽 _ {\beta}] _ {22} \gt 0$, and $W \xrightarrow{d} \chi _ {q}^{2}$ exactly as in `Theorem 12.6`.

**Note.** The derivation precedes the theorem box, showing that under $ℍ _ 0: \beta _ 2 = 0$ the generated-regressor estimation-error term in (12.50) vanishes, and defining $𝑽 _ \beta$ in (12.51), $\widehat{𝑽} _ \beta$ in (12.52), and the Wald statistic $W$. Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1633-1633; proof lines 1585-1631; manuscript p. 365.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/GeneratedRegressors.lean#L441-L1074)

---

[Previous part](part_06.md) · [Next part](part_08.md)
