[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.13 cluster-robust GMM estimator and covariance matrix)

**Depends on:** Definition 13.1, Definition (13.6 one-step GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.11 iterated GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Statement.**
The structural equation for the $g^{t h}$ cluster can be written as the matrix system $𝒀 _ {g}=𝑿 _ {g} \beta+𝒆 _ {g}$. Using this notation the centered GMM estimator with weight matrix $𝑾$ can be written as

$$
    \widehat{\beta} _ {\mathrm{gmm}}-\beta=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁 𝑾\left(\sum _ {g=1}^{G} \mkern0mu 𝒁 _ {g}^{\prime} 𝒆 _ {g}\right) .
$$

The cluster-robust covariance matrix estimator for $\widehat{\beta} _ {\mathrm{gmm}}$ is

$$
    \widehat{𝑽} _ {\beta}=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁 𝑾 \widehat{𝑺} 𝑾 𝒁^{\prime} 𝑿\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} \qquad (13.12)
$$

with

$$
    \widehat{𝑺}=\sum _ {g=1}^{G} 𝒁 _ {g}^{\prime} \widehat{𝒆} _ {g} \widehat{𝒆} _ {g}^{\prime} 𝒁 _ {g} \qquad (13.13)
$$

and the clustered residuals

$$
    \widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta} _ {\mathrm{gmm}} . \qquad (13.14)
$$

The cluster-robust estimator (13.12) is appropriate for the one-step or two-step GMM estimator. It is also appropriate for the iterated estimator when the latter uses a conventional (non-clustered) efficient weight matrix. However in the clustering context it is more natural to use a cluster-robust weight matrix such as $𝑾=\widehat{𝑺}^{-1}$ where $\widehat{𝑺}$ is a cluster-robust covariance estimator as in (13.13) based on a one-step or iterated residual. This gives rise to the cluster-robust GMM estimator

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝒀 . \qquad (13.15)
$$

An appropriate cluster-robust covariance matrix estimator is

$$
    \widehat{𝑽} _ {\beta}=\left(𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝑿\right)^{-1}
$$

where $\widehat{𝑺}$ is calculated using the final residuals.

To implement a cluster-robust weight matrix use the 2SLS estimator for first step. Compute the cluster residuals (13.14) and covariance matrix (13.13). Then (13.15) is the two-step GMM estimator. Iterating the residuals and covariance matrix until convergence we obtain the iterated GMM estimator.

**Note (addendum).** Mathematical completion: Three structural details are critical when formalizing (13.12)–(13.15): (1) *Sampling-variance vs asymptotic-variance scaling*: Unlike (13.10)–(13.11) in Section 13.12 (which normalize $\widehat{𝑸} = n^{-1}𝒁^{\prime}𝑿$ and $\widehat{\Omega} = O _ {p}(1)$ so standard errors take square roots of $n^{-1}\widehat{𝑽} _ {\beta}$), (13.12) and $\widehat{𝑽} _ {\beta} = (𝑿^{\prime}𝒁\widehat{𝑺}^{-1}𝒁^{\prime}𝑿)^{-1}$ use unnormalized sums $𝑿^{\prime}𝒁$ and $\widehat{𝑺} = \sum _ {g=1}^{G}𝒁 _ {g}^{\prime}\widehat{𝒆} _ {g}\widehat{𝒆} _ {g}^{\prime}𝒁 _ {g} = n\widehat{\Omega} _ {\mathrm{cl}}$; consequently $\widehat{𝑽} _ {\beta}$ here directly estimates the finite-sample variance $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{gmm}}]$, and cluster-robust standard errors are $\sqrt{(\widehat{𝑽} _ {\beta}) _ {jj}}$ *without* dividing by $n$ a second time! (2) *Cluster-count rank bound*: Since $\widehat{𝑺} = \sum _ {g=1}^{G}\widehat{s} _ {g}\widehat{s} _ {g}^{\prime}$ ($\widehat{s} _ {g} := 𝒁 _ {g}^{\prime}\widehat{𝒆} _ {g} \in ℝ^{\ell}$) is a sum of $G$ rank-one outer products, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑺}) \le \min(\ell, G)$ (and $\le \min(\ell, G - 1)$ if $\widehat{s} _ {g}$ is centered), so cluster-efficient GMM (13.15) requires $G \ge \ell$ ($G \ge \ell + 1$ when centered) for $\widehat{𝑺}^{-1}$ to exist. (3) *Asymptotic validity*: Under $G$ mutually independent clusters with $𝔼[𝒁 _ {g}^{\prime}𝒆 _ {g}] = 0$, $\lambda _ {\min}(n^{-1}\sum _ {g=1}^{G}𝔼[𝒁 _ {g}^{\prime}𝒆 _ {g}𝒆 _ {g}^{\prime}𝒁 _ {g}]) \ge \lambda \gt 0$, full column rank $k$ of $n^{-1}\sum _ {g=1}^{G}𝔼[𝒁 _ {g}^{\prime}𝑿 _ {g}]$, uniform $L^{r}$ moment bounds ($r \ge 4$ for residual plug-in), and non-dominating cluster sizes $(\sum _ {g=1}^{G}n _ {g}^{r})^{2/r}/n \le C \lt \infty$ with $\max _ {g \le G} n _ {g}^{2}/n \to 0$ ($G \to \infty$), Hansen and Lee (2019, Theorem 2), Hansen and Lee (2019, Theorem 3), and Hansen and Lee (2019, Theorem 9) yield self-normalized Gaussianity $\widehat{𝑽} _ {\beta}^{-1/2}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$ even when components converge at heterogeneous rates between $n^{-1/2}$ and $G^{-1/2}$.

**Note.** Section 13.13 Clustered Dependence. Source passage: Ch_13/Ch_13.md, lines 331-369; manuscript p. 422-423.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)
