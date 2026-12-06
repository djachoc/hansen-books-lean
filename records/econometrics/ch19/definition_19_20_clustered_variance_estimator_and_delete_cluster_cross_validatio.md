[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.20 clustered variance estimator and delete-cluster cross-validation)

**Depends on:** Definition (19.20 clustered local linear estimator and delete-cluster prediction errors)

**Statement.**
The variance of (19.21), conditional on the regressors $𝑿$, is

$$
    𝑽 _ {\widehat{\beta}}(x)=\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝑺 _ {g}(x) 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1} \qquad (19.24)
$$

where $𝑺 _ {g}=𝔼\left[𝒆 _ {g} 𝒆 _ {g}^{\prime} \mid 𝑿 _ {g}\right]$. The covariance matrix (19.24) can be estimated by replacing $𝑺 _ {g}$ with an estimator of $𝒆 _ {g} 𝒆 _ {g}^{\prime}$. Based on analogy with regression estimation we suggest the delete-cluster prediction errors $\widetilde{𝒆} _ {g}$ as they are not subject to over-fitting. This covariance matrix estimator using this choice is

$$
    \widehat{𝑽} _ {\widehat{\beta}}(x)=\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x) 𝑲 _ {g}(x) \widetilde{𝒆} _ {g} \widetilde{𝒆} _ {g}^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x) 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1} . \qquad (19.25)
$$

The standard error for $\widehat{m}(x)$ is the square root of the first diagonal element of $\widehat{𝑽} _ {\widehat{\beta}}(x)$.

There is no current theory on how to select the bandwidth $h$ for nonparametric regression using clustered observations. The Fan-Ghybels ROT bandwidth $h _ {\text {rot }}$ is designed for independent observations so is likely to be a crude choice in the case of clustered observations. Standard cross-validation has similar limitations. A practical alternative is to select the bandwidth $h$ to minimize a delete-cluster cross-valiation criterion. While there is no formal theory to justify this choice, it seems like a reasonable option. The delete-cluster CV criterion is

$$
    \mathrm{CV}(h)=\frac{1}{n} \sum _ {g=1}^{G} \sum _ {i=1}^{n _ {g}} \widetilde{e} _ {i g}^{2}
$$

where $\widetilde{e} _ {i g}$ are the delete-cluster prediction errors (19.23). The delete-cluster CV bandwidth is the value which minimizes this function:

$$
    h _ {\mathrm{cv}}=\underset{h \geq h _ {\ell}}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(h) .
$$

As for the case of conventional cross-validation, it may be valuable to plot $\mathrm{CV}(h)$ against $h$ to verify that the minimum has been obtained and to assess sensitivity.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta}(x) & =\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} K\left(\frac{X _ {i g}-x}{h}\right) Z _ {i g}(x) Z _ {i g}(x)^{\prime}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} K\left(\frac{X _ {i g}-x}{h}\right) Z _ {i g}(x) Y _ {i g}\right) \cr
    & =\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒀 _ {g}\right) . \qquad (19.21)
    \end{aligned}
$$

$$
    \widetilde{e} _ {i g}=Y _ {i g}-\widetilde{\beta} _ {1(-g)}\left(X _ {i g}\right) . \qquad (19.23)
$$

**Note (printed slip).** In equation (19.25), the leading factor $𝒁 _ g(x)$ in both the middle sum $\sum _ {g=1}^G 𝒁 _ g(x) 𝑲 _ g(x) \widetilde{𝒆} _ g \widetilde{𝒆} _ g' 𝑲 _ g(x) 𝒁 _ g(x)$ and the final inverse $(\sum _ {g=1}^G 𝒁 _ g(x) 𝑲 _ g(x) 𝒁 _ g(x))^{-1}$ omits the transpose prime; read $𝒁 _ g(x)'$ in both places to match (19.24) and make the matrix products conformable.

**Note (addendum).** Mathematical completion: In (19.24), $𝑺 _ {g}(x)$ denotes $𝑺 _ {g}(𝑿 _ {g}) = 𝔼[𝒆 _ {g}𝒆 _ {g}^{\prime} \mid 𝑿 _ {g}]$ (which depends on the $n _ {g} \times 1$ cluster regressor vector $𝑿 _ {g}$ rather than the scalar evaluation point $x$); under mutual independence across clusters $g = 1, \dots, G$ and $𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$, $\mathop{\mathrm{cov}}\nolimits(𝒆 _ {g}, 𝒆 _ {j} \mid 𝑿) = 𝟎$ for $g \ne j$ yields (19.24) whenever $𝑴(x) := \sum _ {g=1}^{G}𝒁 _ {g}(x)^{\prime}𝑲 _ {g}(x)𝒁 _ {g}(x) \gt 0$. With the missing transpose primes restored on $𝒁 _ {g}(x)^{\prime}$ in (19.25), the meat matrix $\sum _ {g=1}^{G}𝒖 _ {g}(x)𝒖 _ {g}(x)^{\prime}$ ($𝒖 _ {g}(x) := 𝒁 _ {g}(x)^{\prime}𝑲 _ {g}(x)\widetilde{𝒆} _ {g}$) is a sum of outer products, ensuring $\widehat{𝑽} _ {\widehat{\beta}}(x) \ge 0$ in every finite sample. Asymptotic consistency and normality of $\widehat{m}(x)$ and $\widehat{𝑽} _ {\widehat{\beta}}(x)$ under clustering require the effective number of independent clusters in the local window to diverge: under uniformly bounded cluster sizes $\sup _ {g} n _ {g} \le \bar{N} \lt \infty$ (or the non-dominating cluster condition $(\max _ {1 \le g \le G} n _ {g}^{2})/(\sum _ {g=1}^{G} n _ {g}) \to 0$ of Hansen and Lee (2019, Theorem 2)), this holds when $h \to 0$ and $nh \to \infty$ (hence $Gh \to \infty$), with asymptotic variance of order $(G h)^{-1}$ when within-cluster regressors and errors are strongly correlated. Furthermore, although the text notes there is no asymptotic optimality theory yet for delete-cluster CV, the exact finite-sample expectation identity of `Theorem 19.7` **does** extend to delete-cluster CV: because $𝔼[e _ {ig} \mid 𝑿 _ {g}, ((𝒀 _ {j}, 𝑿 _ {j})) _ {j \ne g}] = 0$, the cross-term vanishes identically and $𝔼[\mathrm{CV} _ {\mathrm{cl}}(h)] = \frac{1}{n}\sum _ {g=1}^{G}\sum _ {i=1}^{n _ {g}}𝔼[e _ {ig}^{2}] + \frac{1}{n}\sum _ {g=1}^{G}\sum _ {i=1}^{n _ {g}}𝔼[(\widetilde{\beta} _ {1(-g)}(X _ {ig}) - m(X _ {ig}))^{2}]$ unbiasedly estimates average out-of-cluster MSE plus noise variance (whereas standard unit-level CV picks up a nonzero bias $-2n^{-1}\sum _ {g=1}^{G}\sum _ {i \ne \ell}𝔼[w _ {i\ell,-i}e _ {\ell g}e _ {ig}]$ from intra-cluster error covariance!).

**Note.** Section 19.20 Clustered Observations. Source passage: Ch_19/Ch_19.md, lines 770-796; manuscript p. 694-695.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)
