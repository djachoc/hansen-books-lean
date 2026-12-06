[Econometrics: records](../README.md) / [`ch12`](README.md)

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
