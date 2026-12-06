[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.19 clustered series regression and CR1 CR3 variance estimators)

**Depends on:** Definition (20.1 series least squares estimator)

**Statement.**
Clustered observations are $\left(Y _ {i g}, X _ {i g}\right)$ for individuals $i=1, \ldots, n _ {g}$ in cluster $g=1, \ldots, G$. The model is

$$
    \begin{aligned}
    Y _ {i g} & =m\left(X _ {i g}\right)+e _ {i g} \cr
    𝔼\left[e _ {i g} \mid 𝑿 _ {g}\right] & =0
    \end{aligned}
$$

where $𝑿 _ {g}$ is the stacked $X _ {i g}$. Stack $Y _ {i g}$ and $e _ {i g}$ into cluster-level variables $𝒀 _ {g}$ and $𝒆 _ {g}$.

The series regression model using cluster-level notation is $𝒀 _ {g}=𝑿 _ {g} \beta _ {K}+𝒆 _ {K g}$. We can write the series estimator as

$$
    \widehat{\beta} _ {K}=\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒀 _ {g}\right) .
$$

The cluster-level residual vector is $\widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta} _ {K}$.

As for parametric regression with clustered observations the standard assumption is that the clusters are mutually independent but dependence within each cluster is unstructured. We therefore use the same variance formulae as used for parametric regression. The standard estimator is

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR} 1}=\left(\frac{G}{G-1}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} \widehat{𝒆} _ {g} \widehat{𝒆} _ {g}^{\prime} 𝑿 _ {g}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} .
$$

An alternative is to use the delete-cluster prediction error $\widetilde{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widetilde{\beta} _ {K,-g}$ where

$$
    \widetilde{\beta} _ {K,-g}=\left(\sum _ {j \neq g} 𝑿 _ {j}^{\prime} 𝑿 _ {j}\right)^{-1}\left(\sum _ {j \neq g} 𝑿 _ {j}^{\prime} 𝒀 _ {j}\right)
$$

leading to the estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR} 3}=\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} \tilde{𝒆} _ {g} \widetilde{𝒆} _ {g}^{\prime} 𝑿 _ {g}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} .
$$

There is no current theory on how to select the number of series terms $K$ for clustered observations. A reasonable choice is to minimize the delete-cluster cross-validation criterion $\mathrm{CV}(K)=\sum _ {g=1}^{G} \widetilde{𝒆} _ {g}^{\prime} \widetilde{𝒆} _ {g}$.

**Note (addendum).** Mathematical completion: Both the leave-one-cluster-out residual $\tilde{𝒆} _ {Kg} = (𝑰 _ {n _ {g}} - 𝑯 _ {Kgg})^{-1}\widehat{𝒆} _ {Kg}$ ($𝑯 _ {Kgg} := 𝑿 _ {Kg}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}𝑿 _ {Kg}^{\prime}$) used in cluster CV and the CR3 variance estimator require $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$ and $\det(𝑰 _ {n _ {g}} - 𝑯 _ {Kgg}) \ne 0$ for every cluster $g = 1, \dots, G$; by the Woodbury matrix identity, $𝑰 _ {n _ {g}} - 𝑯 _ {K g g}$ is invertible if and only if the cluster-deleted design matrix $𝑿 _ {K,(-g)}$ satisfies $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}^{\prime}𝑿 _ {K} - 𝑿 _ {Kg}^{\prime}𝑿 _ {Kg}) = K$ (necessitating $n - n _ {g} \ge K$ and failing if a spline knot subinterval contains observations from only a single cluster $g$), and both CR1 (for $G \gt 1, n \gt K$) and CR3 are positive semidefinite sums of $G$ cluster outer products. Asymptotic validity of cluster-robust series inference as $G \to \infty$ requires independent clusters, controlled cluster heterogeneity $\max _ {1 \le g \le G} n _ {g}$ so the cluster-level standardized Gram matrix satisfies Matrix Bernstein ($\frac{\zeta _ {K}^{2}(\max _ {g} n _ {g})\log K}{n} \to 0$ when $n = \sum _ {g=1}^{G} n _ {g}$, ensuring $\max _ {g}\Vert 𝑯 _ {Kgg}\Vert \le 2(\max _ {g} n _ {g})\zeta _ {K}^{2}/n \to 0$ w.p.a. 1), non-dominating cluster variance shares $\frac{\max _ {g} n _ {g}^{2}}{n} \to 0$ for the cluster Lindeberg CLT (Hansen and Lee (2019, Assumption 2, Theorem 2, and Theorem 8)), and undersmoothing relative to the cluster standard error.

**Note.** Defines clustered series regression over $G$ mutually independent clusters, the cluster-robust covariance estimators $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR1}}$ and delete-cluster $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR3}}$, and the delete-cluster cross-validation criterion $\mathrm{CV}(K) = \sum _ {g=1}^G \widetilde{𝒆} _ g^{\prime} \widetilde{𝒆} _ g$. Note that the text uses $𝑿 _ g$ first for the stacked raw regressors $X _ {i g}$ in $𝔼[e _ {i g} \mid 𝑿 _ g] = 0$ and immediately thereafter for the $n _ g \times K$ cluster matrix of series basis regressors in $𝒀 _ g = 𝑿 _ g \beta _ K + 𝒆 _ {K g}$. Section 20.19 Clustered Observations. Source passage: Ch_20/Ch_20.md, lines 694-731; manuscript p. 727.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)
