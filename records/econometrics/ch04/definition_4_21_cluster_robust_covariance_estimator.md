[Econometrics: records](../README.md) / [`ch04`](README.md)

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
