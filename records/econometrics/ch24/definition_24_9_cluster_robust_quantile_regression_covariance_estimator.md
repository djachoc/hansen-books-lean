[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.9 cluster-robust quantile regression covariance estimator)

**Depends on:** Definition (24.8 quantile regression covariance matrix estimators)

**Statement.**
Under clustered dependence the asymptotic covariance matrix changes. In the formula $𝑽 _ {\tau}=𝑸 _ {\tau}^{-1} \Omega _ {\tau} 𝑸 _ {\tau}^{-1}$ the matrix $𝑸 _ {\tau}$ is unaltered but $\Omega _ {\tau}$ changes to

$$
    \Omega _ {\tau}^{\text {cluster }}=\lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {g=1}^{G} 𝔼\left[\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \psi _ {\ell g \tau}\right)\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \psi _ {\ell g \tau}\right)^{\prime}\right] .
$$

This can be estimated as

$$
    \widehat{\Omega} _ {\tau}^{\text {cluster }}=\frac{1}{n} \sum _ {g=1}^{G}\left[\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \widehat{\psi} _ {\ell g \tau}\right)\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \widehat{\psi} _ {\ell g \tau}\right)^{\prime}\right] .
$$

This leads to the cluster-robust asymptotic covariance matrix estimator $\widehat{𝑽} _ {\tau}^{\text {cluster }}=\widehat{𝑸} _ {\tau}^{-1} \widehat{\Omega} _ {\tau}^{\text {cluster }} \widehat{𝑸} _ {\tau}^{-1}$.

**Note (addendum).** Mathematical completion: Formally, $n = \sum _ {g=1}^{G}n _ {g}$ observations are partitioned into $G$ mutually independent clusters with unrestricted within-cluster dependence. Writing $s _ {g\tau} := \sum _ {\ell=1}^{n _ {g}}X _ {\ell g}\psi _ {\ell g\tau}$ and $\widehat{s} _ {g\tau} := \sum _ {\ell=1}^{n _ {g}}X _ {\ell g}\widehat{\psi} _ {\ell g\tau}$, $\widehat{\Omega} _ {\tau}^{\text{cluster}} = n^{-1}\sum _ {g=1}^{G}\widehat{s} _ {g\tau}\widehat{s} _ {g\tau}^{\prime} \ge 0$ is always positive semidefinite with $\mathop{\mathrm{rank}}\nolimits(\widehat{\Omega} _ {\tau}^{\text{cluster}}) \le G$ ($G \ge k$ is necessary for nonsingularity). Identifying $\Omega _ {\tau}^{\text{cluster}}$ with the asymptotic variance of $n^{-1/2}\sum _ {g=1}^{G}s _ {g\tau}$ requires cluster-sum orthogonality $𝔼[s _ {g\tau}] = 0$ (e.g. identical marginal laws with $𝔼[X _ {\ell g}\psi _ {\ell g\tau}] = 0$ and $ℙ[e _ {\ell g} = 0 \mid X _ {\ell g}] = 0$), while if marginal laws vary across clusters the expected Hessian generalizes by linearity of expectation to $𝑸 _ {\tau} = \lim _ {n \to \infty} n^{-1}\sum _ {g=1}^{G}\sum _ {\ell=1}^{n _ {g}}𝔼[X _ {\ell g}X _ {\ell g}^{\prime}f _ {\ell g\tau}(0 \mid X _ {\ell g})]$; asymptotic normality and consistency $\widehat{\Omega} _ {\tau}^{\text{cluster}} \xrightarrow{p} \Omega _ {\tau}^{\text{cluster}}$ require $G \to \infty$ with non-dominating cluster sizes such as $(\max _ {1 \le g \le G} n _ {g}^{2})/n \to 0$ under uniform $L^{2+\delta}$ regressor bounds (Hansen and Lee (2019, Theorem 2) and Hansen and Lee (2019, Theorem 3); Parente and Santos Silva (2016)).

**Note.** Section 24.9 Clustered Dependence. Source passage: Ch_24/Ch_24.md, lines 415-427; manuscript p. 800.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (2) Parente, Paulo M. D. C. and J. M. C. Santos Silva (2016): “Quantile regression with clustered data,” *Journal of Econometric Methods*, 5, 1-15. · [DOI 10.1515/jem-2014-0011](https://doi.org/10.1515/jem-2014-0011)
