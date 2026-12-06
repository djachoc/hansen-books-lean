[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.46 pairwise bootstrap)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model), Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
**Pairwise Bootstrap**

1. Write the sample as $\left\lbrace Y _ {t}, X _ {t}\right\rbrace$ where $X _ {t}=\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ contains the lagged values used in estimation.
2. Apply the traditional nonparametric bootstrap which samples pairs $\left(Y _ {t}^{\ast}, X _ {t}^{\ast}\right)$ i.i.d. from $\left\lbrace Y _ {t}, X _ {t}\right\rbrace$ with replacement to create the bootstrap sample.
3. Create the bootstrap estimates on this bootstrap sample, e.g. regress $Y _ {t}^{\ast}$ on $X _ {t}^{\ast}$.

This construction is essentially the traditional nonparametric bootstrap but applied to the paired sample $\left\lbrace Y _ {t}, X _ {t}\right\rbrace$. It does not mimic the time series correlations across observations. However, it does produce bootstrap statistics with the correct first-order asymptotic distribution under MDS errors. This method may be useful when we are interested in the distribution of nonlinear functions of the coefficient estimates and therefore desire an improvement on the Delta Method approximation.

**Note (addendum).** Mathematical completion: Resampling full tuples $(Y _ i^\ast, X _ i^\ast)$ i.i.d. uniformly from $\lbrace(Y _ t, X _ t) : 1 \le t \le n\rbrace$ makes $(Y _ i^\ast, X _ i^\ast)$ conditionally i.i.d. given the sample with exact bootstrap projection parameter $𝔼^\ast[X _ i^\ast X _ i^{\ast\prime}]^{-1}𝔼^\ast[X _ i^\ast Y _ i^\ast] = \widehat{\beta}$! Setting $\widehat{e} _ i^\ast := Y _ i^\ast - X _ i^{\ast\prime}\widehat{\beta}$ (which equals the resampled OLS residual from the corresponding index $t$), conditional on the data $𝔼^\ast[X _ i^\ast \widehat{e} _ i^\ast] = \frac{1}{n}\sum _ {t=1}^n X _ t \widehat{e} _ t = 0$ and $𝔼^\ast[X _ i^\ast X _ i^{\ast\prime}\widehat{e} _ i^{\ast2}] = \frac{1}{n}\sum _ {t=1}^n X _ t X _ t' \widehat{e} _ t^2 = \widehat{\Sigma}$. Under the MDS + fourth-moment assumptions of `Theorem 14.30` / `Theorem 14.35` ($𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼\vert Y _ t\vert^4 + 𝔼\Vert X _ t\Vert^4 \lt \infty$, $𝑸 \gt 0$), checking the row-wise i.i.d. multivariate Lindeberg condition conditional on the sample (`Theorem 6.4`) shows $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑸^{-1}\Sigma 𝑸^{-1})$ in probability (Freedman (1984), Gonçalves and Kilian (2004, Theorem 3.1)), so the pairwise bootstrap IS first-order valid under conditional heteroskedasticity (including ARCH/GARCH!), whereas if $e _ t$ is serially correlated ($\Omega \ne \Sigma$), i.i.d. tuple resampling destroys cross-period covariances $\Gamma _ u(\ell)$ (${\ell \ne 0}$) and is inconsistent.

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2149-2155; manuscript p. 498.

**Note (references).** (1) Freedman, David A. (1984): “On bootstrapping two-stage least-squares estimates in stationary linear models,” *The Annals of Statistics*, 12, 827-842. · [DOI 10.1214/aos/1176346705](https://doi.org/10.1214/aos/1176346705) (2) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030)
