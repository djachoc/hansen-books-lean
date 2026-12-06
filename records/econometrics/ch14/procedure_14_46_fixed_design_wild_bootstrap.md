[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.46 fixed design wild bootstrap)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model), Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
**Fixed Design Wild Bootstrap**

1. Write the sample as $\left\lbrace Y _ {t}, X _ {t}, \widehat{e} _ {t}\right\rbrace$ where $X _ {t}=\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ contains the lagged values used in estimation and $\widehat{e} _ {t}$ are the residuals.
2. Fix the regressors $X _ {t}$ and residuals $\widehat{e} _ {t}$ at their sample values.
3. Simulate i.i.d. auxiliary random variables $\xi _ {t}^{\ast}$ with mean zero and variance one. See Section 10.29 for a discussion of choices.
4. Set $e _ {t}^{\ast}=\xi _ {t}^{\ast} \widehat{e} _ {t}$ and $Y _ {t}^{\ast}=X _ {t}^{\prime} \widehat{\beta}+e _ {t}^{\ast}$.

This construction is similar to the pairwise and fixed design bootstrap combined with the wild bootstrap. This imposes the conditional mean assumption on the error but allows heteroskedasticity.

**Note (printed slip).** Step 1 defines $X _ {t}=(Y _ {t-1},\ldots,Y _ {t-p})^{\prime}$ without an intercept while Step 4 writes $Y _ {t}^{\ast}=X _ {t}^{\prime}\widehat{\beta}+e _ {t}^{\ast}$ using $\widehat{\beta}$ for the estimated regression coefficient vector (include ${1}$ in $X _ {t}$ if an intercept was estimated).

**Note (addendum).** Mathematical completion: Given external i.i.d. multipliers $\xi _ t^\ast$ independent of the data with $𝔼^\ast[\xi _ t^\ast] = 0$, $𝔼^\ast[\xi _ t^{\ast2}] = 1$, and $𝔼^\ast\vert\xi _ t^\ast\vert^{2+\delta} \lt \infty$ (such as Rademacher $ℙ^\ast(\xi _ t^\ast = \pm 1) = 1/2$, Mammen's two-point law, or $\mathrm{N}(0, 1){}$), setting $Y _ t^\ast = X _ t'\widehat{\beta} + \widehat{e} _ t \xi _ t^\ast$ yields $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) = \widehat{𝑸}^{-1}\big(\frac{1}{\sqrt{n}}\sum _ {t=1}^n X _ t \widehat{e} _ t \xi _ t^\ast\big)$. Conditional on the sample $(Y _ 1, X _ 1), \dots, (Y _ n, X _ n)$, the summands $w _ {nt}^\ast := n^{-1/2}X _ t \widehat{e} _ t \xi _ t^\ast$ are **mutually independent** with $𝔼^\ast[w _ {nt}^\ast] = 0$ and exact conditional covariance $\sum _ {t=1}^n 𝔼^\ast[w _ {nt}^\ast w _ {nt}^{\ast\prime}] = \frac{1}{n}\sum _ {t=1}^n X _ t X _ t'\widehat{e} _ t^2 = \widehat{\Sigma}$! Under `Theorem 14.30` / `Theorem 14.35` ($𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼\vert Y _ t\vert^4 + 𝔼\Vert X _ t\Vert^4 \lt \infty$, $𝑸 \gt 0$, ${\Sigma \gt 0}$), $\widehat{\Sigma} \xrightarrow{p} \Sigma$ (`Theorem 14.33`) and $\frac{1}{n^2}\sum _ {t=1}^n \Vert X _ t\Vert^4 \widehat{e} _ t^4 = O _ p(n^{-1}) \xrightarrow{p} 0$ (since $\max _ {1 \le t \le n} \Vert X _ t\Vert^2 \widehat{e} _ t^2 / n \xrightarrow{p} 0$ by stationarity and $𝔼[\Vert X _ t\Vert^2 e _ t^2] \lt \infty$), verifying the conditional Lindeberg condition (`Theorem 6.4`) and proving $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑸^{-1}\Sigma 𝑸^{-1})$ in probability (Gonçalves and Kilian (2004, Theorem 3.2))! However, because $\xi _ t^\ast$ are independent across $t$, $𝔼^\ast[w _ {nt}^\ast w _ {ns}^{\ast\prime}] = 𝟎$ for $t \ne s$, so the standard wild bootstrap remains inconsistent if $e _ t$ is serially correlated (requiring a dependent/block wild bootstrap, Shao (2010)).

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2166-2173; manuscript p. 498-499.

**Note (references).** (1) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030) (2) Shao, Xiaofeng (2010): “The dependent wild bootstrap,” *Journal of the American Statistical Association*, 105, 218-235. · [DOI 10.1198/jasa.2009.tm08744](https://doi.org/10.1198/jasa.2009.tm08744)
