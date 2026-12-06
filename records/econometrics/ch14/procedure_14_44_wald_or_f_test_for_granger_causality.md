[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.44 Wald or F test for Granger causality)

**Depends on:** Definition (14.41 static distributed lag and AR-DL models), Definition (14.44 Granger causality)

**Statement.**
Granger causality can be tested in AR-DL models using a standard Wald or F test. In the context of model (14.60) we report the F statistic for $\beta _ {1}=\cdots=\beta _ {q}=0$. The test rejects the hypothesis (and thus finds evidence of Granger causality) if the statistic is larger than the critical value (if the p-value is small) and fails to reject the hypothesis (and thus finds no evidence of causality) if the statistic is smaller than the critical value.

**Referenced equations:**

$$
    \Delta \pi _ {t}=\alpha _ {0}+\alpha _ {1} \Delta \pi _ {t-1}+\cdots+\alpha _ {p} \Delta \pi _ {t-p}+\beta _ {1} U _ {t-1}+\cdots+\beta _ {q} U _ {t-q}+e _ {t} . \qquad (14.60)
$$

**Note (addendum).** Mathematical completion: Let $d _ X := \dim(X _ t) \ge 1$, so testing $ℍ _ 0 : \beta _ 1 = \cdots = \beta _ q = 𝟎$ imposes $m := q d _ X$ linear restrictions $𝑹\theta = 𝟎$ on the full $\mathop{\text{AR-DL}}\nolimits$ parameter vector $\theta$. Asymptotic validity of $W = n(𝑹\widehat{\theta})'(𝑹\widehat{𝑽}𝑹')^{-1}(𝑹\widehat{\theta}) \xrightarrow{d} \chi _ m^2$ (and $F = W/m \xrightarrow{d} \chi _ m^2/m$) requires: (i) joint strict stationarity and ergodicity of $(Y _ t, X _ t', Z _ t')'$ with nonsingular full regressor second-moment matrix $𝑸 \gt 0$ (which excludes unit-root $I(1)$ regressors—if $X _ t$ is $I(1)$ and cointegrated or non-stationary, standard Wald Granger tests have non-standard limiting distributions unless lag-augmented as in Sims, Stock, and Watson (1990) or Toda and Yamamoto (1995)!), and (ii) either MDS errors $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ with finite fourth moments and $𝑹𝑸^{-1}\Sigma 𝑸^{-1}𝑹' \gt 0$ when using heteroskedasticity-robust $\widehat{𝑽}$ (`Theorem 14.35`, `Theorem 14.33`), OR mixing and $r \gt 8$ moment conditions with $M \to \infty, M^2/n \to 0$ and $𝑹𝑸^{-1}\Omega 𝑸^{-1}𝑹' \gt 0$ when using Newey-West HAC $\widehat{𝑽} _ {\mathrm{nw}}$ (`Theorem 14.34`) under finite-lag projection truncation.

**Note.** Section 14.44 Granger Causality. Source passage: Ch_14/Ch_14.md, lines 2060-2060; manuscript p. 496.

**Note (references).** (1) Sims, C. A., Stock, J. H., and Watson, M. W. (1990), "Inference in Linear Time Series Models with Some Unit Roots", Econometrica 58(1), 113-144. · [DOI 10.2307/2938337](https://doi.org/10.2307/2938337) (2) Toda, Hiro Y. and Taku Yamamoto (1995): “Statistical inference in vector autoregressions with possibly integrated processes,” *Journal of Econometrics*, 66, 225-250. · [DOI 10.1016/0304-4076(94)01616-8](https://doi.org/10.1016/0304-4076%2894%2901616-8)
