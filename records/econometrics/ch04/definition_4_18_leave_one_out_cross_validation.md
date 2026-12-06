[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.18 leave-one-out cross validation)

**Depends on:** Definition (4.18 regression R-squared)

**Statement.**
While $\bar{R}^{2}$ is an improvement on $R^{2}$ a much better improvement is

$$
    \widetilde{R}^{2}=1-\frac{\sum _ {i=1}^{n} \tilde{e} _ {i}^{2}}{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}}=1-\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma} _ {Y}^{2}}
$$

where $\widetilde{e} _ {i}$ are the prediction errors (3.44) and $\widetilde{\sigma}^{2}$ is the MSPE from (3.46). As described in Section (4.12) $\widetilde{\sigma}^{2}$ is a good estimator of the out-of-sample mean-squared forecast error so $\widetilde{R}^{2}$ is a good estimator of the percentage of the forecast variance which is explained by the regression forecast. In this sense $\widetilde{R}^{2}$ is a good measure of fit.

In the statistical literature the MSPE $\widetilde{\sigma}^{2}$ is known as the **leave-one-out cross validation** criterion and is popular for model comparison and selection, especially in high-dimensional and nonparametric contexts. It is equivalent to use $\widetilde{R}^{2}$ or $\widetilde{\sigma}^{2}$ to compare and select models. Models with high $\widetilde{R}^{2}$ (or low $\widetilde{\sigma}^{2}$ ) are better models in terms of expected out of sample squared error. In contrast, $R^{2}$ cannot be used for model selection as it necessarily increases when regressors are added to a regression model. $\bar{R}^{2}$ is also an inappropriate choice for model selection (it tends to select models with too many parameters) though a justification of this assertion requires a study of the theory of model selection. Unfortunately, $\bar{R}^{2}$ is routinely used by some economists, possibly as a hold-over from previous generations.

**Referenced equations:**

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} . \qquad (3.46)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{\sigma}^{2}$ and $\widetilde{R}^{2}$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$, and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$. Note that $\widetilde{R}^{2} = 1 - \frac{\widetilde{\sigma}^{2}}{\widehat{\sigma} _ {Y}^{2}}$ benchmarks the LOO MSPE $\widetilde{\sigma}^{2}$ against the *in-sample* plug-in variance $\widehat{\sigma} _ {Y}^{2} = n^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$ rather than the constant-only model's own LOO MSPE $(\frac{n}{n-1})^{2}\widehat{\sigma} _ {Y}^{2}$ (for the constant-only model $X _ {i} \equiv 1$, $h _ {i i} = 1/n$ gives $\widetilde{e} _ {i} = \frac{n}{n-1}(Y _ {i} - \bar{Y})$ and $\widetilde{R} _ {\mathrm{const}}^{2} = 1 - (\frac{n}{n-1})^{2} \lt 0$). As a model-selection criterion, minimizing $\widetilde{\sigma}^{2}$ is asymptotically equivalent to Akaike's AIC under homoskedasticity (Stone (1977)), which is minimax rate-optimal for prediction risk but inconsistent for selecting a fixed-dimensional true parsimonious model (Shao (1993)).

**Note.** The reference to (4.12) in this passage names Section 4.12. Section 4.18 Measures of Fit. Source passage: Ch_04/Ch_04.md, lines 1235-1241, 1247-1247; manuscript p. 121.

**Note (references).** (1) Shao, Jun (1993): “Linear model selection by cross-validation,” *Journal of the American Statistical Association*, 88, 486-494. · [DOI 10.1080/01621459.1993.10476299](https://doi.org/10.1080/01621459.1993.10476299) (2) Stone, Mervyn (1977): “An asymptotic equivalence of choice of model by cross-validation and Akaike's criterion,” *Journal of the Royal Statistical Society Series B*, 39, 44-47. · [DOI 10.1111/j.2517-6161.1977.tb01603.x](https://doi.org/10.1111/j.2517-6161.1977.tb01603.x)
