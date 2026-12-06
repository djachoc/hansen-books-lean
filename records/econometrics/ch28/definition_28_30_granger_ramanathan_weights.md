[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.30 Granger-Ramanathan weights)

**Depends on:** Definition (28.7 hold-out evaluation criterion), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
Randomly split the sample into two parts: an estimation an an evaluation sample. Using the estimation sample, estimate the $M$ regression models, obtaining the coefficients $\widehat{\beta} _ {m}$. Using these coefficients and the evaluation sample construct the fitted values $\widetilde{Y} _ {m i}=X _ {m i}^{\prime} \widehat{\beta} _ {m}$ for the $M$ models. Then estimate the model weights by a least squares regression of $Y _ {i}$ on $\widetilde{Y} _ {m i}$ and no intercept using the evaluation sample. This regression is

$$
    Y _ {i}=\sum _ {m=1}^{M} \widehat{w} _ {m} \widetilde{Y} _ {m i}+\widehat{e} _ {i} .
$$

The least squares coefficients $\widehat{w} _ {m}$ are the **Granger-Ramanathan weights**.

Based on an informal argument Granger and Ramanathan (1984) recommended an unconstrained least squares regression to obtain the weights but this is not advised as this produces extremely erratic empirical weights, especially when $M$ is large. Instead, it is recommended to use constrained regression, imposing the constraints $\widehat{w} _ {m} \geq 0$ and $\sum _ {m=1}^{M} \widehat{w} _ {m}=1$. To impose the non-negativity constraints it is best to use quadratic programming.

**Note (addendum).** Mathematical completion: On an evaluation split of size $P = n - N$ with $P \times M$ out-of-sample prediction matrix $\widetilde{𝒀} _ {\mathrm{eval}} = [\widetilde{Y} _ {mi}]$, unconstrained OLS $\widehat{w} _ {\mathrm{OLS}} = (\widetilde{𝒀} _ {\mathrm{eval}}^{\prime}\widetilde{𝒀} _ {\mathrm{eval}})^{-1}\widetilde{𝒀} _ {\mathrm{eval}}^{\prime}𝒀 _ {\mathrm{eval}}$ requires $P \ge M$ and $\mathop{\mathrm{rank}}\nolimits(\widetilde{𝒀} _ {\mathrm{eval}}) = M$ (failing or exhibiting severe collinearity variance inflation when candidate models generate nearly identical forecasts $\widetilde{Y} _ {mi} \approx \widetilde{Y} _ {\ell i}$; note also that Granger and Ramanathan (1984) actually advocated adding an *unconstrained intercept* alongside unconstrained slopes to remove forecast bias). By contrast, simplex-constrained quadratic programming $\min _ {w \in 𝒮}\Vert 𝒀 _ {\mathrm{eval}} - \widetilde{𝒀} _ {\mathrm{eval}}w\Vert^{2}$ minimizes a continuous convex objective over compact $𝒮$, so a bounded solution $\widehat{w} \in 𝒮$ exists even when $M \gt P$ or $\widetilde{𝒀} _ {\mathrm{eval}}$ is rank-deficient.

**Note.** Defines hold-out forecast-combination Granger-Ramanathan weights by regressing evaluation-sample outcomes $Y _ i$ on out-of-sample fitted values $\widetilde{Y} _ {mi}$ without an intercept, recommending simplex constraints $\widehat{w}\in 𝒮$ via quadratic programming. Section 28.30 Granger-Ramanathan Averaging. Source passage: Ch_28/Ch_28.md, lines 1521-1529; manuscript p. 912.

**Note (references).** (1) Granger, Clive W. J. and Ramu Ramanathan (1984): “Improved methods of combining forecasts,” *Journal of Forecasting*, 3, 197-204. · [DOI 10.1002/for.3980030207](https://doi.org/10.1002/for.3980030207)
