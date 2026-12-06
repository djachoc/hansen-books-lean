[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.30 pairs cluster bootstrap)

**Depends on:** Definition (10.1 bootstrap), Definition (10.5 cluster-robust jackknife variance)

**Statement.**
Let $𝒀 _ {g}=\left(Y _ {1 g}, \ldots, Y _ {n _ {g} g}\right)^{\prime}$ and $𝑿 _ {g}=\left(X _ {1 g}, \ldots, X _ {n _ {g} g}\right)^{\prime}$ denote the $n _ {g} \times 1$ vector of dependent variables and $n _ {g} \times k$ matrix of regressors for the $g^{t h}$ cluster. A linear regression model using cluster notation is $𝒀 _ {g}= 𝑿 _ {g} \beta+𝒆 _ {g}$ where $𝒆 _ {g}=\left(e _ {1 g}, \ldots, e _ {n _ {g} g}\right)^{\prime}$ is an $n _ {g} \times 1$ error vector. The sample has $G$ cluster pairs $\left(𝒀 _ {g}, 𝑿 _ {g}\right)$.

The **pairs cluster bootstrap** samples $G$ cluster pairs $\left(𝒀 _ {g}, 𝑿 _ {g}\right)$ to create the bootstrap sample. Least squares is applied to the bootstrap sample to obtain the coefficient estimators. By repeating $B$ times bootstrap standard errors for coefficients estimates, or functions of the coefficient estimates, can be calculated. Percentile, BC percentile, and $\mathrm{BC} _ {a}$ confidence intervals can be calculated.

The $\mathrm{BC} _ {a}$ interval requires an estimator of the acceleration coefficient $a$ which is a scaled jackknife estimate of the third moment of the estimator. In the context of clustered observations the delete-cluster jackknife should be used for estimation of $a$.

Furthermore, on each bootstrap sample the cluster-robust standard errors can be calculated and used to compute bootstrap t-ratios, from which percentile-t confidence intervals can be calculated.

**Note (addendum).** Mathematical completion: Formally (Cameron, Gelbach, and Miller (2008)), conditional on the $G$ observed clusters $\lbrace(𝒀 _ g, 𝑿 _ g)\rbrace _ {g=1}^G$, the pairs cluster bootstrap draws $I _ 1^\ast, \dots, I _ G^\ast \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, G\rbrace)$ and stacks $(𝒀 _ {I _ g^\ast}, 𝑿 _ {I _ g^\ast})$ ($g = 1, \dots, G$); note that when cluster sizes $n _ g$ are heterogeneous, the total bootstrap observation count $N^\ast = \sum _ {g=1}^G n _ {I _ g^\ast}$ is **random** (with $𝔼^\ast[N^\ast] = n$), and when treatment is concentrated in few clusters (say $G _ 1$ treated clusters out of $G$), $𝑿^{\ast\prime}𝑿^\ast$ is singular with conditional probability at least $(1 - G _ 1/G)^G$ (e.g. $e^{-1} \approx 36.8{\char"25}$ if $G _ 1 = 1$, or $(1 - 2/G)^G \approx 13.5{\char"25}$ if $G _ 1 = 2$!). Moreover, if errors exhibit **two-way or multiway clustering** (e.g. state-by-year panels), one-way cluster resampling destroys cross-dimension correlation and is inconsistent; valid inference requires multiway bootstrap procedures (Cameron, Gelbach, and Miller (2011); Menzel (2021, Proposition 4.1 and Theorem 4.2)).

**Note.** Section 10.30 Bootstrap for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 1582-1588; manuscript p. 297.

**Note (references).** (1) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (2) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (3) Menzel, K. (2021). "Bootstrap with cluster-dependence in two or more dimensions." Econometrica, 89(5), 2143-2188. · [DOI 10.3982/ECTA15383](https://doi.org/10.3982/ECTA15383)
