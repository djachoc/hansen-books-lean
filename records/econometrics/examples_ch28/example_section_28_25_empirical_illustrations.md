[Econometrics: records](../README.md) / [`examples_ch28`](README.md)

### Example (Section 28.25 Empirical Illustrations)

**Depends on:** Example (Section 28.18 Empirical Illustration), Definition (28.23 restricted James-Stein shrinkage estimator)

**Statement.**
We illustrate James-Stein shrinkage with three empirical applications.

The first application is to the sample used in Section 28.18, the CPS dataset with the subsample of Asian women $(n=1149)$ focusing on the return to experience profile. We consider shrinkage of Model 9 ($6^{t h}$ order polynomial in experience) towards Model 3 ($2^{n d}$ order polynomial in experience). The difference in the number of estimated coefficients is 4 . We set $\widehat{𝑽}$ to equal the HC1 covariance matrix estimator. The empirically-determined shrinkage weight is 0.46, meaning that the Stein Rule estimator is approximately an equal weighted average of the estimates from the two models. The estimated experience profiles are displayed in Figure 28.4(a).

*[Figure 28.4: image not reproduced; see manuscript p. 902.]*
(a) Experience Profile
(b) Firm Effects

Figure 28.4: Shrinkage Illustrations

The two least squares estimates are visually distinct. The $6^{t h}$ order polynomial (Model 9) shows a steep return to experience for the first 10 years, then a wobbly experience profile up to 40 years, and declining above that. It also shows a dip around 25 years. The quadratic specification misses some of these features. The James-Stein estimator is essentially an average of the two profiles. It retains most features of the quartic specification, except that it smooths out the unappealing 25-year dip.

The second application is to the `Invest1993` data set used in Chapter 17. This is a panel data set of annual observations on investment decisions by corporations. We focus on the firm-specific effects. These are of interest when studying firm heterogeneity and are important for firm-specific forecasting. Accurate estimation of firm effects is challenging when the number of time series observations per firm is small.

To keep the analysis focused we restrict attention to firms which are traded on either the NYSE or AMEX and to the last ten years of the sample (1982-1991). Since the regressors are lagged this means that there are at most nine time-series observations per firm. The sample has a total of $N=786$ firms and $n=5692$ observations for estimation. Our baseline model is the two-way fixed effects linear regression as reported in the fourth column of Table 17.2. Our restricted model replaces the firm fixed effects with 19 industry-specific dummy variables. This is similar to the first column of Table 17.2 except that the
trading dummy is omitted and time dummies are added. The Stein Rule estimator thus shrinks the fixed effects model towards the industry effects model. The latter will do well if most of the fixed effects are explained by industry rather than firm-specific variation.

Due to the large number of estimated coefficients in the unrestricted model we use the homoskedastic weight matrix as a simplification. This allows the calculation of the shrinkage weight using the simple formula (28.28) for the statistic $J$. The heteroskedastic covariance matrix is not appropriate and the cluster-robust covariance matrix will not be reliable due to the sparse dummy specification.

The empirically-determined shrinkage weight is 0.35 which means that the Stein Rule estimator puts about 1/3 weight on the industry-effect specification and 2/3 weight on the firm-specific specification.

To report our results we focus on the distribution of the firm-specific effects. For the fixed effects model these are the estimated fixed effects. For the industry-effect model these are the estimated industry dummy coefficients (for each firm). For the Stein Rule estimates they are a weighted average of the two. We estimate ${ }^{6}$ the densities of the estimated firm-specific effects from the fixed-effects and Stein Rule estimators, and plot them in Figure 28.4(b).

You can see that the fixed-effects estimate of the firm-specific density is more dispersed while the Stein estimator is sharper and more peaked indicating that the fixed effects estimator attributes more variation in firm-specific factors than the Stein estimator. The Stein estimator pulls the fixed effects towards their common mean, adjusting for the randomness due to their estimation. Our expectation is that the Stein estimates, if used for an application such as firm-specific forecasting, will be more accurate because they will have reduced variance relative to the fixed effects estimates.

The third application uses the CPS dataset with the subsample of Black men $(n=2413)$ focusing on the return to education across U.S. regions (Northeast, Midwest, South, West). Suppose you are asked to flexibly estimate the return to education for Black men allowing for the return to education to vary across the regions. Given the model selection information from Section 28.18 a natural baseline is model 6 augmented to allow for greater variation across regions. A flexible specification interacts the six education dummy variables with the four regional dummies (omitting the intercept), which adds 18 coefficients and allows the return to education to vary without restriction in each region.

The least squares estimate of the return to education by region is displayed in Figure 28.5(a). For simplicity we combine the omitted education group (less than 12 years education) as "11 years". The estimates appear noisy due to the small samples. One feature which we can see is that the four lines track one another for years of education between 12 and 18. That is, they are roughly linear in years of education with the same slope but different intercepts.

To improve the precision of the estimates we shrink the four profiles towards Model 6. This means that we are shrinking the profiles not towards each other but towards the model with the same effect of education but regional-specific intercepts. Again we use the HC1 covariance matrix estimate. The number of restrictions is 18. The empirically-determined shrinkage weight is 0.49 which means that the Stein Rule estimator puts equal weight on the two models.

The Stein Rule estimates are displayed in Figure 28.5(b). The estimates are less noisy than panel (a) and it is easier to see the patterns. The four lines track each other and are approximately linear over 12-18. For 20 years of education the four lines disperse which seems likely due to small samples. In panel (b) it is easier to see the patterns across regions. It appears that the northeast region has the highest wages (conditional on education) while the west region has the lowest wages. This ranking is constant for nearly all levels of education.

While the Stein Rule estimates shrink the nonparametric estimates towards the common-educationfactor specification it does not impose the latter specification. The Stein Rule estimator has the ability to put near zero weight on the common-factor model. The fact that the estimates put 1/2 weight on both models is the choice selected by the Stein Rule and is data-driven.

*[Figure 28.5: image not reproduced; see manuscript p. 904.]*
(a) Least Squares Estimates
(b) Stein Rule Estimates

Figure 28.5: Stein Rule Estimation of Education Profiles Across Regions

The message from these three applications is that the James-Stein shrinkage approach can be constructively used to reduce estimation variance in economic applications. These applications illustrate common forms of potential applications: Shrinkage of a flexible specification towards a simpler specification; Shrinkage of heterogeneous estimates towards homogeneous estimates; Shrinkage of fixed effects towards group dummy estimates. These three applications also employed moderately large sample sizes ( $n=1149,2413$, and 5692) yet found shrinkage weights near 50\%. This shows that the benefits of Stein shrinkage are not confined to "small" samples but rather can be constructive used in moderately large samples with complicated structures.

**Referenced equations:**

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{q-2}{J}\right) _ {1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) \qquad (28.27)
$$

$$
    J=\frac{n\left(\widehat{\sigma} _ {R}^{2}-\widehat{\sigma}^{2}\right)}{s^{2}} \qquad (28.28)
$$

**Note (addendum).** Mathematical completion: Checking the shrinkage dimensions and test statistics across the three applications: (1) In the Asian women wage profile ($n = 1149$), shrinking 6th-order Model 9 toward quadratic Model 3 imposes $q = 4 \gt 2$ exclusion restrictions (`exp^3`–`exp^6`, noting that the commentary's "quartic specification" is a slip for the 6th-order/sextic Model 9), so $(q - 2)/J = 2/J = 0.46$ corresponds to HC1 Wald statistic $J \approx 4.35$. Note that under HC1 covariance $\widehat{𝑽}$, uniform asymptotic risk dominance for evaluating a multi-point profile or vector functional with weight matrix $𝑾$ requires Hansen (2016, Theorem 1)'s trace ratio condition $\mathop{\mathrm{tr}}\nolimits(𝑽^{\ast}𝑾) \gt 2\lambda _ {\max}(𝑽^{\ast}𝑾)$ (which cannot hold for a rank-one scalar focus $\mathop{\mathrm{rank}}\nolimits(𝑾) = 1$, where $\mathop{\mathrm{tr}}\nolimits = \lambda _ {\max}$). (2) In the `Invest1993` panel ($N = 786$ firms, $n = 5692$, $T \le 9$), assuming the ${19}$ industry dummies partition the ${786}$ firms without empty industries, replacing ${786}$ firm fixed effects by ${19}$ industry dummies imposes $q = 786 - 19 = 767 \gg 2$ restrictions with $(q - 2)/J = 765/J = 0.35 \implies J \approx 2185.7$; because $T \le 9$ is small and regressors are lagged, individual firm fixed-effect estimates carry $O(T^{-1})$ incidental-parameter variance (Neyman and Scott (1948)) and Nickell dynamic bias, so (28.28) operates here as an empirical-Bayes James–Stein variance reducer across the $N = 786$ firm effects (Efron and Morris (1973)). (3) In the Black men regional return-to-education profile ($n = 2413$), interacting ${6}$ education dummies with ${4}$ regions adds $(4 - 1) \times 6 = 18$ interaction coefficients ($q = 18 \gt 2$), and $(q - 2)/J = 16/J = 0.49$ corresponds to $J \approx 32.65$.

**Note.** Presents three empirical applications of restricted Stein-Rule shrinkage: (1) CPS Asian women experience profile ($n=1149$, shrinking 6th-order Model 9 towards quadratic Model 3, weight 0.46, Figure 28.4(a)); (2) corporate investment panel `Invest1993` ($N=786$, $n=5692$, shrinking firm fixed effects towards 19 industry dummies via (28.28), weight 0.35, Figure 28.4(b), with common-bandwidth kernel density plots per Footnote 6); and (3) CPS Black men regional education profiles ($n=2413$, shrinking 18 region-by-education interactions towards common education slopes, weight 0.49, Figure 28.5). Section 28.25 Empirical Illustrations. Source passage: Ch_28/Ch_28.md, lines 1183-1224; manuscript p. 901-904.

**Note (references).** (1) Efron, Bradley and Carl Morris (1973): “Stein's estimation rule and its competitors: An empirical Bayes approach,” *Journal of the American Statistical Association*, 68, 117-130. · [DOI 10.1080/01621459.1973.10481350](https://doi.org/10.1080/01621459.1973.10481350) (2) Hansen, Bruce E. (2016): “Efficient shrinkage in parametric models,” *Journal of Econometrics*, 190, 115-132. · [DOI 10.1016/j.jeconom.2015.09.003](https://doi.org/10.1016/j.jeconom.2015.09.003) (3) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)
