<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch28.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 5 entries (5 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (28.2 stylized exclusion-restriction selection)

**Depends on:** Definition (28.2 weighted mean-squared error), Result (28.2 WMSE under exclusion restriction)

**Statement.**
(See Exercise 28.1) The WMSE of $\widehat{\theta}$ is smaller if $K\lt\lambda$ and the WMSE of $\widetilde{\theta}$ is smaller if $K\gt\lambda$. One insight from this simple analysis is that we should prefer smaller (simpler) models when potentially omitted variables have small coefficients relative to estimation variance, and should prefer larger (more complicated) models when these variables have large coefficients relative to estimation variance. Another insight is that this choice is infeasible because $\lambda$ is unknown.

The comparison between (28.1) and (28.2) is a basic bias-variance trade-off. The estimator $\widehat{\theta}$ is unbiased but has a variance contribution of $K$. The estimator $\widetilde{\theta}$ has zero variance but has a squared bias contribution $\lambda$. The WMSE combines these two components.

Selection based on WMSE suggests that we should ideally select the estimator $\widehat{\theta}$ if $K\lt\lambda$ and select $\tilde{\theta}$ if $K\gt\lambda$. A feasible implementation replaces $\lambda$ with an estimator. A plug-in estimator is $\widehat{\lambda}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}=W$, the Wald statistic for the test of $\theta=0$. However, the estimator $\widehat{\lambda}$ has expectation

$$
    𝔼[\widehat{\lambda}]=𝔼\left[\widehat{\theta}^{\prime} 𝑽^{-1 \prime} \widehat{\theta}\right]=\theta^{\prime} 𝑽^{-1 \prime} \theta+𝔼\left[(\widehat{\theta}-\theta)^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right]=\lambda+K
$$

so is biased. An unbiased estimator is $\widetilde{\lambda}=\widehat{\lambda}-K$. Notice that $\widetilde{\lambda}\gt K$ is the same as $W\gt2 K$. This leads to the model-selection rule: Use $\widehat{\theta}$ if $W\gt2 K$ and use $\widetilde{\theta}$ otherwise.

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widehat{\theta}]=K  \qquad (28.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and symmetric $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \gt 0$ (so $𝑽^{-1\prime} = 𝑽^{-1}$ in the displayed expectation), decomposing $\widehat{\theta} = \theta + (\widehat{\theta} - \theta)$ gives $𝔼[\widehat{\lambda}] = 𝔼[\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}] = \theta^{\prime}𝑽^{-1}\theta + 2\theta^{\prime}𝑽^{-1}𝔼[\widehat{\theta} - \theta] + 𝔼[(\widehat{\theta} - \theta)^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)] = \lambda + 0 + \mathop{\mathrm{tr}}\nolimits(𝑽𝑽^{-1}) = \lambda + K$ without any normality assumption, whence $𝔼[\widetilde{\lambda}] = 𝔼[W - K] = \lambda$. Note, however, that plugging $\widetilde{\lambda}$ into the oracle rule $\lambda \gt K$ produces the discontinuous pre-test estimator $\widehat{\theta} _ {\mathrm{pms}} = \widehat{\theta}\mathbb{1}\lbrace W \gt 2K\rbrace$ (`Definition (28.16 post-model-selection estimator)` with AIC threshold $c = 2K$), whose actual WMSE does not equal $\min(K, \lambda)$ and exceeds $K$ for intermediate values of $\lambda$ (`Theorem 28.10`).

**Note.** Illustrates the bias-variance trade-off between $\widehat{\theta}$ and $\widetilde{\theta}=0$, shows $𝔼[\widehat{\lambda}]=\lambda+K$ for the Wald statistic $\widehat{\lambda}=W$, and motivates the feasible selection rule $W\gt2K$ via the unbiased estimator $\widetilde{\lambda}=\widehat{\lambda}-K$. Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 47-57; manuscript p. 871.

---

### Example (28.17 post-model-selection confidence interval coverage)

**Depends on:** Definition (28.16 post-model-selection estimator)

**Statement.**
We illustrate the issue numerically. Suppose that $\left(X _ {1}, X _ {2}\right)$ are jointly normal with unit variances and correlation $\rho, e$ is independent and standard normal, and $n=30$. We estimate the long regression of $Y$ on ( $X _ {1}, X _ {2}$ ) and the short regression of $Y$ on $X _ {1}$ alone. We construct the t-statistic ${ }^{3}$ for $\beta _ {2}=0$ in the long regression and select the long regression if the t-statistic is significant at the 5\% level and select the short regression if the t-statistic is not significant. We construct the standard 95\% confidence interval ${ }^{4}$ for $\beta _ {1}$ in the selected regression. These confidence intervals will have exact 95\% coverage when there is no selection and the estimated model is correct, so deviations from 95\% are due to model selection and misspecification. We calculate the actual coverage probability by simulation using one million replications, varying ${ }^{5} \beta _ {2}$ and $\rho$.

*[Figure 28.2: image not reproduced; see manuscript p. 893.]*
Figure 28.2: Coverage Probability of Post-Model Selection

We display in Figure 28.2 the coverage probabilities as a function of $\beta _ {2}$ for several values of $\rho$. If the regressors are uncorrelated $(\rho=0)$ then the actual coverage probability equals the nominal level of 0.95. This is because the t-statistic for $\beta _ {2}$ is independent of those for $\beta _ {1}$ in this normal regression model and the coefficients on $X _ {1}$ in the short and long regression are identical.

This invariance breaks down for ${\rho \neq 0}$. As $\rho$ increases the coverage probability of the confidence intervals fall below the nominal level. The distortion is strongly affected by the value of $\beta _ {2}$. For $\beta _ {2}=0$ the distortion is mild. The reason is that when $\beta _ {2}=0$ the selection t-statistic selects the short regression with high probability (95\%) which leads to approximately valid inference. Also, as $\beta _ {2} \rightarrow \infty$ the coverage probability converges to the nominal level. The reason is that for large $\beta _ {2}$ the selection t-statistic selects the long regression with high probability, again leading to approximately valid inference. The distortion is large, however, for intermediate values of $\beta _ {2}$. For $\rho=0.5$ the coverage probability falls to 88\%, and for $\rho=0.8$ the probability is low as 62\%. The reason is that for intermediate values of $\beta _ {2}$ the selection t-statistic selects both models with meaningful probability, and this selection decision is correlated with the t-statistics for $\beta _ {1}$. The degree of under-coverage is enormous and greatly troubling.

The message from this display is that inference after model selection is problematic. Conventional inference procedures do not have conventional distributions and the distortions are potentially unbounded.

**Note (addendum).** Mathematical completion (finite-sample $\rho = 0$ nuance and Leeb and Pötscher (2005, 2006) local-asymptotic mixture law): (1) *Finite-sample* $\rho = 0$ *qualification*: For $n = 30$ i.i.d. draws of jointly normal $(X _ {1i}, X _ {2i}) \sim \mathrm{N}(0, 𝑰 _ {2})$ with population $\rho = 0$, the *sample* inner product $𝑿 _ {1}^{\prime}𝑿 _ {2}$ is non-zero with probability ${1}$, so $\widetilde{\beta} _ {1} = \widehat{\beta} _ {1} + (𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}𝑿 _ {2}\widehat{\beta} _ {2} \ne \widehat{\beta} _ {1}$ a.s. (giving $\approx 94.3{\char"25}$ coverage at $\beta _ {2} = 0.4$ if $\sigma^{2} = 1$ is plugged into the short SE); exact finite-sample equality $\widetilde{\beta} _ {1} = \widehat{\beta} _ {1}$ and exact independence of the $t$-ratios hold conditional on $𝑿$ iff $𝑿 _ {1}^{\prime}𝑿 _ {2} = 0$, and hold *asymptotically* under $\rho = 0$ since $\widehat{\rho} _ {n} \xrightarrow{p} 0$. (2) *Exact Pitman local-asymptotic bimodal law and undercoverage* (Leeb and Pötscher (2005, Section 2.2); Leeb and Pötscher (2006, Theorem 2.1)): Under $Y _ {i} = X _ {1i}\beta _ {1} + X _ {2i}\beta _ {2n} + e _ {i}$ with local parameter $\beta _ {2n} = n^{-1/2}\delta$ ($\delta \in ℝ$), unit-variance regressors with correlation $\rho \in (-1, 1)$, and $\sigma^{2} = 1$, partitioned OLS yields

$$
    \sqrt{n}\binom{\widehat{\beta} _ {1} - \beta _ {1}}{\widehat{\beta} _ {2} - \beta _ {2n}} \xrightarrow{d} \binom{Z _ {1}}{Z _ {2}} \sim \mathrm{N}\negthinspace\left(0, \frac{1}{1 - \rho^{2}}\begin{pmatrix}1 & -\rho \cr -\rho & 1\end{pmatrix}\right)
$$

and $\sqrt{n}(\widetilde{\beta} _ {1} - \beta _ {1}) \xrightarrow{d} Z _ {1} + \rho(Z _ {2} + \delta)$. Setting $U _ {1} := Z _ {1} + \rho Z _ {2} \sim \mathrm{N}(0, 1)$ and the selection $t$-statistic limit $\tau _ {2} := \sqrt{1 - \rho^{2}}(Z _ {2} + \delta) \sim \mathrm{N}(h, 1)$ ($h := \delta\sqrt{1 - \rho^{2}}$), $\mathop{\mathrm{cov}}\nolimits(U _ {1}, Z _ {2}) = 0$ implies $U _ {1} \perp \tau _ {2}$ and $Z _ {1} = U _ {1} - \frac{\rho}{\sqrt{1 - \rho^{2}}}(\tau _ {2} - h)$. Hence $\sqrt{n}(\widehat{\beta} _ {1,\mathrm{pms}} - \beta _ {1}) \xrightarrow{d} (U _ {1} + \frac{\rho h}{\sqrt{1 - \rho^{2}}})\mathbb{1}\lbrace\vert\tau _ {2}\vert \le z _ {\alpha/2}\rbrace + (U _ {1} - \frac{\rho(\tau _ {2} - h)}{\sqrt{1 - \rho^{2}}})\mathbb{1}\lbrace\vert\tau _ {2}\vert \gt z _ {\alpha/2}\rbrace$ (a skewed bimodal non-Gaussian mixture for ${\rho \ne 0}$), and the naive post-selection $t$-statistic converges in distribution to $T _ {\infty}(h, \rho) = (U _ {1} + \frac{\rho h}{\sqrt{1 - \rho^{2}}})\mathbb{1}\lbrace\vert\tau _ {2}\vert \le z _ {\alpha/2}\rbrace + (\sqrt{1 - \rho^{2}}U _ {1} - \rho(\tau _ {2} - h))\mathbb{1}\lbrace\vert\tau _ {2}\vert \gt z _ {\alpha/2}\rbrace$. By $U _ {1} \perp \tau _ {2}$, asymptotic coverage equals $[\Phi(z _ {\alpha/2} - \frac{\rho h}{\sqrt{1 - \rho^{2}}}) - \Phi(-z _ {\alpha/2} - \frac{\rho h}{\sqrt{1 - \rho^{2}}})][\Phi(z _ {\alpha/2} - h) - \Phi(-z _ {\alpha/2} - h)]$ ${} + \int _ {\vert t\vert \gt z _ {\alpha/2}}[\Phi(\frac{z _ {\alpha/2} + \rho(t - h)}{\sqrt{1 - \rho^{2}}}) - \Phi(\frac{-z _ {\alpha/2} + \rho(t - h)}{\sqrt{1 - \rho^{2}}})]\phi(t - h)\thinspace dt$, whose infimum over $h \in ℝ$ at $z _ {0.025} = 1.96$ is $87.2{\char"25}$ for $\rho = 0.5$ and $59.4{\char"25}$ for $\rho = 0.8$ (approaching ${0}$ as ${\vert\rho\vert \uparrow 1}$, and dropping to ${0}$ for any fixed ${\rho \ne 0}$ if $z _ {\alpha/2}$ is replaced by BIC's threshold $\sqrt{\log n} \to \infty$ at $h _ {n} = \frac{1}{2}\sqrt{\log n}$).

**Note.** Monte Carlo simulation ($n=30$, $10^6$ replications) of nominal 95% confidence interval coverage for $\beta _ 1$ after pre-testing $\beta _ 2=0$ at the 5% level across correlation $\rho$ and $\beta _ 2$. Footnotes 3-5 note that homoskedastic variance formulas with known error variance are used and that coverage is invariant to $\beta _ 1$. Section 28.17 Inference After Model Selection. Source passage: Ch_28/Ch_28.md, lines 910-919; manuscript p. 893-894.

**Note (references).** (1) Leeb, Hannes and Benedikt M. Pötscher (2005): “Model selection and inference: Facts and fiction,” *Econometric Theory*, 21, 21-59. · [DOI 10.1017/s0266466605050036](https://doi.org/10.1017/s0266466605050036) (2) Leeb, Hannes and Benedikt M. Pötscher (2006): “Can one estimate the conditional distribution of post-model-selection estimators?” *The Annals of Statistics*, 34, 2554-2591. · [DOI 10.1214/009053606000000821](https://doi.org/10.1214/009053606000000821)

---

### Example (Section 28.18 Empirical Illustration)

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Definition (28.8 leave-one-out cross-validation criterion), Definition (28.14 Focused Information Criterion)

**Statement.**
We illustrate the model selection methods with an application. Take the CPS dataset and the subsample of Asian women which has $n=1149$ observations. Consider a log wage regression with primary interest on the return to experience measured as the percentage difference between expected wages between 0 and 30 years of experience. We consider and compare nine least squares regressions. All include an indicator for *married* and three indicators for the *region*. The estimated models range in complexity concerning the impact of education and experience.

Table 28.1: Estimates of Return to Experience among Asian Women
| &nbsp; | Model 1 | Model 2 | Model 3 | Model 4 | Model 5 | Model 6 | Model 7 | Model 8 | Model 9 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Return | 13\% | 22\% | 20\% | 29\% | 40\% | 37\% | 33\% | 47\% | 45\% |
| s.e. | 7 | 8 | 7 | 11 | 11 | 11 | 17 | 18 | 17 |
| BIC | 956 | **907** | 924 | 964 | 913 | 931 | 977 | 925 | 943 |
| AIC | 915 | 861 | 858 | 914 | 858 | **855** | 916 | 860 | 857 |
| CV | 405 | 387 | 386 | 405 | 385 | **385** | 406 | 387 | 386 |
| FIC | 86 | 48 | 53 | 58 | **32** | 34 | 86 | 71 | 68 |
| Education | College | Spline | Dummy | College | Spline | Dummy | College | Spline | Dummy |
| Experience | 2 | 2 | 2 | 4 | 4 | 4 | 6 | 6 | 6 |


Terms for experience:

- Models 1-3 include include experience and its square.
- Models 4-6 include powers of experience up to power 4.
- Models 7-9 include powers of experience up to power 6.

Terms for education:

- Models 1, 4, and 7 include a single dummy variable *college* indicating that years of education is 16 or higher.
- Models 2, 5, and 8 include a linear spline in education with a single knot at education=9.
- Models 3, 6, and 9 include six dummy variables, for education equalling 12, 13, 14, 16, 18, and 20.

Table 28.1 reports key estimates from the nine models. Reported are the estimate of the return to experience as a percentage wage difference, its standard error (HC1), the BIC, AIC, CV, and $\mathrm{FIC}^{\ast}$, the latter treating the return to experience as the focus. What we can see is that the estimates vary meaningfully, ranging from 13\% to 47\%. Some of the estimates also have moderately large standard errors. (In most models the return to experience is "statistically significant", but by large standard errors we mean that it is difficult to pin down the precise value of the return to experience.) We can also see that the most important factors impacting the magnitude of the point estimate is going beyond the quadratic specification for experience, and going beyond the simplest specification for education. Another item to notice is that the standard errors are most affected by the number of experience terms.

The BIC picks a parsimonious model with the linear spline in education and a quadratic in experience. The AIC and CV select a less parsimonious model with the full dummy specification for education and a $4^{t h}$ order polynomial in experience. The FIC selects an intermediate model, with a linear spline in education and a $4^{t h}$ order polynomial in experience.

When selecting a model using information criteria it is useful to examine several criteria. In applications, decisions should be made by a combination of judgment as well as the formal criteria. In this case the cross-validation criterion selects model 6 which has the estimate 37\%, but near-similar values of the CV criterion are obtained by models 3 and 9 which have the estimates 20\% and 45\%. The FIC, which focuses on this specific coefficient, selects model 5 which has the point estimate 40\% which is similar to the CV-selected model. Overall based on this evidence the CV-selected model and its point estimate of 37\% seems an appropriate choice. However, the uncertainty reflected by the flatness of the CV criterion suggests that uncertainty remains in the choice of specification.

**Referenced equations:**

$$
    \mathrm{BIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+K \log (n) . \qquad (28.3)
$$

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

$$
    \begin{aligned}
    \mathrm{FIC}^{\ast} & =n(\widetilde{\mu}-\widehat{\mu})^{2}+2 n \widehat{𝑽} _ {\widetilde{\mu}}  \qquad (28.19)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Counting the intercept, `married` (${1}$), `region` (${3}$), education (`College` $= 1$, `Spline` $= 2$, `Dummy` $= 6$), experience (${2}, 4, 6$), and $\sigma^{2}$ ($+1$), the parameter counts across Models ${1}\text{–}{9}$ are $K _ {m} = (8, 9, 13, 10, 11, 15, 12, 13, 17)$, matching $\mathrm{BIC} _ {m} - \mathrm{AIC} _ {m} = K _ {m}(\log(1149) - 2) \approx 5.0466\thinspace K _ {m}$ in Table 28.1 up to integer rounding. Note a structural subtlety in the `FIC` row: `Definition (28.14 Focused Information Criterion)` requires an encompassing full model that nests *all* candidate submodels, whereas Model 9 (`Dummy` education at ${\lbrace12, 13, 14, 16, 18, 20\rbrace}$) does not nest Models 2, 5, and 8 (`Spline` education with linear slope below and above ${9}$) when education varies below ${12}$, so rigorous FIC comparison embeds all nine specifications inside the union model combining the lower-education spline with upper education dummies and 6th-order experience (additionally, reporting HC1 standard errors in (28.20) departs from the information-equality Hausman assumption $\mathop{\mathrm{var}}\nolimits[\widehat{\mu} - \widetilde{\mu}] = \mathop{\mathrm{var}}\nolimits[\widehat{\mu}] - \mathop{\mathrm{var}}\nolimits[\widetilde{\mu}]$ of `Result (28.14 heuristic asymptotic motivation of FIC)` unless the heteroskedasticity-robust sandwich FIC of Claeskens and Hjort (2008, Chapter 6) is used).

**Note.** Compares nine log-wage specifications on the CPS subsample of Asian women ($n=1149$) using BIC, AIC, CV, and $\mathrm{FIC}^\ast$ with the 30-year return to experience as the focus parameter (Table 28.1). Section 28.18 Empirical Illustration. Source passage: Ch_28/Ch_28.md, lines 923-954; manuscript p. 894-895.

**Note (references).** (1) Claeskens, Gerda and Nils Lid Hjort (2008): *Model Selection and Model Averaging*, Cambridge University Press. · [DOI 10.1017/CBO9780511790485](https://doi.org/10.1017/CBO9780511790485)

---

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

---

### Example (Section 28.31 Empirical Illustration)

**Depends on:** Example (Section 28.18 Empirical Illustration), Definition (28.27 BIC weights and Smoothed BIC estimator), Definition (28.27 AIC weights and Smoothed AIC estimator), Definition (28.28 Mallows model averaging estimator), Definition (28.29 Jackknife Model Averaging estimator)

**Statement.**
We illustrate the model averaging methods with the empirical application from Section 28.18, which reported wage regression estimates for the CPS sub-sample of Asian women focusing on the return to experience between 0 and 30 years.

Table 28.2 reports the model averaging weights obtained using the methods of SBIC, SAIC, Mallows model averaging (MMA), and jackknife model averaging (JMA). Also reported in the final column is the weighted average estimate of the return to experience as a percentage.

The results show that the methods put weight on somewhat different models. The SBIC puts nearly all weight on model 2. The SAIC puts nearly 1/2 of the weight on model 6 with most of the remainder
split between models 5 and 9. MMA puts nearly 1/2 of the weight on model 9, 30\% on 5, and 9\% on model 1. JMA is similar to MMA but more emphasis on parsimony, with 1/2 of the weight on model 5, 17\% on model 9, 17\% on model 1, and 8\% on model 3. One of the interesting things about the MMA/JMA methods is that they can split weight between quite different models, e.g. models 1 and 9.

The averaging estimators from the non-BIC methods are similar to one another but SBIC produces a much smaller estimate than the other methods.

Table 28.2: Model Averaging Weights and Estimates of Return to Experience among Asian Women
| &nbsp; | Model 1 | Model 2 | Model 3 | Model 4 | Model 5 | Model 6 | Model 7 | Model 8 | Model 9 | Return |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| SBIC | .02 | .96 | .00 | .00 | .04 | .00 | .00 | .00 | .00 | 22\% |
| SAIC | .00 | .02 | .10 | .00 | .15 | .44 | .00 | .06 | .22 | 38\% |
| MMA | .09 | .02 | .02 | .00 | .30 | .00 | .00 | .00 | .57 | 39\% |
| JMA | .17 | .00 | .08 | .00 | .57 | .01 | .00 | .00 | .17 | 34\% |

**Referenced equations:**

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

$$
    \widehat{w} _ {\mathrm{mma}}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} C(w) . \qquad (28.30)
$$

$$
    \widehat{w} _ {\text {jma }}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(w) . \qquad (28.31)
$$

**Note (addendum).** Mathematical completion: Checking the numerical entries of Table 28.2 against Table 28.1: (1) In the `SBIC` row, the printed weights sum to $.02 + .96 + .04 = 1.02$ rather than ${1.00}$, and Model 1's printed ${.02}$ is a typographical slip relative to Table 28.1's $\mathrm{BIC} _ {1} = 956$ versus $\mathrm{BIC} _ {2} = 907$ ($\Delta\mathrm{BIC} _ {1} = 49 \implies w _ {1} \le e^{-24.5} \approx 2.3 \times 10^{-11} \approx .00$, whereas $\Delta\mathrm{BIC} _ {5} = 913 - 907 = 6$ gives $e^{-3}/(1 + e^{-3}) \approx 0.047 \approx .04$ and $w _ {2} \approx 0.953 \approx .96$; `SAIC` weights sum to ${0.99}$ from two-decimal rounding). (2) Applying (28.29) to the nine return estimates $(13, 22, 20, 29, 40, 37, 33, 47, 45){\char"25}$ reproduces the final `Return` column ($\approx 22{\char"25}, 38{\char"25}, 39{\char"25}, 34{\char"25}$), and illustrates theoretically why `JMA` shifts substantial weight away from the 17-parameter 6th-order polynomial Model 9 (${.17}$ vs `MMA`'s ${.57}$) toward quartic Model 5 (${.57}$): high-degree experience powers generate high-leverage tail observations $h _ {9,i i}$ where heteroskedastic log-wage errors are penalized by $(1 - h _ {9,ii})^{-2}\widehat{e} _ {9,i}^{2}$ in `JMA` rather than homoskedastic $2\widetilde{\sigma}^{2}K _ {9}$ in `MMA`.

**Note.** Applies SBIC, SAIC, MMA, and JMA across the nine CPS Asian women log-wage models from Section 28.18 and compares model weights and 30-year return-to-experience estimates (Table 28.2). Section 28.31 Empirical Illustration. Source passage: Ch_28/Ch_28.md, lines 1535-1550; manuscript p. 913.
