[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (Section 12.40 Acemoglu Johnson and Robinson 2001)

**Depends on:** Definition 12.1, Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.12 two-stage least squares estimator), Theorem 12.14, Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Statement.**
One particularly well-cited instrumental variable regression is in Acemoglu, Johnson, and Robinson (2001) with additional details published in (2012). They are interested in the effect of political institutions on economic performance. The theory is that good institutions (rule-of-law, property rights) should result in a country having higher long-term economic output than if the same country had poor institutions. To investigate this question they focus on a sample of 64 former European colonies. Their data is in the file `AJR2001` on the textbook website.

The authors' premise is that modern political institutions have been influenced by colonization. In particular they argue that colonizing countries tended to set up colonies as either an "extractive state" or as a "migrant colony". An extractive state was used by the colonizer to extract resources for the colonizing country but was not largely settled by the European colonists. In this case the colonists had no incentive to set up good political institutions. In contrast, if a colony was set up as a "migrant colony" then large numbers of European settlers migrated to the colony to live. These settlers desired institutions similar to those in their home country and hence had an incentive to set up good political institutions. The nature of institutions is quite persistent over time so these $19^{t h}$-century foundations affect the nature of modern institutions. The authors conclude that the $19^{t h}$-century nature of the colony is predictive of the nature of modern institutions and hence modern economic growth.

To start the investigation they report an OLS regression of log GDP per capita in 1995 on a measure of political institutions they call *risk* which is a measure of legal protection against expropriation. This variable ranges from 0 to 10, with 0 the lowest protection against appropriation and 10 the highest. For each country the authors take the average value of the index over 1985 to 1995 (the mean is 6.5 with a standard deviation of 1.5). Their reported OLS estimates (intercept omitted) are

$$
    \widehat{\log (\mathit{GDP\nobreakspace per\nobreakspace Capita})}=\underset{(0.06)}{0.52} \nobreakspace\mathit{risk} . \qquad (12.86)
$$

These estimates imply a 52\% difference in GDP between countries with a 1-unit difference in *risk*.

The authors argue that the *risk* is endogenous since economic output influences political institutions and because the variable *risk* is undoubtedly measured with error. These issues induce least-square bias in different directions and thus the overall bias effect is unclear.

To correct for endogeneity bias the authors argue the need for an instrumental variable which does not directly affect economic performance yet is associated with political institutions. Their innovative suggestion was to use the mortality rate which faced potential European settlers in the $19^{t h}$ century. Colonies with high expected mortality were less attractive to European settlers resulting in lower levels of European migrants. As a consequence the authors expect such colonies to be more likely structured as an extractive state rather than a migrant colony. To measure the expected mortality rate the authors use estimates provided by historical research of the annualized deaths per 1000 soldiers, labeled *mortality*. (They used military mortality rates as the military maintained high-quality records.) The first-stage regression is

$$
    \mathit{risk}=\underset{(0.13)}{-0.61} \nobreakspace\log (\mathit{mortality})+\widehat{u} . \qquad (12.87)
$$

These estimates confirm that $19^{t h}$-century high mortality rates are associated with lower quality modern institutions. Using log(*mortality*) as an instrument for *risk*, they estimate the structural equation using 2SLS and report

$$
    \widehat{\log (\mathit{GDP\nobreakspace per\nobreakspace Capita})}=\underset{(0.16)}{0.94} \nobreakspace\mathit{risk} . \qquad (12.88)
$$

This estimate is much higher than the OLS estimate from (12.86). The estimate is consistent with a near doubling of GDP due to a 1-unit difference in the risk index.

These are simple regressions involving just one right-hand-side variable. The authors considered a range of other models. Included in these results are a reversal of a traditional finding. In a conventional least squares regression two relevant variables for output are *latitude* (distance from the equator) and *africa* (a dummy variable for countries from Africa) both of which are difficult to interpret causally. But in the proposed instrumental variables regression the variables *latitude* and *africa* have much smaller - and statistically insignificant - coefficients.

To assess the specification we can use the Stock-Yogo and endogeneity tests. The Stock-Yogo test is from the reduced form (12.87). The instrument has a t-ratio of 4.8 (or $F=23$ ) which exceeds the Stock-Yogo critical value and hence can be treated as strong. For an endogeneity test we take the least squares residual $\widehat{u}$ from this equation and include it in the structural equation and estimate by least squares. We find a coefficient on $\widehat{u}$ of $-0.57$ with a t-ratio of 4.7 which is highly significant. We conclude that the least squares and 2SLS estimates are statistically different and reject the hypothesis that the variable *risk* is exogenous for the GDP structural equation.

In Exercise 12.22 you will replicate and extend these results using the authors' data.

This paper is a creative and careful use of instrumental variables. The creativity stems from the historical analysis which lead to the focus on mortality as a potential predictor of migration choices. The care comes in the implementation as the authors needed to gather country-level data on political institutions and mortality from distinct sources. Putting these pieces together is the art of the project.

**Note (addendum).** Mathematical completion: Cross-checking (12.86)–(12.88) on the $n = 64$ colony sample (`Section 12.42` includes intercepts in all regressions, omitted from the printed displays, and uses homoskedastic standard errors): (1) The reduced-form OLS slope of $\log(\mathit{GDP})$ on $\log(\mathit{mortality})$ is $\widehat{\lambda} _ {2} \approx -0.573$, so by `Definition (12.9 instrumental variables and indirect least squares estimators)` the ILS/IV ratio is $\widehat{\beta} _ {\mathrm{iv}} = \widehat{\lambda} _ {2}/\widehat{\Gamma} _ {22} \approx (-0.573)/(-0.607) \approx 0.944$ (matching ${0.94}$ in (12.88), and first-stage $F = (-0.607/0.127)^{2} \approx 22.9 \approx 23 \gt 16.4$ in `Table 12.4`). (2) In the control-function regression `reg loggdp risk u`, $\widehat{\alpha} = -0.57$ ($\vert t\vert = 4.7$, exact $F _ {1, 61} = 22.1$ under conditional normality in `Theorem 12.15`) is strongly negative, reflecting severe classical/institutional measurement-error attenuation in the 1985–1995 expropriation-risk index (`Example (12.3 measurement error in the regressor)`) outweighing upward reverse-causality bias in OLS ($\widehat{\beta} _ {\mathrm{ols}} = 0.52 \lt \widehat{\beta} _ {\mathrm{iv}} = 0.94$). Note that with $n = 64$ cross-country observations clustered by colonizer or historical mortality-estimate imputations (Albouy (2012, Section II)), homoskedastic first-stage $F$ and standard errors should be supplemented with cluster-robust $\text{effective-}F$ (`Montiel Olea and Pflueger (2013, Proposition 1)`) and Anderson–Rubin confidence sets (`Anderson and Rubin (1949, Section 3)`).

**Note.** Replicates Acemoglu, Johnson, and Robinson's (2001) settler-mortality IV regression of log GDP per capita on expropriation risk in (12.86)-(12.88) with Stock-Yogo and endogeneity diagnostics. Section 12.40 Example: Acemoglu, Johnson, and Robinson (2001). Source passage: Ch_12/Ch_12.md, lines 3316-3350; manuscript p. 401-403.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369) (2) Albouy, David Y. (2012): “The colonial origins of comparative development: An empirical investigation: Comment,” *American Economic Review*, 102, 3059-3076. · [DOI 10.1257/aer.102.6.3059](https://doi.org/10.1257/aer.102.6.3059) (3) Anderson, Theodore W. and H. Rubin (1949): “Estimation of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 20, 46-63. · [DOI 10.1214/aoms/1177730090](https://doi.org/10.1214/aoms/1177730090) (4) Montiel Olea, José Luis and Carolin Pflueger (2013): “A robust test for weak instruments,” *Journal of Business and Economic Statistics*, 31, 358-369. · [DOI 10.1080/00401706.2013.806694](https://doi.org/10.1080/00401706.2013.806694)
