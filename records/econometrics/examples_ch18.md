<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch18.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 5 entries (5 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (Section 18.2 Minimum Wage in New Jersey)

**Depends on:** Definition (18.2 difference and difference-in-difference estimators), Definition (18.2 basic difference-in-difference model), Definition (18.2 difference-in-difference model with controls), Exercise 18.1

**Statement.**
The most well-known application of the difference in difference methodology is Card and Krueger (1994) who investigated the impact of New Jersey's 1992 increase of the minimum hourly wage from &#8203;\$4.25 to &#8203;\$5.05. Classical economics teaches that an increase in the minimum wage will lead to decreases in employment and increases in prices. To investigate the magnitude of this impact the authors surveyed a panel of 331 fast food restaurants in New Jersey during the period 2/15/1992-3/4/1992 (before the enactment of the minimum wage increase) and then again during the period 11/5/1992-12/31/1992 (after the enactment). Fast food restaurants were selected for investigation as they are a major employer of minimum wage employees. Before the change about $30 {\char"25}$ of the sampled workers were paid the minimum wage of ${\char"24} 4.25$.

Table 18.1: Average Employment at Fast Food Restaurants
| &nbsp; | New Jersey | Pennsylvania | Difference |
| :--- | :--- | :--- | :--- |
| Before Increase | 20.43 | 23.38 | 2.95 |
| After Increase | 20.90 | 21.10 | 0.20 |
| Difference | 0.47 | -2.28 | **2.75** |


The data file CK1994 is extracted from the original Card-Krueger data set and is posted on the textbook webpage.

Table 18.1 (first column) displays the mean number ${ }^{1}$ of full-time equivalent employees ${ }^{2}$ at New Jersey fast food restaurants before and after the minimum wage increase. Before the increase the average number of employees was 20.4 . After the increase the average number of employees was 20.9 . Contrary to the predictions of conventional theory employment slightly increased (by 0.5 employees per restaurant) rather than decreased.

Card and Krueger selected eastern Pennsylvania for their control sample. The minimum wage was constant at &#8203;\$4.25 an hour in the state of Pennsylvania during 1992. At the beginning of the year starting wages at fast food restaurants in the two states were similar. The two areas (New Jersey and eastern Pennsylvania) share further similarities. Any trends or economic shocks which affect one state are likely to affect both. Therefore Card and Krueger argued that it is appropriate to treat eastern Pennsylvania as a control. This means that in the absence of a minimum wage increase they expected the same changes in employment to occur in both New Jersey and eastern Pennsylvania.

Card and Krueger surveyed a panel of 79 fast food restaurants in eastern Pennsylvania simultaneously while surveying the New Jersey restaurants. The average number of full-time equivalent employees is displayed in the second column of Table 18.1. Before the policy change the average number of employees was 23.4. After the policy change the average number was 21.1. Thus in Pennsylvania average employment decreased by 2.3 employees per restaurant.

Treating Pennsylvania as a control means comparing the change in New Jersey (0.5) with that in Pennsylvnia (-2.3). The difference (2.75 employees per restaurant) is the difference-in-difference estimate of the impact of the minimum wage increase. In complete contradiction to conventional economic theory the estimate indicates an increase in employment rather than a decrease. This surprising estimate has been widely discussed among economists ${ }^{3}$ and the popular press.

It is constructive to re-write the estimates from Table 18.1 in regression format. Let $Y _ {i t}$ denote employment at restaurant $i$ surveyed at time $t$. Let $\mathit{State} _ {i}$ be a dummy variable indicating the state, with $\mathit{State} _ {i}=1$ for New Jersey and $\mathit{State} _ {i}=0$ for Pennsylvania. Let $\mathit{Time} _ {t}$ be a dummy variable indicating the time period, with $\mathit{Time} _ {t}=0$ for the period before the policy change and $\mathit{Time} _ {t}=1$ for the period after the policy change. Let $D _ {i t}$ denote a treatment dummy, with $D _ {i t}=1$ if the minimum wage equals ${\char"24} 5.05$ and $D _ {i t}=0$ if the minimum wage equals ${\char"24} 4.25$. In this application it equals the interaction dummy $D _ {i t}=\mathit{State} _ {i} \mathit{Time} _ {t}$.

Table 18.1 is a saturated regression in the two dummy variables and can therefore be written as the regression equation

$$
    Y _ {i t}=\beta _ {0}+\beta _ {1} \mathit{State} _ {i}+\beta _ {2} \mathit{Time} _ {t}+\theta D _ {i t}+\varepsilon _ {i t} . \qquad (18.1)
$$

Indeed the coefficients can be written in terms of Table 18.1 by the following correspondence:

| &nbsp; | New Jersey | Pennsylvania | Difference |
| :--- | :--- | :--- | :--- |
| Before Increase | $\beta _ {0}+\beta _ {1}$ | $\beta _ {0}$ | $\beta _ {1}$ |
| After Increase | $\beta _ {0}+\beta _ {1}+\beta _ {2}+\theta$ | $\beta _ {0}+\beta _ {2}$ | $\beta _ {1}+\theta$ |
| Difference | $\beta _ {2}+\theta$ | $\beta _ {2}$ | $\theta$ |

We see that the coefficients in the regression (18.1) correspond to interpretable difference and difference in difference estimands. $\beta _ {1}$ is the difference estimand of the effect of "New Jersey vs. Pennsylvania" in the period before the policy change. $\beta _ {2}$ is the difference estimand of the time effect in the control state. $\theta$ is the difference in difference estimand - the change in New Jersey relative to the change in Pennsylvania.

Our estimate of the regression (18.1) is

$$
    Y _ {i t}=\underset{(1.4)}{23.4}-\underset{(1.5)}{2.9} \mathit{State} _ {i}-\underset{(1.2)}{2.3} \mathit{Time} _ {t}+\underset{(1.34)}{2.75} D _ {i t}+\varepsilon _ {i t} . \qquad (18.2)
$$

The standard errors are clustered by restaurant. As expected the coefficient $\widehat{\theta}$ on the treatment dummy precisely equals the difference in difference estimate from Table 18.1. The coefficient estimates can be interpreted as described. The pre-change difference between New Jersey and Pennsylvania is -2.9 and the time effect is -2.3. The difference in difference effect is 2.75. The t-statistic to test the hypothesis of zero effect is just above 2 with an asymptotic p-value of 0.04.

Since the observations are divided into the groups $\mathit{State} _ {i}=0$ and $\mathit{State} _ {i}=1$ and $\mathit{Time} _ {t}$ is equivalent to a time index this regression is identical to a two-way fixed effects regression of $Y _ {i t}$ on $D _ {i t}$ with state and time fixed effects. Furthermore, because the regressor $D _ {i t}$ does not vary across individuals within the state this fixed effects regression is unchanged if restaurant-level fixed effects are included instead of state fixed effects. (Restaurant fixed effects are orthogonal to any variable demeaned at the state level. See Exercise 18.1.) Thus the above regression is identical to the two-way fixed effects regression

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+v _ {t}+\varepsilon _ {i t} \qquad (18.3)
$$

where $u _ {i}$ is a restaurant fixed effect and $v _ {t}$ is a time fixed effect. The simplest method to implement this is by a one-way fixed effects regression with time dummies. The estimates are

$$
    Y _ {i t}=\underset{(1.34)}{2.75} D _ {i t}-\underset{(1.2)}{2.3} \mathit{Time} _ {t}+u _ {i}+\varepsilon _ {i t} \qquad (18.4)
$$

which are identical to the previous regression.

Many empirical studies report estimates both of the basic model and regressions with controls. For example we could augment the Card-Krueger regression to include the variable *hoursopen*, the number of hours a day the restaurant is open. A restaurant with longer hours will tend to have more employees.

$$
    Y _ {i t}=\underset{(1.31)}{2.84} D _ {i t}-\underset{(1.2)}{2.2} \mathit{Time} _ {t}+\underset{(0.4)}{1.2} \mathit{hoursopen} _ {i t}+u _ {i}+\varepsilon _ {i t} .
$$

The estimated effect is that a restaurant employs an additional 1.2 employees for each hour open and this effect is statistically significant. The estimated treatment effect is not meaningfully changed.

**Note (printed slip).** In Table 18.1, the 'Difference' column prints positive differences 2.95 and 0.20 (Pennsylvania minus New Jersey) in the first two rows, opposite in sign to New Jersey minus Pennsylvania (-2.95 and -0.20, matching the pre-change coefficient -2.9 in (18.2) and the parameter table on p. 656) and to the bottom-right difference-in-differences entry 2.75 = 0.47 - (-2.28).

**Note (addendum).** Mathematical completion: In the balanced two-wave panel ($N _ {1} = 331$ New Jersey and $N _ {0} = 79$ Pennsylvania restaurants, $N = 410$, $n = 820$), Table 18.1 gives $\widehat{\theta} = (20.90 - 20.43) - (21.10 - 23.38) = 0.47 - (-2.28) = 2.75$, $t = 2.75 / 1.34 \approx 2.052$, and two-sided normal $p = 2(1 - \Phi(2.052)) \approx 0.040$. For $T = 2$, within-restaurant demeaning in (18.4) gives $\dot{Y} _ {i2} - \dot{Y} _ {i1} = \Delta Y _ {i} := Y _ {i2} - Y _ {i1}$, reducing (18.4) to the cross-sectional regression $\Delta Y _ {i} = \beta _ {2} + \theta\mathit{State} _ {i} + \Delta\varepsilon _ {i}$; moreover, although the fitted residuals differ by $\widehat{\varepsilon} _ {it}^{\mathrm{FE}} = \widehat{\varepsilon} _ {it}^{\mathrm{pool}} - \overline{\widehat{\varepsilon}} _ {i\cdot}^{\mathrm{pool}}$, the *unadjusted* restaurant-clustered variance estimator for $(\widehat{\beta} _ {2}, \widehat{\theta})$ is algebraically identical between (18.2) and (18.4), equaling $N _ {0}^{-2}\sum _ {\mathit{State} _ {i}=0}(\Delta Y _ {i} - \overline{\Delta Y} _ {0})^{2}$ for $\widehat{\beta} _ {2}$ and $N _ {1}^{-2}\sum _ {\mathit{State} _ {i}=1}(\Delta Y _ {i} - \overline{\Delta Y} _ {1})^{2} + N _ {0}^{-2}\sum _ {\mathit{State} _ {i}=0}(\Delta Y _ {i} - \overline{\Delta Y} _ {0})^{2}$ for $\widehat{\theta}$ (matching standard errors `(1.2)` and `(1.34)` when `store` fixed effects are treated as nested within `store` clusters in the finite-sample multiplier rather than inflating by $(2N - 1)/(N - 2) \approx 2$; Cameron, Gelbach and Miller (2011)). Crucially, however, restaurant-level clustering ($G = 410$) requires errors $\varepsilon _ {it}$ to be mutually independent across restaurants (Hansen and Lee (2019, Theorem 9)): because $D _ {it} = \mathit{State} _ {i}\mathit{Time} _ {t}$ varies only across $G _ {\mathrm{state}} = 2$ states, any common state-wave economic shock invalidates restaurant-clustered standard errors (`Result (4.21 Moulton variance formula)`; Donald and Lang (2007)), while state-level clustering fails with $G _ {\mathrm{state}} = 2$ (Section 18.9; Hansen and Lee (2019, Assumption 1)). Finally, in the regression adding $\mathit{hoursopen} _ {it}$, interpreting ${2.84}$ causally requires $\mathit{hoursopen} _ {it}$ not to respond endogenously to the minimum-wage increase (Wooldridge (2025, Assumption NBC)).

**Note.** Card and Krueger (1994) fast-food employment study using datafile CK1994; footnotes 1-3 document sample-selection rules for missing observations, the definition of full-time equivalent employment, and the economic interpretation of the positive employment estimate. The book refers to Exercise 18.1 (marked UNVERIFIED, an exercise posed without a solution) for the orthogonality of restaurant-level fixed effects to variables demeaned at the state level. Section 18.2 Minimum Wage in New Jersey. Source passage: Ch_18/Ch_18.md, lines 13-25, 31-75, 85-91; manuscript p. 654-657.

**Note (references).** (1) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (2) Card, David and Alan B Krueger (1994): “Minimum wages and employment: A case study of the fast-food industry in New Jersey and Pennsylvania,” *American Economic Review*, 84, 772-793. · [Working-paper DOI 10.3386/w4509](https://doi.org/10.3386/w4509) (3) Donald, Stephen G. and Kevin Lang (2007): “Inference with difference-in-differences and other panel data,” *The Review of Economics and Statistics*, 89, 221-233. · [DOI 10.1162/rest.89.2.221](https://doi.org/10.1162/rest.89.2.221) (4) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (5) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Example (18.4 Card-Krueger regional employment breakdown)

**Depends on:** Example (Section 18.2 Minimum Wage in New Jersey), Definition (18.4 heterogeneous treatment effect and homogeneous control restriction)

**Statement.**
The Card-Krueger data set only contains observations from two states but the authors did record additional variables including the region of the state. They divided New Jersey into three regions (North, Central, and South) and eastern Pennsylvania into two regions (1 for northeast Philadelphia suburbs and 2 for the remainder).

Table 18.2 displays the mean number of full-time equivalent employees by region, before and after the minimum wage increase. We observe that two of the three New Jersey regions had nearly identical increases in employment and all three changes are small. We can also observe that both of the Pennsylvania regions had employment decreases though with different magnitudes.

Table 18.2: Average Employment at Fast Food Restaurants
| &nbsp; | South NJ | Central NJ | North NJ | PA 1 | PA 2 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Before Increase | 16.6 | 22.0 | 22.0 | 24.8 | 22.2 |
| After Increase | 17.3 | 21.4 | 22.7 | 21.0 | 21.2 |
| Difference | 0.7 | -0.6 | 0.7 | -3.8 | -1.0 |

**Note (addendum).** Mathematical completion: In the balanced restaurant panel ($N _ {\mathrm{NJ}} = \sum _ {r=1}^{3} m _ {\mathrm{NJ},r} = 331$ and $N _ {\mathrm{PA}} = \sum _ {r=1}^{2} m _ {\mathrm{PA},r} = 79$), the state-level differences in Table 18.1 equal the restaurant-share weighted averages of the regional differences in Table 18.2, namely $\Delta\bar{Y} _ {\mathrm{NJ}} = \sum _ {r=1}^{3}(m _ {\mathrm{NJ},r}/331)\Delta\bar{Y} _ {\mathrm{NJ},r} = 0.47$ and $\Delta\bar{Y} _ {\mathrm{PA}} = \sum _ {r=1}^{2}(m _ {\mathrm{PA},r}/79)\Delta\bar{Y} _ {\mathrm{PA},r} = -2.28$ (for example, $36/79 \approx 0.456$ in PA 1 and $43/79 \approx 0.544$ in PA 2 give $-3.8(36/79) - 1.0(43/79) \approx -2.28$, whereas unweighted regional averages would equal $(0.7 - 0.6 + 0.7)/3 \approx 0.27$ and $(-3.8 - 1.0)/2 = -2.40$). Note also that if region-level economic shocks induce within-region correlation across restaurants, $G _ {\mathrm{reg}} = 5$ regions remains too small for $\text{large-}G$ cluster-robust asymptotics (Donald and Lang (2007); Hansen and Lee (2019, Assumption 1)).

**Note.** Section 18.4 Multiple Units. Source passage: Ch_18/Ch_18.md, lines 151-153, 163-168; manuscript p. 659.

**Note (references).** (1) Donald, Stephen G. and Kevin Lang (2007): “Inference with difference-in-differences and other panel data,” *The Review of Economics and Statistics*, 89, 221-233. · [DOI 10.1162/rest.89.2.221](https://doi.org/10.1162/rest.89.2.221) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Example (Section 18.5 Do Police Reduce Crime)

**Depends on:** Definition (18.2 basic difference-in-difference model), Procedure (18.4 regression exclusion tests for homogeneous treatment and control effects)

**Statement.**
DiTella and Schargrodsky (2004) use a difference-in-difference approach to study the question of whether the street presence of police officers reduces car theft. Rational crime models predict that the the presence of an observable police force will reduce crime rates (at least locally) due to deterrence. The causal effect is difficult to measure, however, as police forces are not allocated exogenously, but rather are allocated in anticipation of need. A difference-in-difference estimator requires an exogenous event which changes police allocations. The innovation in DiTella-Schargrodsky was to use the police response to a terrorist attack as exogenous variation.

In July 1994 there was a horrific terrorist attack on the main Jewish center in Buenos Aires, Argentina. Within two weeks the federal government provided police protection to all Jewish and Muslim buildings in the country. DiTella and Schargrodsky (2004) hypothesized that their presence, while allocated to deter a terror or reprisal attack, would also deter other street crimes such as automobile theft locally to the deployed police. The authors collected detailed information on car thefts in selected neighborhoods of Buenos Aires for April-December 1994, resulting in a panel for 876 city blocks. They hypothesized that the terrorist attack and the government's response were exogenous to auto thievery and is thus a valid treatment. They postulated that the deterrence effect would be strongest for any city block which contained a Jewish institution (and thus police protection). Potential car thiefs would be deterred from a burglary due to the threat of being caught. The deterrence effect was expected to weaken as the distance from the protected sites increased. The authors therefore proposed a difference-in-difference estimator based on the average number of car thefts per block, before and after the terrorist attack, and between city blocks with and without a Jewish institution. Their sample has 37 blocks with Jewish institutions (the treatment sample) and 839 blocks without an institution (the control sample).

The data file DS2004 is a slightly revised version of the author's AER replication file and is posted on the textbook webpage.

Table 18.3: Number of Car Thefts by City Block
| &nbsp; | Same Block | Not on Same Block | Difference |
| :--- | :--- | :--- | :--- |
| April-June | 0.112 | 0.095 | -0.017 |
| August-December | 0.035 | 0.105 | 0.070 |
| Difference | -0.077 | 0.010 | **-0.087** |


Table 18.3 displays the average number of car thefts per block, separately for the months before the July attack and the months after the July attack, and separately for city blocks which have a Jewish institution (and therefore received police protection starting in late July) and for other city blocks. We can see that the average number of car thefts dramatically decreased in the protected city blocks, from 0.112 per month to 0.035, while the average number in non-protected blocks was near-constant, rising from 0.095 to 0.105. Taking the difference in difference we find that the effect of police presence decreased car thefts by 0.087, which is about 78\%.

A general way to estimate a diff-in-diff model is a regression of the form (18.3) where $Y _ {i t}$ is the number of car thefts on block $i$ during month $t$, and $u _ {i}$ and $v _ {t}$ are block and month fixed effects. This regression ${ }^{4}$ yields the same estimate of 0.087 because the panel is balanced and there are no control variables.

The model (18.3) makes the strong assumption that the treatment effect is constant across the five treated months. We investigate this assumption in Table 18.4 which breaks down the car thefts by month. For the control sample the number of car thefts is near constant across the months. For seven of the eight months the average number per block ranges from 0.10 to 0.11, with only one month (June) a bit lower at 0.08. In the treatment sample the average number of thefts per block in the three months before the terrorist atack are similar to the averages in the control sample. But in the five months following the attack the number of car thefts is uniformly reduced. The averages range from 0.014 to 0.061. In each month after the attack the control sample has lower thefts with averages ranging from 0.047 to 0.085. Given the small sample size (37) of the treatment sample this is strikingly uniform evidence.

Table 18.4: Number of Car Thefts by City Block
| &nbsp; | &nbsp; | Same Block | Not on Same Block | Difference |
| :--- | :--- | :--- | :--- | :--- |
| Pre-Attack | April | 0.112 | 0.110 | -0.012 |
| &nbsp; | May | 0.088 | 0.100 | 0.012 |
| &nbsp; | June | 0.128 | 0.076 | -0.052 |
| Post-Attack | August | 0.047 | 0.111 | 0.064 |
| &nbsp; | September | 0.014 | 0.099 | 0.085 |
| &nbsp; | October | 0.061 | 0.108 | 0.047 |
| &nbsp; | November | 0.027 | 0.100 | 0.073 |
| &nbsp; | December | 0.027 | 0.106 | 0.079 |

We can formally test the homogeneity of the treatment effect by including four dummy variables for the interactions of four post-attack months with the treatment sample and then testing the exclusion of these variables. The p-value for this test is 0.81, exceedingly far from significant. Thus there is no reason in the data to be suspicious of the homogeneity assumption.

The goal was to estimate the causal effect of police presence as a deterrence for crime. Let us evaluate the case for identification. It seems reasonable to treat the terrorist attack as exogenous. The government response also appears exogenous. Neither is reasonably related to the auto theft rate. We also observe that the evidence in Tables 18.3 and 18.4 indicates that theft rates were similar in the pre-attack treatment and control samples. Thus the additional police protection seems credibly provided for the purpose of attack prevention rather than as an excuse for crime prevention. The general homogeneity of the theft rate across months, once allowing for the treatment effect, gives credibility to the claim that the police response was a causal effect. The terror attack itself did not reduce car theft rates as there seems to be no measurable effect outside of the treatment sample. Finally, while the paper does not explicitly address whether or not there was any other coincident event in July 1994 which may have effected these specific city blocks it is difficult to conceive of an alternative explanation for such a large effect. Our conclusion is that this is a strong identification argument. Police presence greatly reduces the incidence of car theft.

The authors asserted the inference that police presence deters crime more broadly. This is a tenuous extension as the paper does not provide direct evidence of this claim. While it may seem reasonable we should be cautious about making generalizations without supporting evidence.

Overall, DiTella and Schargrodsky (2004) is an excellent example of a well-articulated and credibly identified difference-in-difference estimate of an important policy effect.

**Referenced equations:**

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+v _ {t}+\varepsilon _ {i t} \qquad (18.3)
$$

**Note (printed slip).** In Table 18.3, the 'Difference' column subtracts 'Same Block' from 'Not on Same Block' in the first two rows (0.095 - 0.112 = -0.017 and 0.105 - 0.035 = 0.070) whereas the bottom-right difference-in-differences cell -0.087 subtracts in the opposite direction (-0.077 - 0.010 = -0.087), and the text below reports the regression (18.3) treatment coefficient without its minus sign as 0.087.

**Note (printed slip).** In Table 18.4, the April 'Difference' cell prints -0.012, whereas 0.110 - 0.112 = -0.002.

**Note (printed slip).** In the discussion of Table 18.4, the text prints 'In each month after the attack the control sample has lower thefts with averages ranging from 0.047 to 0.085'; in Table 18.4 it is the treatment sample ('Same Block') that has lower thefts (0.014 to 0.061 versus 0.099 to 0.111 in the control sample), while 0.047 to 0.085 is the range of the monthly differences in the final column.

**Note (addendum).** Mathematical completion: (1) *Multi-period balanced TWFE identity*: With $N _ {1} = 37$ treated and $N _ {0} = 839$ control blocks ($N = 876$) observed over a balanced $T = 8$-month panel ($T _ {\mathrm{pre}} = 3$ pre-attack and $T _ {\mathrm{post}} = 5$ post-attack months, July excluded) and common timing $D _ {i t} = G _ {i}P _ {t}$ ($\bar{G} = 37/876$, $\bar{P} = 5/8$), $\ddot{D} _ {it} = (G _ {i} - \bar{G})(P _ {t} - \bar{P})$ satisfies $(\sum _ {i,t}\ddot{D} _ {it}^{2})^{-1}\sum _ {i,t}\ddot{D} _ {it}Y _ {it} = (\bar{Y} _ {1,\mathrm{post}} - \bar{Y} _ {1,\mathrm{pre}}) - (\bar{Y} _ {0,\mathrm{post}} - \bar{Y} _ {0,\mathrm{pre}}) = -0.087$, so block-and-month TWFE (18.3) reproduces the collapsed ${2 \times 2}$ DiD of Table 18.3 despite $T _ {\mathrm{pre}} \ne T _ {\mathrm{post}}$ (matching Table 18.4's unweighted monthly averages: $(0.047 + 0.014 + 0.061 + 0.027 + 0.027)/5 = 0.0352 \approx 0.035$, $(0.110 + 0.100 + 0.076)/3 = 0.0953 \approx 0.095$, and $(0.111 + 0.099 + 0.108 + 0.100 + 0.106)/5 = 0.1048 \approx 0.105$). (2) *Relative effect baseline and spatial SUTVA*: The reported $78{\char"25}$ reduction divides $\widehat{\theta} = -0.087$ by the *pre-attack* treated mean ${0.112}$ ($-0.087 / 0.112 = -77.7{\char"25}$), whereas dividing by the DiD counterfactual post-attack untreated mean $\bar{Y} _ {1,\mathrm{pre}} + (\bar{Y} _ {0,\mathrm{post}} - \bar{Y} _ {0,\mathrm{pre}}) = 0.112 + 0.010 = 0.122$ gives $-0.087 / 0.122 = -71.3{\char"25}$. Moreover, interpreting $\theta$ as net crime deterrence requires SUTVA (Wooldridge (2025, Assumption SUTVA)): if police presence displaces ${\delta \gt 0}$ thefts per protected block onto control blocks, $\bar{Y} _ {0,\mathrm{post}} - \bar{Y} _ {0,\mathrm{pre}}$ rises by $(37/839)\delta$ and DiD estimates $\theta _ {\mathrm{direct}} - (1 + 37/839)\delta$, overstating aggregate deterrence (partially tested in `Exercise 18.7`).

**Note.** DiTella and Schargrodsky (2004) Buenos Aires police-deployment study using datafile DS2004; footnote 4 notes that July observations are omitted because car-theft data in that month cover only the first half of July. Section 18.5 Do Police Reduce Crime? Source passage: Ch_18/Ch_18.md, lines 173-211; manuscript p. 660-661.

**Note (references).** (1) DiTella, Rafael and Ernesto Schargrodsky (2004): “Do police reduce crime? Estimates using the allocation of police forces after a terrorist attack,” *American Economic Review*, 94, 115-138. · [DOI 10.1257/000282804322970733](https://doi.org/10.1257/000282804322970733) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Example (Section 18.7 Do Blue Laws Affect Liquor Sales)

**Depends on:** Definition (18.2 difference-in-difference model with controls), Definition (18.6 difference-in-difference models with heterogeneous linear trends), Procedure (18.6 estimation of difference-in-difference model with unit-specific linear trends)

**Statement.**
Historically many U.S. states prohibited or limited the sale of alcoholic beverages on Sundays. These laws are known as "blue laws". In recent years these laws have been relaxed. Have these changes led to increased consumption of alcoholic beverages? Bernheim, Meer and Novarro (2016) investigated this question using a detailed panel on alcohol consumption and sales hours. It is possible that observed changes coincident with changes in the law might reflect underlying trends. The fact that different states changed their laws during different years allows for a difference-in-difference methodology to identify the treatment effect.

The paper focuses on distilled liquor sales though wine and beer sales are also included in their data. An abridged version of their data set BMN2016 is posted on the textbook webpage. Liquor is measured in per capita gallons of pure ethanol equivalent. The data are state-level for 47 U.S. states for the years 1970-2007, unbalanced.

The authors carefully gathered information on the allowable hours that alcohol can be sold on a Sunday. They make a distinction between off-premise sales (liquor stores, supermarkets) where consumption is off-premise, and on-premise sales (restaurants, bars) where consumption is on-premise. Let $Y _ {i t}$ denote the natural logarithm of per-capita liquor sales in state $i$ in year $t$. A simplified version of their basic model is

$$
    \begin{aligned}
    Y _ {i t}= & \underset{(0.003)}{0.011} \mathit{OnHours} _ {i t}+\underset{(0.003)}{0.003} \mathit{OffHours} _ {i t}-\underset{(0.004)}{0.013} UR _ {i t} \cr
    & +\underset{(0.008)}{0.029} \mathit{OnOutFlows} _ {i t}-\underset{(0.010)}{0.000} \mathit{OffOutFlows} _ {i t}+u _ {i}+v _ {t}+\varepsilon _ {i t} .
    \end{aligned}
    \qquad (18.7)
$$

OnHours and OffHours are the number of allowable Sunday on-premises and off-premises sale hours. UR is the state unemploment rate. OnOutFlows (OffOutFlows) is the weighted number of on(off)-premises sale hours less than neighbor states. These are added to adjust for possible cross-border transactions. The model includes both state and year fixed effects. The standard errors are clustered by state.

The estimates indicate that increased on-premise sale hours lead to a small increase in liquor sales. This is consistent with alcohol being a complementary good in social (restaurant and bar) settings. The small and insignificant coefficient on *OffHours* indicates that increased off-premise sale hours does not lead to an increase in liquor sales. This is consistent with rational consumers who adjust their purchases to known hours. The negative effect of the unemployment rate means that liquor sales are pro-cyclical.

The authors were concerned whether their dynamic and trend specifications were correctly specified so tried some alternative specifications and interactions. To understand the trend issue we plot in Figure 18.1 the time-series path of the log of per-capita liquor sales for three states: California, Iowa, and New York. You can see that all three exhibit a downward trend from 1970 until about 1995 and then an increasing trend. The trend components of the three series, however, are not identical. This suggests that it may be incorrect to treat the trends as common across states.

If we augment the basic model to include state-specific linear trends the estimates are as follows.

$$
    \begin{aligned}
    Y _ {i t}= & \underset{(0.002)}{0.000} \mathit{OnHours} _ {i t}+\underset{(0.002)}{0.002} \mathit{OffHours} _ {i t}-\underset{(0.004)}{0.015} UR _ {i t} \cr
    & +\underset{(0.005)}{0.005} \mathit{OnOutFlows} _ {i t}-\underset{(0.005)}{0.005} \mathit{OffOutFlows} _ {i t}+t w _ {i}+u _ {i}+v _ {t}+\varepsilon _ {i t} .
    \end{aligned}
    \qquad (18.8)
$$

The estimated coefficient for *OnHours* drops to zero and becomes insignificant. The other estimates do not change meaningfully. The authors only discuss this regression in a footnote stating that adding state-specific trends "demands a great deal from the data and leaves too little variation to identify the effects of interest." This is an unfortunate claim as actually the standard errors have decreased, not increased, indicating that the effects are better identified. The trouble is that *OnHours* and *OffHours* are trended and the trends vary by state. This means that these variables are correlated with the state-trend interaction. Omitting the trend interaction induced omitted variable bias. That explains why the coefficient estimates change when the trend specification changes.

*[Figure 18.1: image not reproduced; see manuscript p. 664.]*
Figure 18.1: Liquor Sales by State

Bernheim, Meer and Novarro (2016) is an excellent example of meticulous empirical work with careful attention to detail and isolating a treatment strategy. It is also a good example of how attention to trend specification can affect results.

**Note (addendum).** Mathematical completion: By `Theorem 3.5` (Frisch–Waugh–Lovell), adding ${47}$ state-specific linear trends $t w _ {i}$ in (18.8) strictly shrinks the residualized regressor Gram matrix in Loewner order ($\widehat{𝑸} _ {\mathrm{trend}} \le \widehat{𝑸} _ {\mathrm{TWFE}}$, which by itself enlarges $\widehat{𝑸}^{-1}$), yet the reported state-clustered standard errors fall (`0.003` to `0.002` and `0.008` to `0.005`) because projecting out $t w _ {i}$ removes persistent state-level trend components from $\widehat{\varepsilon} _ {gt}$ and sharply reduces within-state serial-correlation sums in $\widehat{\boldsymbol{\Omega}} _ {\mathrm{cl}} = \sum _ {g=1}^{47}(\sum _ {t}\dot{𝑿} _ {gt}\widehat{\varepsilon} _ {gt})(\sum _ {t}\dot{𝑿} _ {gt}\widehat{\varepsilon} _ {gt})^{\prime}$. Two qualifications apply: first, `OnOutFlows` *does* shift substantially from `0.029 (0.008)` ($t \approx 3.63$) in (18.7) to `0.005 (0.005)` ($t \approx 1.00$) in (18.8); second, smaller standard errors do not preclude attenuation bias under staggered, multi-valued policy reforms (*OnHours*, *OffHours* across 1970–2007), since if relaxing Sunday restrictions induces a gradually growing consumption response over post-repeal years, fitting unit linear trends $t w _ {i}$ alongside a static contemporaneous policy variable absorbs part of the dynamic treatment slope into $\widehat{w} _ {i}$ and biases static slope estimates toward zero (Wolfers (2006); De Chaisemartin and d'Haultfoeuille (2020); Wooldridge (2025, Section 8)).

**Note.** Section 18.7 Do Blue Laws Affect Liquor Sales? Source passage: Ch_18/Ch_18.md, lines 251-286; manuscript p. 662-664.

**Note (references).** (1) Bernheim, B. Douglas, Jonathan Meer and Neva K. Novarro (2016): “Do consumers exploit commitment opportunities? Evidence from natural experiments involving liquor consumption,” *American Economic Journal: Economic Policy*, 8, 41-69. · [DOI 10.1257/pol.20130351](https://doi.org/10.1257/pol.20130351) (2) de Chaisemartin, Clément and Xavier D'Haultfœuille (2020): “Two-way fixed effects estimators with heterogeneous treatment effects,” *American Economic Review*, 110, 2964-2996. · [DOI 10.1257/aer.20181169](https://doi.org/10.1257/aer.20181169) (3) Wolfers, Justin (2006): “Did unilateral divorce laws raise divorce rates? A reconciliation and new results,” *American Economic Review*, 96, 1802-1820. · [DOI 10.1257/aer.96.5.1802](https://doi.org/10.1257/aer.96.5.1802) (4) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Example (Section 18.8 Does Abortion Impact Crime)

**Depends on:** Definition (18.2 basic difference-in-difference model)

**Statement.**
In a highly-discussed paper, Donohue and Levitt (2001) used a difference-in-difference approach to develop an unusual theory. Crime rates fell dramatically throughout the United States in the 1990s. Donohue and Levitt postulated that one contributing explanation was the landmark 1973 legalization of abortion. The latter might affect the crime rate through two potential channels. First, it reduced the cohort size of young males. Second, it reduced the cohort size of young males at risk for criminal behavior. This suggests the substantial increase in abortions in the early 1970s will translate into a substantial reduction in crime 20 years later.

As you might imagine this paper was controversial on several dimensions. The paper was also meticulous in its empirical analysis, investigating the potential links using a variety of tools and differing levels of granularity. The most detailed-oriented regressions were presented at the very end of the paper where the authors exploited differences across age groups. These regressions took the form

$$
    \log \left(\mathit{Arrests} _ {i t b}\right)=\beta \mathit{Abortion} _ {i b}+u _ {i}+\lambda _ {t b}+\theta _ {i t}+\varepsilon _ {i t b}
$$

where $i, t$, and $b$ index state, year, and birth cohort. *Arrests* is the raw number of arrests for a given crime and *Abortion* is the ratio of abortions per live births. The regression includes state fixed effects, cohort-year interactions, and state-year interactions. By including all these interaction effects the regression is estimating a triple-difference, and is identifying the abortion impact on within-state cross-cohort variation, which is a much stronger identification argument than a simple cross-state diff-in-diff regression. Donohue and Levitt reported an estimate of $\beta$ equalling -0.028 with a small standard error. Based on these estimates Donohue and Levitt suggest that legalizing abortion reduced crime by about 15-25\%.

Unfortunately, their estimates contained an error. In an attempt to replicate Donohue-Levitt's work Foote and Goetz (2008) discovered that Donohue-Levitt's computer code inadvertently omitted the state-year interactions $\theta _ {i t}$. This was an important omission as without $\theta _ {i t}$ the estimates are based on a mix of cross-state and cross-cohort variation rather than just cross-cohort variation as claimed. Foote and Goetz re-estimated the regression and found an estimate of $\beta$ equalling -0.010. While still statistically different from zero, the reduction in magnitude substantially decreased the estimated impact. Foote and Gootz include more extensive empirical analysis as well.

Regardless of the errors and political ramifications the Donohue-Levitt paper is a very clever and creative use of the difference-in-difference method. It is unfortunate that this creative work was somewhat overshadowed by a debate over computer code.

I believe there are two important messages from this episode. First, include the appropriate controls! In the Donohue-Levitt regression they were correct to advocate for the regression which includes state-year interactions as this allows the most precise measurement of the desired causal impact. Second, check your code! Computation errors are pervasive in applied economic work. It is very easy to make errors; it is very difficult to clean them out of lengthy code. Errors in most papers are ignored as the details receive minor attention. Important and influential papers, however, are scrutinized. If you ever are so blessed as to write a paper which receives significant attention you will find it most embarrassing if a coding error is found after publication. The solution is to be pro-active and vigilant.

**Note (addendum).** Mathematical completion: In the three-way specification $\log(\mathit{Arrests} _ {itb}) = \beta\mathit{Abortion} _ {ib} + u _ {i} + \lambda _ {tb} + \theta _ {it} + \varepsilon _ {itb}$ (well-defined only on cells with $\mathit{Arrests} _ {itb} \gt 0$), each state indicator satisfies $d _ {i} = \sum _ {t}\mathbb{1}\lbrace\text{state } i, \text{ year } t\rbrace$, so $u _ {i}$ lies inside $\mathop{\mathrm{span}}\nolimits(\theta _ {it})$ and is algebraically redundant once state-year interactions $\theta _ {it}$ are included. By `Theorem 3.5` (FWL), in a balanced state-by-cohort cell array within each arrest year $t$, projecting out $(\theta _ {it}, \lambda _ {tb})$ double-demeans within each year $t$ via $\widetilde{W} _ {itb} = W _ {itb} - \bar{W} _ {it\cdot} - \bar{W} _ {\cdot tb} + \bar{W} _ {\cdot t\cdot}$, identifying $\beta$ purely from within-state-year cross-cohort contrasts (requiring $\sum _ {i,t,b}\widetilde{\mathit{Abortion}} _ {itb}^{2} \gt 0$). Omitting $\theta _ {it}$ (retaining only $u _ {i} + \lambda _ {tb}$) leaves state-year crime shocks $\theta _ {it}$ in the composite error and induces omitted-variable bias $(\sum _ {i,t,b}\ddot{\mathit{Abortion}} _ {itb}^{2})^{-1}\sum _ {i,t,b}\ddot{\mathit{Abortion}} _ {itb}\theta _ {it}$ whenever time-varying state crime shocks covary with state-cohort abortion variation; note also that using raw $\log(\mathit{Arrests} _ {itb})$ without controlling for $\log(\mathit{Population} _ {itb})$ conflates cohort-size changes with per-capita arrest-rate effects (Foote and Goetz (2008)).

**Note.** Section 18.8 Check Your Code: Does Abortion Impact Crime? Source passage: Ch_18/Ch_18.md, lines 290-304; manuscript p. 664-665.

**Note (references).** (1) Donohue, John J. III and Steven D. Levitt (2001): “The impact of legalized abortion on crime,” *The Quarterly Journal of Economics*, 116, 379-420. · [DOI 10.1162/00335530151144050](https://doi.org/10.1162/00335530151144050) (2) Foote, Christopher L. and Christopher F. Goetz (2008): “The impact of legalized abortion on crime: Comment,” *The Quarterly Journal of Economics*, 123, 407-423. · [DOI 10.1162/qjec.2008.123.1.407](https://doi.org/10.1162/qjec.2008.123.1.407)
