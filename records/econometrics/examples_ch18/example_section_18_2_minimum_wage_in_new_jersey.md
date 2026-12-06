[Econometrics: records](../README.md) / [`examples_ch18`](README.md)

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
