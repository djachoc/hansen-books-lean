[Econometrics: records](../README.md) / [`examples_ch18`](README.md)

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
