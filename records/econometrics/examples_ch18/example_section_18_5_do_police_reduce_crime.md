[Econometrics: records](../README.md) / [`examples_ch18`](README.md)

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
