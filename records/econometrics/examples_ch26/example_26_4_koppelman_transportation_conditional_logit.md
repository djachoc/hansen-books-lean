[Econometrics: records](../README.md) / [`examples_ch26`](README.md)

### Example (26.4 Koppelman transportation conditional logit)

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit response probabilities), Definition (26.4 conditional logit MLE), Result (26.4 conditional logit marginal effects), Definition (26.4 conditional logit average marginal effects)

**Statement.**
As a concrete example consider the dataset `Koppelman` on the textbook webpage. This is an abridged version of the dataset `ModeCanada` distributed with the R package `mlogit`, and used in the papers Forinash and Koppelman (1993), Koppelman and Wen (2000), and Wen and Koppelman (2001). The data are responses to a survey ${ }^{4}$ of Canadian business travelers concerning their actual travel choices in the Toronto-Montreal corridor. Each observation $(n=2779)$ is a specific individual making a specific trip. Four travel alternatives were considered: train, air, bus, and car. Available regressors include the *cost* of each alternative, the in-vehicle travel time (*intime*) of each alternative, household *income*, and an indicator if one of the trip endpoints is an *urban* center.

For example, in the `Koppelman` dataset the variables *cost* and *intime* are components of $X _ {j}$ while the variables *income* and *urban* are components of $W$.

Using the `Koppelman` dataset we estimate a conditional logit model. Estimates are reported in Table 26.1. Included as regressors are *cost*, *intime*, *income*, and *urban*. The base alternative is travel by train. The first two coefficient estimates are negative, meaning that the probability of selecting any mode of transport is decreasing in the monetary and time cost of this mode of travel. The income and urban variables are not alternative-specific so have coefficients which vary by alternative. The urban coefficient for air is positive and that for car is negative, indicating that the probability of air travel is increased relative to train travel if an endpoint is urban, and conversely for car travel. The income coefficient is positive for air travel and negative for bus travel, indicating that transportation choice is affected by a traveler's income in the expected way.

To illustrate, we report a set of estimated AME of cost and time factors on the probability of train travel in Table 26.2. We focus on train travel because the demand for high-speed rail was the focus of the original study. We calculate and report the AME of the monetary cost and travel time of train, air, and car travel. To convert the AME into approximate elasticities (which may be easier to interpret), divide each AME by the probability of train travel (0.17) and multiply by the sample mean of the factor, reported in the first column. You can calculate that the estimated approximate elasticity of train travel with respect to train cost is -0.9 , with respect to train travel time is -2.5, with respect to air cost is 1.0, with respect to air travel time is 0.25, with respect to car cost is 0.6, and with respect to car travel time is 1.5. These estimates indicate that train travel is sensitive to its travel time, is sensitive with respect to its monetary cost and that of airfare, and is sensitive to the travel time of car travel. We can use the estimated AME to calculate the rough effects of cost and travel time changes. For example, suppose high-speed rail reduces train travel time by 33\% - an average reduction of 75 minutes - while price is unchanged. The estimates imply this will increase train travel probability by 0.14, that is, from 17\% to 31\%, which is close to a doubling of usage.

Table 26.1: Multinomial Models for Transportation Choice
| &nbsp; | Variable | Cond. Logit | Nested Logit | Mixed Logit | Simple Multi. Probit | Multi. Probit |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | Cost | -0.022 <br> (0.003) | -0.011 <br> (0.002) | -0.023 <br> (0.004) | -0.018 <br> (0.002) | -0.005 <br> (0.002) |
| &nbsp; | Intime | -0.015 <br> (0.001) | -0.005 <br> (0.001) | -0.014 <br> (0.001) | -0.011 <br> (0.001) | -0.005 <br> (0.001) |
| &nbsp; | $\sigma$ (Intime) | &nbsp; | &nbsp; | 0.0048 <br> (0.0011) | &nbsp; | &nbsp; |
| Air | Income | 0.036 <br> (0.004) | 0.024 <br> (0.003) | 0.040 <br> (0.004) | 0.027 <br> (0.003) | 0.018 <br> (0.002) |
| &nbsp; | Urban | 0.29 <br> (0.09) | 0.28 <br> (0.09) | 0.35 <br> (0.11) | 0.29 <br> (0.07) | -0.38 <br> (0.07) |
| &nbsp; | Constant | -2.15 <br> (0.45) | -0.46 <br> (0.35) | -2.72 <br> (0.53) | -1.51 <br> (0.32) | 0.32 <br> (0.23) |
| Bus | Income | -0.051 <br> (0.018) | -0.049 <br> (0.018) | -0.050 <br> (0.018) | -0.019 <br> (0.008) | -0.008 <br> (0.007) |
| &nbsp; | Urban | -0.23 <br> (0.44) | -0.21 <br> (0.45) | -0.24 <br> (0.44) | -0.13 <br> (0.21) | -0.14 <br> (0.17) |
| &nbsp; | Constant | -1.79 <br> (0.79) | -1.55 <br> (0.77) | -1.82 <br> (0.79) | -1.45 <br> (0.40) | -0.23 <br> (0.59) |
| Car | Income | 0.008 <br> (0.003) | 0.017 <br> (0.003) | 0.008 <br> (0.003) | 0.006 <br> (0.002) | 0.013 <br> (0.003) |
| &nbsp; | Urban | -0.99 <br> (0.09) | -0.58 <br> (0.08) | -1.01 <br> (0.09) | -0.73 <br> (0.07) | -0.79 <br> (0.10) |
| &nbsp; | Constant | 1.86 <br> (0.19) | 1.19 <br> (0.17) | 1.89 <br> (0.19) | 1.44 <br> (0.14) | 1.51 <br> (0.20) |
| &nbsp; | $\tau$ (Car,Air) | &nbsp; | 0.24 <br> (0.05) | &nbsp; | &nbsp; | &nbsp; |
| &nbsp; | $\tau$ (Train,Bus) | &nbsp; | 1.00 <br> (NA) | &nbsp; | &nbsp; | &nbsp; |
| &nbsp; | Log likelihood | -2100.6 | -2044.4 | -2095.5 | -2109.3 | -2017.4 |

In many cases it is natural to expect that the coefficients $\gamma$ will vary across individuals. We discuss models with random $\gamma$ in Section 26.7. A simpler specification is to allow $\gamma$ to vary with the individual characteristic $W$. For example in the transportation application the opportunity cost of travel time is likely related to an individual's wage which can be proxied by household income. We can write this as $\gamma=\gamma _ {1}+\gamma _ {2} X$. Substituted into (26.7) we obtain the model

$$
    U _ {j}^{\ast}=W \beta _ {j}+X _ {j} \gamma _ {1}+X _ {j} W \gamma _ {2}+\varepsilon _ {j}
$$

where for simplicity we assume $W$ and $X _ {j}$ are scalar. This can be written in form (26.7) by redefining $X _ {j}$ as $\left(X _ {j}, X _ {j} W\right)$ and the same estimation methods apply. In our application this model yields a negative estimate for $\gamma _ {2}$, indicating that the cost of travel time is indeed increasing in income.

Table 26.2: AME of Cost and Time on Train Travel
| Effect of | Mean | Cond. Logit | Mixed Logit | Simple Multi. Probit | Multi. Probit |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Train Cost (&#8203;\$) | 56 | -0.27 <br> (0.04) | -0.28 <br> (0.05) | -0.32 <br> (0.04) | -0.08 <br> (0.03) |
| Train Time (min.) | 224 | -0.19 <br> (0.01) | -0.20 <br> (0.01) | -0.19 <br> (0.01) | -0.09 <br> (0.01) |
| Air Cost (&#8203;\$) | 153 | 0.11 <br> (0.02) | 0.11 <br> (0.02) | 0.13 <br> (0.02) | 0.05 <br> (0.02) |
| Air Time (min.) | 54 | 0.08 <br> (0.01) | 0.08 <br> (0.01) | 0.08 <br> (0.01) | 0.06 <br> (0.01) |
| Car Cost (&#8203;\$) | 65 | 0.16 <br> (0.01) | 0.17 <br> (0.03) | 0.18 <br> (0.02) | 0.02 <br> (0.01) |
| Car Time (min.) | 232 | 0.11 <br> (0.01) | 0.12 <br> (0.01) | 0.11 <br> (0.01) | 0.02 <br> (0.01) |

Note: For ease of reading, the reported AME estimates have been multiplied by 100.

**Referenced equations:**

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} . \qquad (26.7)
$$

**Note (printed slip).** In the heterogeneous-slope illustration before the unnumbered utility display, the linear specification for gamma prints gamma = gamma_1 + gamma_2 X; read gamma = gamma_1 + gamma_2 W, where W is the individual characteristic (household income), matching the substituted display U_j^* = W beta_j + X_j gamma_1 + X_j W gamma_2 + varepsilon_j.

**Note (addendum).** Mathematical completion: Because Table 26.2 reports $100 \times \widehat{\mathrm{AME}} _ {\mathtt{Train},\ell}$, dividing by ${100}$ and applying the text's ratio-of-means elasticity approximation $\widehat{\varepsilon} _ {\mathtt{Train},\ell} \approx \frac{\widehat{\mathrm{AME}} _ {\mathtt{Train},\ell}}{\bar{P} _ {\mathtt{Train}}}\bar{X} _ {\ell}$ with $\bar{P} _ {\mathtt{Train}} = 0.17$ yields: train cost $(-0.0027/0.17)(56) = -0.889 \approx -0.9$; train time $(-0.0019/0.17)(224) = -2.504 \approx -2.5$; air cost $(0.0011/0.17)(153) = 0.990 \approx 1.0$; air time $(0.0008/0.17)(54) = 0.254 \approx 0.25$; car cost $(0.0016/0.17)(65) = 0.612 \approx 0.6$; and car time $(0.0011/0.17)(232) = 1.501 \approx 1.5$ (note this differs slightly from the sample-average individual elasticity $\frac{1}{n}\sum _ {i=1}^{n}\widehat{\gamma} _ {m}X _ {i\ell,m}(\mathbb{1}\lbrace\ell = \mathtt{Train}\rbrace - \widehat{P} _ {\mathtt{Train}}(W _ {i}, X _ {i})){}$). For the high-speed rail scenario, $33{\char"25}$ of mean train time ${224}$ min is ${73.92 \approx 75}$ min, and first-order linear extrapolation $(-75)(-0.0019) = +0.1425 \approx +0.14$ raises predicted train share from ${0.17}$ to $0.3125 \approx 31{\char"25}$, whereas exact finite-change counterfactual evaluation computes $\frac{1}{n}\sum _ {i=1}^{n}\bigl[P _ {\mathtt{Train}}(W _ {i}, X _ {i}^{\mathrm{HSR}} \mid \widehat{\theta}) - P _ {\mathtt{Train}}(W _ {i}, X _ {i} \mid \widehat{\theta})\bigr]$ to account for logistic curvature over a large ${75}$-minute shift.

**Note.** Footnote 4 notes that the survey was conducted by the Canadian national rail carrier to assess demand for high-speed rail. Tables 26.1 and 26.2 also report estimates for the nested logit, mixed logit, simple multinomial probit, and general multinomial probit specifications discussed in Sections 26.6-26.9. Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 137-137, 155-155, 176-176, 194-233; manuscript p. 833-836.

**Note (references).** (1) Forinash, Christopher V. and Frank S. Koppelman (1993): “Application and interpretation of nested logit models of intercity mode choice,” *Transportation Research Record*, 98-106. (2) Koppelman, Frank S. and Chieh-Hua Wen (2000): “The paired combinatorial logit model: properties, estimation and application,” *Transportation Research Part B*, 34, 75-89. · [DOI 10.1016/s0191-2615(99)00012-0](https://doi.org/10.1016/s0191-2615%2899%2900012-0) (3) Wen, Chieh-Hua and Frank S. Koppelman (2001): “The generalized nested logit model,” *Transportation Research Part B*, 35, 627-641. · [DOI 10.1016/s0191-2615(00)00045-x](https://doi.org/10.1016/s0191-2615%2800%2900045-x)
