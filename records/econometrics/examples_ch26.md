<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch26.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 11 entries (11 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (26.2 CPS marital status probabilities)

**Depends on:** Definition (26.2 multinomial response and response probability)

**Statement.**
We illustrate by extending the marriage status example of the previous chapter. The CPS variable *marital* records seven categories. We partition these into four alternatives: "married" ${ }^{1}$, "divorced", "separated", and "never married". Let $X$ be *age*. $P _ {j}(x)$ for $j=1, \ldots, 4$ is the probability of each marriage status as a function of age. For our illustration we take the population of college-educated women.

Since the response probabilities $P _ {j}(x)$ are nonparametrically identified a simple estimation method is binary response separately for each category. We plot in Figure 26.1(a) logit estimates using a quadratic spline in age and a single knot at age 40. The estimates show that the probability of "never married" decreases monotonically with age, that for "married" increases until around 38 and then decreases slowly, the probability of "divorced" increases monotonically with age, and the probability of "separated" is low for all age groups.

A defect of the estimates of Figure 26.1(a) is that the sum of the four estimated probabilities (displayed as "Total") does not equal one. This shows that separate estimation of the response probabilities neglects system information. For the remainder of this chapter the estimators discussed do not have this defect.

*[Figure 26.1: image not reproduced; see manuscript p. 830.]*
(a) Binary Response Estimates    (b) Multinomial Logit
Figure 26.1: Probability of Marital Status Given Age for College Educated Women

**Note (addendum).** Mathematical completion: With a quadratic spline in age and a single knot at ${40}$, the regressor basis is $z(x) = (1, x, x^{2}, (x - 40) _ {+}^{2})' \in ℝ^{4}$, which is $C^{1}$ across $x = 40$ with a jump in the second derivative. Estimating $J = 4$ separate binary logits $\widehat{P} _ {j}^{\mathrm{bin}}(x) = (1 + \exp(-z(x)'\widehat{\alpha} _ {j}))^{-1}$ fits $4 \times 4 = 16$ unconstrained parameters; although the intercept first-order conditions $\sum _ {i=1}^{n}(\mathbb{1}\lbrace Y _ {i} = j\rbrace - \widehat{P} _ {j}^{\mathrm{bin}}(X _ {i})) = 0$ force the *sample-average* sum $\frac{1}{n}\sum _ {i=1}^{n}\sum _ {j=1}^{4}\widehat{P} _ {j}^{\mathrm{bin}}(X _ {i}) = 1$, for $J \ge 3$ separate non-constant logistic curves $\sum _ {j=1}^{J}(1 + \exp(-z(x)'\alpha _ {j}))^{-1}$ cannot sum to ${1}$ identically on any open interval of $x$ (since meromorphic continuation to $ℂ$ shows complex poles at $z(x)'\alpha _ {j} = i\pi(2m + 1)$ can cancel only in opposite-slope pairs, leaving at least one uncanceled logistic term when $J$ is odd or all non-paired slopes zero).

**Note.** Continues the CPS marriage status illustration from Chapter 25; Footnote 1 records that marital = 1, 2, 3, 4 includes widowed. Section 26.2 Multinomial Response. Source passage: Ch_26/Ch_26.md, lines 23-31; manuscript p. 829-830.

---

### Example (26.3 CPS marital status multinomial logit)

**Depends on:** Example (26.2 CPS marital status probabilities), Definition (26.3 simple multinomial logit), Definition (26.3 multinomial logit MLE)

**Statement.**
To illustrate, we estimate the marriage status example of the previous section using multinomial logit and display the estimated response probabilities in Figure 26.1(b). The estimates are similar to the binary choice estimates in panel (a) but by construction sum to one.

**Note (addendum).** Mathematical completion: Using the same ${4}$-dimensional spline basis $z(x) = (1, x, x^{2}, (x - 40) _ {+}^{2})'$ across $J = 4$ marital categories under base normalization $\beta _ {4} = 0$, multinomial logit estimates $(J - 1) \times 4 = 12$ free parameters jointly, enforcing $\widehat{P} _ {j}(x) \in (0, 1)$ and $\sum _ {j=1}^{4}\widehat{P} _ {j}(x) = 1$ identically for every $x \in ℝ$ while also matching sample category shares $\frac{1}{n}\sum _ {i=1}^{n}\widehat{P} _ {j}(X _ {i}) = \frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} = j\rbrace$ via the intercept score equations.

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 109-109; manuscript p. 832.

---

### Example (26.4 student travel mode choice)

**Depends on:** Definition (26.2 latent utility model and base alternative)

**Statement.**
An example will help illustrate the setting. Suppose you (a student) need to select a mode of travel from your apartment to the university. Travel alternatives may include: walk, bicycle, bus, train, or car. Which will you select? Your choice will undoubtedly depend on a number of factors, and of particular importance is the cost ${ }^{3}$ of each alternative. We can model this by specifying that the utility $Y _ {j}^{\ast}$ (26.1) of alternative $j$ is a function of its cost $X _ {j}$.

**Referenced equations:**

$$
    U _ {j}^{\ast}=X^{\prime} \beta _ {j}+\varepsilon _ {j} \qquad (26.1)
$$

**Note (printed slip).** The passage prints Y_j^* when citing the latent utility (26.1); read U_j^*.

**Note.** Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 135-135; manuscript p. 833.

---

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

---

### Example (26.5 red bus blue bus puzzle)

**Depends on:** Result (26.5 logit odds ratio and IIA), Definition (26.5 independence of irrelevant alternatives)

**Statement.**
A famous example of this problem is the following setting. Suppose the alternatives are car and bus and suppose that the probability of the alternatives is split 50%-50%. Now suppose that we can split the bus alternative into "red bus" and "blue bus" so there are a total of three alternatives. Suppose the blue bus and red bus are close equivalents: they have similar schedules, convenience, and cost. In this context most individuals would be near indifferent between the blue and red bus so these alternatives would receive similar probabilities. It would thus seem reasonable to expect that the probabilities of these three choices would be close to 50%-25%-25%. The IIA condition, however, implies that the ratio of the first two probabilities must remain 1, so this implies that the probabilities of the three choices would be 33%-33%-33%. We deduce that the multinomial logit model implies that adding "red bus" to the choice list results in the reduction of car usage from 50% to 33%. This doesn't make sense; it is an unreasonable implication. This example is known as the "red bus/blue bus puzzle".

The source of the problem is that the IIA structure and multinomial logit model exclude differentiated substitutability among the alternatives. This may be appropriate when the alternatives (e.g. bus, train, and car) are clearly differentiated and have reasonably similar degrees of substitutability. It is not appropriate when a subset of alternatives (e.g. red bus and blue bus) are close substitutes.

**Note (addendum).** Mathematical completion: In random-utility terms (`Theorem 26.1`), starting from $\lbrace C, B\rbrace$ with equal systematic utilities $V _ {C} = V _ {B}$ ($P _ {C} = P _ {B} = 1/2$), introducing an identical option $B _ {\text{red}}$ ($V _ {B _ {\text{blue}}} = V _ {B _ {\text{red}}} = V _ {B} = V _ {C}$) under i.i.d. Type I extreme value errors assumes $\mathop{\mathrm{corr}}\nolimits(\varepsilon _ {B _ {\text{blue}}}, \varepsilon _ {B _ {\text{red}}}) = 0$, which inflates expected maximum bus utility from $V _ {B} + \gamma _ {\mathrm{Euler}}$ to $\log(e^{V _ {B}} + e^{V _ {B}}) + \gamma _ {\mathrm{Euler}} = V _ {B} + \log 2 + \gamma _ {\mathrm{Euler}}$ and forces $P _ {C} = P _ {B _ {\text{blue}}} = P _ {B _ {\text{red}}} = 1/3$. Grouping $\lbrace B _ {\text{blue}}, B _ {\text{red}}\rbrace$ into a bus nest with dissimilarity $\tau _ {B} \in (0, 1]$ (`Theorem 26.2`) gives $P _ {\text{Bus}} = \frac{(e^{V _ {B}/\tau _ {B}} + e^{V _ {B}/\tau _ {B}})^{\tau _ {B}}}{e^{V _ {C}} + (2e^{V _ {B}/\tau _ {B}})^{\tau _ {B}}} = \frac{2^{\tau _ {B}}}{1 + 2^{\tau _ {B}}}$, which converges as $\tau _ {B} \downarrow 0$ ($\mathop{\mathrm{corr}}\nolimits(\varepsilon _ {B _ {\text{blue}}}, \varepsilon _ {B _ {\text{red}}}) = 1 - \tau _ {B}^{2} \uparrow 1$) to $P _ {\text{Bus}} = 1/2$ and $(P _ {C}, P _ {B _ {\text{blue}}}, P _ {B _ {\text{red}}}) = (1/2, 1/4, 1/4)$.

**Note.** Section 26.5 Independence of Irrelevant Alternatives. Source passage: Ch_26/Ch_26.md, lines 250-252; manuscript p. 837.

---

### Example (26.6 nested automobile choice)

**Depends on:** Definition (26.6 nested logit model)

**Statement.**
To illustrate, consider a consumer choice of an automobile purchase. For simplicity suppose there are four choices: Honda Civic, Ford Fusion, Honda CR-V, and Ford Escape. The first two are compact cars and the last two are sports utility vehicles (SUVs). Consequently it is reasonable to think of the first two as substitutes and the last two as substitutes. We display this nesting as a tree diagram as in Figure 26.2. This shows the division of the decision "Car" into "Compact" and "Sports Utility Vehicle" and the further division by model.

*[Figure 26.2: image not reproduced; see manuscript p. 838.]*
Figure 26.2: Nested Choice

**Note.** Section 26.6 Nested Logit. Source passage: Ch_26/Ch_26.md, lines 282-285; manuscript p. 838.

---

### Example (26.6 Koppelman transportation nested logit)

**Depends on:** Example (26.4 Koppelman transportation conditional logit), Definition (26.6 nested logit model), Theorem 26.2, Definition (26.6 nested logit MLE)

**Statement.**
To illustrate, we estimate a nested logit model of transportation choice using the `Koppelman` dataset. To facilitate comparisons we estimate the same specification as for conditional logit. The difference is that we use the GEV distribution (26.13) with the groupings \{car, air\} and \{train, bus\}. This adds two dissimilarity parameters. The results are reported in the second column of Table 26.1.

The dissimilarity parameter estimate for \{car, air\} is 0.24 which is small. It implies a correlation of 0.94 between the car and air utility shocks. This suggests that the conditional logit model - which assumes the utility errors are independent - is misspecified. The dissimilarity parameter estimate for \{train, bus\} is on the boundary ${ }^{8}$ 1.00 so has no standard error.

**Referenced equations:**

$$
    F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right)=\exp \left(-\sum _ {j=1}^{J}\left[\sum _ {k=1}^{K _ {j}} \exp \left(-\frac{\varepsilon _ {j k}}{\tau _ {j}}\right)\right]^{\tau _ {j}}\right) . \qquad (26.13)
$$

**Note (addendum).** Mathematical completion: By `Definition (26.3 dissimilarity parameter)`, $\widehat{\tau} _ {\mathtt{Car},\mathtt{Air}} = 0.24$ implies within-nest error correlation $1 - 0.24^{2} = 0.9424 \approx 0.94$, and explains why the structural slope estimates in Table 26.1 (`Cost` $-0.011$, `Intime` $-0.005$) are smaller in magnitude than conditional logit (`Cost` $-0.022$, `Intime` $-0.015$): within the $\lbrace\mathtt{car}, \mathtt{air}\rbrace$ nest, `Theorem 26.2` divides utilities by $\widehat{\tau} _ {\mathtt{Car},\mathtt{Air}} = 0.24$, yielding effective within-nest slopes $-0.011/0.24 \approx -0.046$ and $-0.005/0.24 \approx -0.021$. Comparing log-likelihoods against conditional logit ($\tau _ {1} = \tau _ {2} = 1$) gives $L R = 2(-2044.4 - (-2100.6)) = 112.4$; because $H _ {0} : (\tau _ {1}, \tau _ {2}) = (1, 1)$ lies on a two-dimensional upper boundary of $(0, 1]^{2}$, the asymptotic null distribution of $L R$ is a $\bar{\chi}^{2}$ mixture of $\chi _ {0}^{2}, \chi _ {1}^{2}, \chi _ {2}^{2}$ (Self and Liang (1987, Case 7)), which $L R = 112.4$ overwhelmingly rejects.

**Note.** Reports estimates in the second column of Table 26.1. Footnote 8 explains that the unconstrained maximizer for the {train, bus} dissimilarity parameter exceeds 1, outside the parameter space, so estimation constrains tau = 1. Section 26.6 Nested Logit. Source passage: Ch_26/Ch_26.md, lines 319-321; manuscript p. 839-840.

**Note (references).** (1) Self, Steven G. and Kung-Yee Liang (1987): “Asymptotic properties of maximum likelihood estimators and likelihood ratio tests under nonstandard conditions,” *Journal of the American Statistical Association*, 82, 605-610. · [DOI 10.1080/01621459.1987.10478472](https://doi.org/10.1080/01621459.1987.10478472)

---

### Example (26.7 Koppelman transportation mixed logit)

**Depends on:** Example (26.4 Koppelman transportation conditional logit), Definition (26.7 mixed logit model and log-likelihood), Definition (26.7 Monte Carlo integration for mixed logit)

**Statement.**
To illustrate, we estimate a mixed logit model for the transportation application treating the coefficient on travel time as a normal random variable. The coefficient estimates are reported in Table 26.1 with estimated marginal effects in Table 26.2. The results are similar to the conditional logit model. The coefficient on travel time has a mean -0.014 which is nearly identical to the conditional logit estimate and a standard deviation of 0.005 which is about one-third of the value of the mean. This suggests that the coefficient is mildly heterogenous among travelers. An interpretation of this random coefficient is that travelers have heterogeneous costs associated with travel time.

**Note (addendum).** Mathematical completion: In Table 26.1, $\eta _ {\mathtt{Intime}} \sim \mathrm{N}(\widehat{\gamma}, \widehat{\sigma}^{2})$ has $\widehat{\gamma} = -0.014$ and $\widehat{\sigma} = 0.0048$ (rounded to ${0.005}$ in prose); under Gaussianity, an unbounded right tail implies $ℙ[\eta _ {\mathtt{Intime}} \gt 0] = \Phi(-0.014/0.0048) = \Phi(-2.917) \approx 0.0018$ ($0.18{\char"25}$ of travelers assigned positive marginal utility of travel time, motivating negated lognormal specifications as in `Exercise 26.17` when ${\eta \le 0}$ a.s. is required). Testing $H _ {0} : \sigma _ {\mathtt{Intime}}^{2} = 0$ (conditional logit) via $L R = 2(-2095.5 - (-2100.6)) = 10.2$ places $\sigma _ {\mathtt{Intime}}^{2} = 0$ on the boundary of $[0, \infty)$, so the null asymptotic distribution is $\frac{1}{2}\chi _ {0}^{2} + \frac{1}{2}\chi _ {1}^{2}$ (Self and Liang (1987, Case 5), $1{\char"25}$ critical value ${5.41}$), rejecting homogeneity.

**Note.** Section 26.7 Mixed Logit. Source passage: Ch_26/Ch_26.md, lines 391-391; manuscript p. 841.

**Note (references).** (1) Self, Steven G. and Kung-Yee Liang (1987): “Asymptotic properties of maximum likelihood estimators and likelihood ratio tests under nonstandard conditions,” *Journal of the American Statistical Association*, 82, 605-610. · [DOI 10.1080/01621459.1987.10478472](https://doi.org/10.1080/01621459.1987.10478472)

---

### Example (26.8 Koppelman transportation simple multinomial probit)

**Depends on:** Example (26.4 Koppelman transportation conditional logit), Definition (26.8 simple multinomial probit and MLE), Theorem 26.3

**Statement.**
To illustrate, we estimate a simple conditional multinomial probit model for transportation choice using the same specification as before. The results are reported in the fourth column of Table 26.1. We report average marginal effects in Table 26.2. We see that the estimated AME are very close to those of the conditional logit model.

**Note (addendum).** Mathematical completion: Although Table 26.2 confirms nearly identical average marginal effects between conditional logit and simple conditional multinomial probit, the raw slope estimates in Table 26.1 (`Cost` $-0.018$ vs $-0.022$; `Intime` $-0.011$ vs $-0.015$) reflect the different error-variance normalizations: conditional logit sets $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] = \pi^{2}/6$ ($\mathop{\mathrm{sd}}\nolimits[\varepsilon _ {j}] = \pi/\sqrt{6} \approx 1.283$), whereas simple multinomial probit (`Definition (26.8 simple multinomial probit and MLE)`) sets $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] = 1$ ($\mathop{\mathrm{sd}}\nolimits[\varepsilon _ {j}] = 1$), predicting a logit-to-simple-probit coefficient ratio near $\pi/\sqrt{6} \approx 1.283$ ($-0.022/-0.018 \approx 1.22$, $-0.015/-0.011 \approx 1.36$; note this differs from the binary logit-to-probit factor $\pi/\sqrt{3} \approx 1.814$ in `Result (25.4 scale non-identification and identified parameters)` by $\sqrt{2}$ because binary probit normalizes $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {1} - \varepsilon _ {2}] = 1$ rather than ${2}$).

**Note.** Section 26.8 Simple Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 435-435; manuscript p. 842.

---

### Example (26.9 Koppelman transportation general multinomial probit)

**Depends on:** Example (26.4 Koppelman transportation conditional logit), Definition (26.9 general multinomial probit and differenced utility), Definition (26.9 GHK simulated maximum likelihood)

**Statement.**
To illustrate, we estimate the general multinomial probit model for the transportation application. We set the base alternative to train and the scale alternative to air. The coefficient estimates are reported in Table 26.1 and marginal effects in Table 26.2. We see that the estimated marginal effects with respect to cost and travel time are considerably smaller than in the conditional logit model. This indicates greatly reduced price elasticity (-0.3) and travel time elasticity (-1.1). Suppose (as we considered in Section 26.4) that high-speed rail reduces train travel time by 33\%. The multinomial probit estimates imply that this increases train travel from 17\% to 24\% - about a 40\% increase. This is substantial but one-half of the increase estimated by conditional logit.

A multinomial probit model with four alternatives has five covariance parameters. The estimates for the transportation application are reported in the following ${3 \times 3}$ table. The diagonal elements are the variance estimates, the off-diagonal elements are the correlation estimates. One interesting finding is that the estimated correlation between air and car travel is 0.99, which is similar to the estimate from the nested logit model. In both frameworks the estimates indicate a high correlation between air and car travel, implying that specifications with independent errors are misspecified.

$$
    \left[\begin{array}{ccc}
    \widehat{\sigma} _ {\mathtt{Air}}^{2}=2 & & \cr
    \widehat{\rho} _ {\mathtt{Air}, \mathtt{Bus}}=0.60 & \widehat{\sigma} _ {\mathtt{Bus}}^{2}=0.41 & \cr
    \widehat{\rho} _ {\mathtt{Air}, \mathtt{Car}}=0.99 & \widehat{\rho} _ {\mathtt{Car}, \mathtt{Bus}}=0.60 & \widehat{\sigma} _ {\mathtt{Car}}^{2}=3.8
    \end{array}\right]
$$

**Note (addendum).** Mathematical completion: Three numerical and structural details clarify these estimates: (1) Using Table 26.2 (`Multi. Probit` column, divided by ${100}$) and $\bar{P} _ {\mathtt{Train}} = 0.17$, the approximate own-price elasticity is $(-0.0008/0.17)(56) = -0.264 \approx -0.3$, travel-time elasticity is $(-0.0009/0.17)(224) = -1.186$ (reported as $-1.1$ from unrounded AME), and a ${75}$-minute HSR time cut adds $(75)(0.0009) = 0.0675$ to ${0.17}$, yielding $0.2375 \approx 24{\char"25}$ (a $0.0675/0.17 \approx 39.7{\char"25} \approx 40{\char"25}$ relative increase). (2) With $J = 4$, there are $\frac{4 \times 3}{2} - 1 = 5$ free covariance parameters in the ${3 \times 3}$ *differenced* error covariance matrix $\Sigma _ {\mathtt{Train}} = \mathop{\mathrm{var}}\nolimits(\varepsilon _ {\mathtt{Air}} - \varepsilon _ {\mathtt{Train}}, \varepsilon _ {\mathtt{Bus}} - \varepsilon _ {\mathtt{Train}}, \varepsilon _ {\mathtt{Car}} - \varepsilon _ {\mathtt{Train}})$, with scale normalization $\sigma _ {\mathtt{Air},\mathtt{Train}}^{2} = 2$ matching Stata's `cmmprobit`. Crucially, under i.i.d. $\mathrm{N}(0, 1)$ structural errors (26.20), the benchmark differenced variances are $(2, 2, 2)$ and benchmark differenced correlations are $\frac{1}{\sqrt{2 \cdot 2}} = 0.50$ (not ${0}$); nonetheless, $\widehat{\rho} _ {\mathtt{Air},\mathtt{Car}} = 0.99$, heteroskedastic variances $(2, 0.41, 3.8)$, and $L R = 2(-2017.4 - (-2109.3)) = 183.8$ (${5}$ d.f.) decisively reject independent errors. (3) The reported ${3 \times 3}$ differenced correlation matrix $\widehat{R}$ has determinant $1 + 2(0.60)(0.99)(0.60) - (0.60^{2} + 0.99^{2} + 0.60^{2}) = 0.0127 \gt 0$ (and leading ${2 \times 2}$ minor $1 - 0.60^{2} = 0.64 \gt 0$), confirming $\widehat{\Sigma} _ {\mathtt{Train}} \gt 0$ is positive definite (though near-collinear between `Air` and `Car`).

**Note.** Section 26.9 General Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 468-478; manuscript p. 843.

---

### Example (26.10 ordered choice threshold crossing)

**Depends on:** Definition (26.10 ordered response probit and logit), Result (26.10 ordered response marginal effects)

**Statement.**
To illustrate, Figure 26.3 displays how the response probabilities are determined. The figure plots the distribution function of latent utility $U^{\ast}$ with four thresholds $\alpha _ {1}, \alpha _ {2}, \alpha _ {3}$ and $\alpha _ {4}$ displayed on the x-axis. The response $Y$ is determined by $U^{\ast}$ crossing each threshold. Each threshold is mapped to a point on the y-axis. The probability of each outcome is marked on the y-axis as the difference between each probability crossing.

*[Figure 26.3: image not reproduced; see manuscript p. 845.]*
Figure 26.3: Ordered Choice

**Note (addendum).** Mathematical completion: With four strictly ordered thresholds $\alpha _ {1} \lt \alpha _ {2} \lt \alpha _ {3} \lt \alpha _ {4}$, the real line is partitioned into $J = 5$ ordered categories $(-\infty, \alpha _ {1}], (\alpha _ {1}, \alpha _ {2}], (\alpha _ {2}, \alpha _ {3}], (\alpha _ {3}, \alpha _ {4}], (\alpha _ {4}, \infty)$; conditional on $X = x$, the plotted CDF of $U^{\ast} = x'\beta + \varepsilon$ is $F _ {U^{\ast} \mid X=x}(u) = G(u - x'\beta)$, so increasing the linear index $x'\beta$ shifts the entire CDF curve horizontally to the right, strictly decreasing $P _ {1}(x) = G(\alpha _ {1} - x'\beta)$ and strictly increasing $P _ {5}(x) = 1 - G(\alpha _ {4} - x'\beta)$.

**Note.** Section 26.10 Ordered Response. Source passage: Ch_26/Ch_26.md, lines 542-545; manuscript p. 845.
