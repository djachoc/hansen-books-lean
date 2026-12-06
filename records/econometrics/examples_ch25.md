<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch25.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 4 entries (4 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (25.2 marriage probability given age)

**Depends on:** Definition (25.2 response probability)

**Statement.**
To illustrate, consider the probability of marriage given age. We use the cps09mar dataset, take the subset of men with a college degree $(n=6441)$, set $Y=1$ if the individual is married or widowed but not separated or divorced ${ }^{1}$ and set $Y=0$ otherwise. The regressor is age which takes values in [19,80].

In Figure 25.1(a) we plot two estimates of $P(x)$. The filled circles are nonparametric estimates - the empirical marriage frequency for each age - and the solid line is our preferred specification (a probit spline model, described below). What seems apparant is that the probability of marriage is near zero for age $=19$, increases linearly to 80\% around age $=35$, remains roughly flat at 80\% for ages 40-65, and increases for higher ages.

*[Figure 25.1: image not reproduced; see manuscript p. 812.]*
Figure 25.1: Probability of Marriage Given Age for College Educated Men

**Note (addendum).** Mathematical completion: Because `age` is recorded in integer years $a \in \lbrace19, \dots, 80\rbrace$, the nonparametric empirical marriage frequency at age $a$ is the cell mean $\widehat{P}(a) = n _ {a}^{-1}\sum _ {i=1}^{n}Y _ {i}\mathbb{1}\lbrace\mathit{age} _ {i} = a\rbrace$ where $n _ {a} := \sum _ {i=1}^{n}\mathbb{1}\lbrace\mathit{age} _ {i} = a\rbrace$, which is well-defined whenever $n _ {a} \ge 1$, coincides with saturated dummy-variable OLS on $\lbrace\mathbb{1}\lbrace\mathit{age} = a\rbrace\rbrace _ {a=19}^{80}$, automatically satisfies $0 \le \widehat{P}(a) \le 1$, and conditionally on $\lbrace\mathit{age} _ {i}\rbrace _ {i=1}^{n}$ under i.i.d. sampling has exact mean $P(a)$ and variance $P(a)(1 - P(a))/n _ {a}$ (`hansen_2022_probabilitystatistics :: Result (3.4 binomial moments)`).

**Note.** Footnote 1 specifies that marital equals 1, 2, 3, or 4. Section 25.2 Binary Choice Models. Source passage: Ch_25/Ch_25.md, lines 32-37; manuscript p. 811-812.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (25.3 linear probability model for marriage)

**Depends on:** Example (25.2 marriage probability given age), Definition (25.3 linear probability model)

**Statement.**
To illustrate, in Figure 25.1(b) we plot with the dash-dotted line the linear probability model fit to the observations in the sample described in the previous section. The fitted values are a poor approximation to the response probabilities. They also violate the [0,1] boundary for men above the age of 67. According to the model an 80-year-old is married with probability 113\%!

**Note (addendum).** Mathematical completion: Numerically, an affine fit $\widehat{P}(a) = \widehat{\beta} _ {0} + \widehat{\beta} _ {1}a$ that crosses $\widehat{P}(67) \approx 1.00$ and reaches $\widehat{P}(80) \approx 1.13$ has slope $\widehat{\beta} _ {1} \approx (1.13 - 1.00)/(80 - 67) = 0.010$ per year and intercept $\widehat{\beta} _ {0} \approx 0.33$ (predicting $\widehat{P}(19) \approx 0.52$ vs near $0{\char"25}$ empirically), illustrating both boundary violation $\widehat{P}(a) \gt 1$ for $a \gt (1 - \widehat{\beta} _ {0})/\widehat{\beta} _ {1} \approx 67$ and severe misspecification bias in the slope ($1.0{\char"25}$ vs $4.5{\char"25}$ per year on ages ${19}\text{–}{35}$ in Table 25.1); moreover, negative variance weights $\widehat{P}(X _ {i})(1 - \widehat{P}(X _ {i})) \lt 0$ for $\mathit{age} _ {i} \gt 67$ render naive feasible GLS for the linear probability model ill-posed without weight truncation.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 74-74; manuscript p. 813.

---

### Example (25.3 comparing linear and series models for marriage)

**Depends on:** Example (25.2 marriage probability given age), Example (25.3 linear probability model for marriage), Definition (25.3 probit model), Definition (25.3 linear series model), Definition (25.3 index series model)

**Statement.**
To illustrate the approximating capabilities of the models view Figure 25.1(b) which plots four estimated response probability functions: (1) Linear; (2) Probit; (3) Linear Series; (4) Probit Series. The first
two models are specified as linear in age. The two series models use a quadratic spline in age with kinks at 40 and 60.

As discussed earlier, in this application the linear probability model is a particularly poor fit. It overpredicts the probability for men under 30 and over 50, under-predicts the others, and violates the [0, 1] boundary. The simple probit model is also quite poor. It produces an estimated response probability function which is similar to the linear probability model for ages up to 60. Its advantage is that for ages over 60 it does not violate the [0, 1] boundary. In contrast, the two series models produce excellent fitted response probability functions. The two estimates are nearly identical for ages above 25. The main difference between the estimated functions is that the probit series model provides a globally excellent fit, while the linear series model fails for ages less than 25, severely violating the [0,1] boundary. The linear series model estimates that a 19-year-old is married with negative probability: -27\%!

To summarize, a probit series model has several excellent features. It is simple, based on a popular link function, globally approximates any continuous response probability function, and respects the [0,1] boundary. A linear series model is also a reasonable candidate, but has the disadvantage of not necessarily respecting the [0,1] boundary.

**Note (addendum).** Mathematical completion: A quadratic spline in age $a$ with knots ("kinks" in the second derivative) at ${40}$ and ${60}$ is represented by the $K = 5$ truncated-power basis $x _ {K}(a) = (1, a, a^{2}, (a - 40) _ {+}^{2}, (a - 60) _ {+}^{2})^{\prime}$ where $(u) _ {+} := \max(u, 0)$, spanning $C^{1}(ℝ)$ piecewise-quadratic functions with continuous first derivatives at $a = 40, 60$. Fitting $\Phi(x _ {K}(a)^{\prime}\beta _ {K})$ by probit MLE maps every real index value smoothly into $(0, 1)$, whereas fitting $x _ {K}(a)^{\prime}\beta _ {K}$ by least squares applies quadratic loss across dense interior ages and extrapolates steeply below age ${25}$ ($\widehat{P}(19) \approx -0.27 \lt 0$).

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 94-99; manuscript p. 813-814.

---

### Example (Section 25.10 Application)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.8 logit and probit covariance matrix estimators), Definition (25.9 average marginal effect and estimators)

**Statement.**
We illustrate with an application to the probability of marriage using the cps09mar dataset. We use the subsample of men with ages up to ${35}(n=9137)$. We include as regressors an individual's age, education, and indicators for Black, Asian, Hispanic, and three regions. We estimate linear logit and linear probit models, calculate coefficients and average marginal effects, and report robust standard errors. The results are reported in Table 25.1.

Reading the tables you will see that the logit and probit coefficient estimates all have the same signs but the logit coefficients are larger in magnitude. We see that the probability of marriage is increasing in age, is lower for Black individuals, and varies across geographic regions. The coefficients themselves are difficult to intepret so it is better to focus on the estimated marginal effects. Doing so, we see that the logit and probit estimates are essentially identical. This is a common finding in empirical applications when both provide good approximations to the response probability. Examining the coefficients further we see that the probability of marriage increases about 4.5\% for each year of age. The point estimate of the impact of education is 0.3\% per year of education, which is a small magnitude. Black men are married with a reduced probability of 15\% relative to the omitted category (men who are not Black, Asian, nor Hispanic). The estimated marginal effects for Asian and Hispanic men are small (1\% and -2\%, respectively) relative to the omitted category. Comparing regions we see that marriage rates are about 6-8\% higher in the Midwest, South, and West relative to the NorthEast (the omitted category). Equivalently, men in the NorthEast have a reduced probability of about 7\% relative to the rest of the country.

Two messages from this application are that the choice of logit versus probit is unimportant and that it is better to focus on marginal effects than coefficients. A hidden message is that (as for all econometric applications) model specification is critically important. The estimates in Table 25.1 are for men with ages 19-35. This choice was made so that the response probability would be well modeled with a single linear term in age. If instead the estimates were calculated on the full sample (and still using a linear specification) then the estimated marginal effect of age would have been 1\% per year rather than 4.5\%, a large mis-estimate of the effect of age on marriage probability.

Table 25.1: Binary Choice Regressions for Marriage
| &nbsp; | Logit | &nbsp; | Probit | &nbsp; |
| :--- | :---: | :---: | :---: | :---: |
| &nbsp; | Coefficient | AME | Coefficient | AME |
| age | 0.217 | 0.044 | 0.132 | 0.045 |
| &nbsp; | (0.006) | (0.001) | (0.003) | (0.001) |
| education | 0.014 | 0.003 | 0.009 | 0.003 |
| &nbsp; | (0.010) | (0.002) | (0.006) | (0.002) |
| Black | -0.767 | -0.156 | -0.454 | -0.153 |
| &nbsp; | (0.092) | (0.018) | (0.054) | (0.018) |
| Asian | 0.033 | 0.007 | 0.025 | 0.008 |
| &nbsp; | (0.103) | (0.021) | (0.063) | (0.021) |
| Hispanic | -0.084 | -0.017 | -0.048 | -0.017 |
| &nbsp; | (0.063) | (0.013) | (0.038) | (0.013) |
| MidWest | 0.272 | 0.056 | 0.165 | 0.056 |
| &nbsp; | (0.074) | (0.011) | (0.045) | (0.015) |
| South | 0.338 | 0.069 | 0.203 | 0.069 |
| &nbsp; | (0.070) | (0.014) | (0.043) | (0.014) |
| West | 0.383 | 0.078 | 0.228 | 0.077 |
| &nbsp; | (0.072) | (0.015) | (0.044) | (0.015) |
| Intercept | -6.45 | &nbsp; | -3.93 | &nbsp; |
| &nbsp; | (0.21) | &nbsp; | (0.12) | &nbsp; |

**Note (addendum).** Mathematical completion: Two numerical cross-checks illuminate Table 25.1: (1) Across all eight non-intercept regressors (and the intercept $-6.45 / -3.93 = 1.641$), the logit-to-probit coefficient ratios $\widehat{\beta} _ {j}^{\mathrm{logit}} / \widehat{\beta} _ {j}^{\mathrm{probit}}$ lie in $[1.56, 1.75]$ (e.g., $\mathit{age}$: ${0.217}/0.132 = 1.644$; $\mathit{Black}$: $-0.767/(-0.454) = 1.689$; $\mathit{West}$: ${0.383}/0.228 = 1.680$), sitting between the zero-index density ratio $\phi(0)/\Lambda^{\prime}(0) = 4/\sqrt{2\pi} \approx 1.596$ and the latent standard-deviation ratio $\pi/\sqrt{3} \approx 1.814$ (`Result (25.4 scale non-identification and identified parameters)`). (2) Dividing each reported $\widehat{\mathrm{AME}} _ {j}$ by $\widehat{\beta} _ {j}$ yields a nearly constant factor $\bar{g} _ {n}^{\mathrm{logit}} = n^{-1}\sum _ {i=1}^{n}\Lambda^{\prime}(X _ {i}^{\prime}\widehat{\beta}^{\mathrm{logit}}) \approx 0.203$ for logit (${0.044}/0.217 = 0.203$, $-0.156/(-0.767) = 0.203$, ${0.078}/0.383 = 0.204$) and $\bar{g} _ {n}^{\mathrm{probit}} = n^{-1}\sum _ {i=1}^{n}\phi(X _ {i}^{\prime}\widehat{\beta}^{\mathrm{probit}}) \approx 0.339$ for probit (${0.045}/0.132 = 0.341$, $-0.153/(-0.454) = 0.337$, ${0.077}/0.228 = 0.338$), confirming that Table 25.1 evaluates $\widehat{\mathrm{AME}} = \widehat{\beta}\bar{g} _ {n}$ from `Definition (25.9 average marginal effect and estimators)` even for the binary indicator variables (note also that the Logit AME standard error `(0.011)` on `MidWest` is slightly smaller than `0.074 * 0.204 = 0.0151` and Probit's `(0.015)`, likely a digit slip for `(0.015)`).

**Note.** Section 25.10 Application. Source passage: Ch_25/Ch_25.md, lines 470-474, 486-507; manuscript p. 821-822.
