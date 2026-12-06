<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch12.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 25 entries (25 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (12.3 measurement error in the regressor)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Measurement error in the regressor.** Suppose that ( $Y, Z$ ) are joint random variables, $\mathbb{E}[Y \mid Z]=Z^{\prime} \beta$ is linear, and $\beta$ is the structural parameter. $Z$ is not observed. Instead we observe $X=Z+u$ where $u$ is a $k \times 1$ measurement error, independent of $e$ and $Z$. This is an example of a latent variable model, where "latent" refers to an unobserved structural variable.

The model $X=Z+u$ with $Z$ and $u$ independent and $\mathbb{E}[u]=0$ is known as **classical measurement error**. This means that $X$ is a noisy but unbiased measure of $Z$.

By substitution we can express $Y$ as a function of the observed variable $X$.

$$
Y=Z^{\prime} \beta+e=(X-u)^{\prime} \beta+e=X^{\prime} \beta+v
$$

where $v=e-u^{\prime} \beta$. This means that ( $Y, X$ ) satisfy the linear equation

$$
Y=X^{\prime} \beta+v
$$

with an error $v$. But this error is not a projection error. Indeed,

$$
\mathbb{E}[X v]=\mathbb{E}\left[(Z+u)\left(e-u^{\prime} \beta\right)\right]=-\mathbb{E}\left[u u^{\prime}\right] \beta \neq 0
$$

if $\beta \neq 0$ and $\mathbb{E}\left[u u^{\prime}\right] \neq 0$. As we learned in the previous section, if $\mathbb{E}[X v] \neq 0$ then least squares estimation will be inconsistent.

We can calculate the form of the projection coefficient (which is consistently estimated by least squares). For simplicity suppose that $k=1$. We find

$$
\beta^{*}=\beta+\frac{\mathbb{E}[X v]}{\mathbb{E}\left[X^{2}\right]}=\beta\left(1-\frac{\mathbb{E}\left[u^{2}\right]}{\mathbb{E}\left[X^{2}\right]}\right) .
$$

Since $\mathbb{E}\left[u^{2}\right] / \mathbb{E}\left[X^{2}\right]<1$ the projection coefficient shrinks the structural parameter $\beta$ towards zero. This is called **measurement error bias** or **attenuation bias**.

To illustrate, Figure 12.1(a) displays the impact of measurement error on the regression line. The three solid points are pairs $(Y, Z)$ which are measured without error. The regression function drawn through these three points is marked as "No Measurement Error". The six open circles mark pairs $(Y, X)$ where $X=Z+u$ with $u=\{+1,-1\}$. Thus $X$ is a mis-measured version of $Z$. The six open circles spread the joint distribution along the x-axis, but not along the y-axis. The regression line drawn for these six points is marked as "With Measurement Error". You can see that the latter regression line is flattened relative to the original regression function. This is the attenuation bias due to measurement error.

*[Figure 12.1: image not reproduced; see manuscript p. 334.]*
Figure 12.1: Examples of Endogeneity

**Note (addendum).** Mathematical completion: Three precision extensions complete the classical measurement-error analysis (`Result (12.2 inconsistency and endogeneity bias of OLS)`): (1) *Centered slope versus uncentered projection*: In an equation with an intercept $Y = \alpha + Z^{*}\beta_{1} + e$ where observed $X = Z^{*} + u$ has $\operatorname{Cov}(Z^{*}, u) = 0$, $\operatorname{Cov}(Z^{*}, e) = \operatorname{Cov}(u, e) = 0$, $\sigma_{Z^{*}}^{2} := \operatorname{Var}(Z^{*}) > 0$, and $\sigma_{u}^{2} := \operatorname{Var}(u) > 0$, the population linear projection slope on $X$ equals $\beta_{1}^{*} = \frac{\operatorname{Cov}(X, Y)}{\operatorname{Var}(X)} = \beta_{1}\frac{\sigma_{Z^{*}}^{2}}{\sigma_{Z^{*}}^{2} + \sigma_{u}^{2}} = \beta_{1}\lambda$, where the *reliability ratio* $\lambda := \frac{\sigma_{Z^{*}}^{2}}{\sigma_{Z^{*}}^{2} + \sigma_{u}^{2}} \in (0, 1)$ strictly attenuates $\beta_{1}^{*}$ toward zero (the text's uncentered formula $\beta(1 - \mathbb{E}[u^{2}]/\mathbb{E}[X^{2}])$ implicitly assumes $\mathbb{E}[Z] = 0$ or no intercept; note $\mathbb{E}[u^{2}]/\mathbb{E}[X^{2}] = \mathbb{E}[u^{2}]/(\mathbb{E}[Z^{2}] + \mathbb{E}[u^{2}]) < 1$ requires $\mathbb{E}[Z^{2}] > 0$, and in Figure 12.1(a) with $Z \in \{-1, 0, 1\}$, $Y = Z$, and independent Rademacher $u \in \{-1, +1\}$, $\mathbb{E}[Z^{2}] = 2/3$ and $\mathbb{E}[u^{2}] = 1$ attenuate the slope from $1$ to $\frac{2/3}{5/3} = 0.4$). (2) *Multivariate contamination ($k > 1$)*: When $X = Z + u \in \mathbb{R}^{k}$ with $\mathbb{E}[ZZ^{\prime}] > 0$ and $\Sigma_{uu} := \mathbb{E}[uu^{\prime}] \ge 0$, $\beta^{*} = (\mathbb{E}[ZZ^{\prime}] + \Sigma_{uu})^{-1}\mathbb{E}[ZZ^{\prime}]\beta = \big(\boldsymbol{I}_{k} - (\mathbb{E}[ZZ^{\prime}] + \Sigma_{uu})^{-1}\Sigma_{uu}\big)\beta$; even if only the first coordinate $X_{1}$ is measured with error ($\Sigma_{uu} = \operatorname{diag}(\sigma_{u_{1}}^{2}, 0)$), correlation $\mathbb{E}[Z_{1}Z_{2}^{\prime}] \neq 0$ transmits bias to the OLS coefficients of the *perfectly measured* regressors $Z_{2}$! (3) *Contrast with non-classical measurement error*: Under Berkson / optimal-forecast error $Z = X + \eta$ where $\mathbb{E}[\eta \mid X] = 0$ (e.g., $X = \mathbb{E}[Z \mid \mathcal{I}]$ is a rational expectation), $Y = X^{\prime}\beta + (\eta^{\prime}\beta + e)$ satisfies $\mathbb{E}[\eta^{\prime}\beta + e \mid X] = 0$, producing *zero* attenuation bias in OLS of $Y$ on $X$; conversely, under mean-reverting non-classical error $X = Z^{*} + u$ with $\operatorname{Cov}(Z^{*}, u) < 0$, $\beta_{1}^{*} = \beta_{1}\frac{\sigma_{Z^{*}}^{2} + \operatorname{Cov}(Z^{*}, u)}{\sigma_{Z^{*}}^{2} + 2\operatorname{Cov}(Z^{*}, u) + \sigma_{u}^{2}}$ can over-attenuate or even reverse the sign of $\beta_{1}$ when $\operatorname{Cov}(Z^{*}, u) < -\sigma_{Z^{*}}^{2}$ (Bound, Brown, and Mathiowetz (2001, Section 2.1)).

**Note.** Defines classical measurement error $X = Z + u$ and derives measurement error (attenuation) bias in scalar OLS. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 64-99; manuscript p. 333.

**Note (references).** (1) Bound, John, Charles Brown, and Nancy Mathiowetz (2001): “Measurement error in survey data,” in James J. Heckman and Edward E. Leamer (editors) *Handbook of Econometrics*, Volume 5, 3705-3843, North Holland. · [DOI 10.1016/s1573-4412(01)05012-7](https://doi.org/10.1016/s1573-4412%2801%2905012-7)

---

### Example (12.3 supply and demand)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Supply and Demand.** The variables $Q$ and $P$ (quantity and price) are determined jointly by the demand equation

$$
Q=-\beta_{1} P+e_{1}
$$

and the supply equation

$$
Q=\beta_{2} P+e_{2} .
$$

Assume that $e=\left(e_{1}, e_{2}\right)$ satisfies $\mathbb{E}[e]=0$ and $\mathbb{E}\left[e e^{\prime}\right]=\boldsymbol{I}_{2}$ (the latter for simplicity). The question is: if we regress $Q$ on $P$, what happens?

It is helpful to solve for $Q$ and $P$ in terms of the errors. In matrix notation,

$$
\left[\begin{array}{cc}
1 & \beta_{1} \\
1 & -\beta_{2}
\end{array}\right]\binom{Q}{P}=\binom{e_{1}}{e_{2}}
$$

so

$$
\begin{aligned}
\binom{Q}{P} & =\left[\begin{array}{cc}
1 & \beta_{1} \\
1 & -\beta_{2}
\end{array}\right]^{-1}\binom{e_{1}}{e_{2}} \\
& =\left[\begin{array}{cc}
\beta_{2} & \beta_{1} \\
1 & -1
\end{array}\right]\binom{e_{1}}{e_{2}}\left(\frac{1}{\beta_{1}+\beta_{2}}\right) \\
& =\binom{\left(\beta_{2} e_{1}+\beta_{1} e_{2}\right) /\left(\beta_{1}+\beta_{2}\right)}{\left(e_{1}-e_{2}\right) /\left(\beta_{1}+\beta_{2}\right)} .
\end{aligned}
$$

The projection of $Q$ on $P$ yields $Q=\beta^{*} P+e^{*}$ with $\mathbb{E}\left[P e^{*}\right]=0$ and the projection coefficient is

$$
\beta^{*}=\frac{\mathbb{E}[P Q]}{\mathbb{E}\left[P^{2}\right]}=\frac{\beta_{2}-\beta_{1}}{2} .
$$

The projection coefficient $\beta^{*}$ equals neither the demand slope $\beta_{1}$ nor the supply slope $\beta_{2}$, but equals an average of the two. (The fact that it is a simple average is an artifact of the covariance structure.)

The OLS estimator satisfies $\widehat{\beta} \xrightarrow[p]{ } \beta^{*}$ and the limit does not equal either $\beta_{1}$ or $\beta_{2}$. This is called **simultaneous equations bias**. This occurs generally when $Y$ and $X$ are jointly determined, as in a market equilibrium.

Generally, when both the dependent variable and a regressor are simultaneously determined then the regressor should be treated as endogenous.

To illustrate, Figure 12.1(b) draws a supply/demand model with Quantity on the y -axis and Price on the x-axis. The supply and demand equations are $Q=P+\varepsilon_{1}$ and $Q=4-P-\varepsilon_{2}$, respectively. Suppose that the errors each have the Rademacher distribution $\varepsilon \in\{-1,+1\}$. This model has four equilibrium outcomes, marked by the four points in the figure. The regression line through these four points has a slope of zero and is marked as "Regression". This is what would be measured by a least squares regression of observed quantity on observed price. This is endogeneity bias due to simultaneity.

**Note (addendum).** Mathematical completion: Solving the simultaneous linear system requires the non-parallelism determinant condition $\det\bigl[\begin{smallmatrix}1 & \beta_{1} \\ 1 & -\beta_{2}\end{smallmatrix}\bigr] = -(\beta_{1} + \beta_{2}) \neq 0$ (achieved under normal downward-sloping demand $\beta_{1} > 0$ and upward-sloping supply $\beta_{2} > 0$). Relaxing the simplifying covariance normalization $\mathbb{E}[ee^{\prime}] = \boldsymbol{I}_{2}$ to a general zero-mean covariance matrix $\mathbb{E}[ee^{\prime}] = \bigl[\begin{smallmatrix}\sigma_{1}^{2} & \sigma_{12} \\ \sigma_{12} & \sigma_{2}^{2}\end{smallmatrix}\bigr]$ with $\operatorname{Var}(e_{1} - e_{2}) = \sigma_{1}^{2} - 2\sigma_{12} + \sigma_{2}^{2} > 0$ (so $\mathbb{E}[P^{2}] > 0$), direct substitution of $P = (e_{1} - e_{2})/(\beta_{1} + \beta_{2})$ and $Q = (\beta_{2}e_{1} + \beta_{1}e_{2})/(\beta_{1} + \beta_{2})$ yields the exact general simultaneity limit $\beta^{*} = \frac{\mathbb{E}[PQ]}{\mathbb{E}[P^{2}]} = \frac{\beta_{2}(\sigma_{1}^{2} - \sigma_{12}) - \beta_{1}(\sigma_{2}^{2} - \sigma_{12})}{\sigma_{1}^{2} - 2\sigma_{12} + \sigma_{2}^{2}}$. In particular, when demand and supply shocks are uncorrelated ($\sigma_{12} = 0$), $\beta^{*} = w\beta_{2} + (1 - w)(-\beta_{1})$ with $w := \frac{\sigma_{1}^{2}}{\sigma_{1}^{2} + \sigma_{2}^{2}} \in [0, 1]$ is a convex variance-weighted average of the supply slope $\beta_{2}$ (traced out by demand shifts $\sigma_{1}^{2}$) and the demand slope $-\beta_{1}$ (traced out by supply shifts $\sigma_{2}^{2}$), reducing to $(\beta_{2} - \beta_{1})/2$ when $\sigma_{1}^{2} = \sigma_{2}^{2}$. In Figure 12.1(b), $Q = P + \varepsilon_{1}$ and $Q = 4 - P - \varepsilon_{2}$ with independent Rademacher $\varepsilon_{1}, \varepsilon_{2} \in \{-1, +1\}$ yield the four equally likely equilibria $(P, Q) \in \{(1, 2), (2, 3), (2, 1), (3, 2)\}$, for which $\bar{P} = 2$, $\bar{Q} = 2$, and $\operatorname{Cov}(P, Q) = 0$ give exact zero projection slope.

**Note.** Derives simultaneous equations bias when quantity and price are jointly determined in market equilibrium. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 101-152; manuscript p. 334-335.

---

### Example (12.3 choice variables as regressors)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Choice Variables as Regressors.** Take the classic wage equation

$$
\log (\mathit{wage})=\beta \mathit{education}+e
$$

with $\beta$ the average causal effect of education on wages. If wages are affected by unobserved ability, and individuals with high ability self-select into higher education, then $e$ contains unobserved ability, so *education* and $e$ will be positively correlated. Hence *education* is endogenous. The positive correlation means that the linear projection coefficient $\beta^{*}$ will be upward biased relative to the structural coefficient $\beta$. Thus least squares (which is estimating the projection coefficient) will tend to over-estimate the causal effect of education on wages.

This type of endogeneity occurs generally when $Y$ and $X$ are both choices made by an economic agent, even if they are made at different points in time.

Generally, when both the dependent variable and a regressor are choice variables made by the same agent, the variables should be treated as endogenous.

This example was illustrated back in Figure 2.8 which displayed the joint distribution of wages and education of the population of Jennifers and Georges. In Figure 2.8, the plotted Average Causal Effect is the structural impact (on average in the population) of college education on wages. The plotted regression line has a larger slope, as it adds the endogeneity bias due to the fact that education is a choice variable.

**Note (addendum).** Mathematical completion: Formalizing via omitted latent ability $A$ (Griliches (1977, Section 2)), suppose $\log(\mathit{wage}) = \alpha + \beta\,\mathit{education} + \gamma A + u$ with $\operatorname{Var}(\mathit{education}) > 0$ and $\operatorname{Cov}(\mathit{education}, u) = 0$, so $e = \alpha + \gamma A + u$. By `Result (12.2 inconsistency and endogeneity bias of OLS)`, the bivariate linear projection slope equals $\beta^{*} = \beta + \gamma\frac{\operatorname{Cov}(\mathit{education}, A)}{\operatorname{Var}(\mathit{education})}$, which strictly exceeds $\beta$ whenever ability raises wages ($\gamma > 0$) and higher-ability agents self-select into more schooling ($\operatorname{Cov}(\mathit{education}, A) > 0$).

**Note.** Illustrates upward ability bias in a log-wage regression when schooling is chosen by the individual. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 154-166; manuscript p. 335.

**Note (references).** (1) Griliches, Zvi (1977): “Estimating the returns to schooling: Some econometric problems,” *Econometrica*, 45, 1-22. · [DOI 10.2307/1913285](https://doi.org/10.2307/1913285)

---

### Example (12.5 instrument for measurement error in the regressor)

**Depends on:** Definition 12.1, Example (12.3 measurement error in the regressor)

**Statement.**
**Measurement error in the regressor.** When $X$ is a mis-measured version of $Z$ a common choice for an instrument $Z_{2}$ is an alternative measurement of $Z$. For this $Z_{2}$ to satisfy the property of an instrumental variable the measurement error in $Z_{2}$ must be independent of that in $X$.

**Note (addendum).** Mathematical completion: In the classical errors-in-variables setup $Y = Z^{\prime}\beta + e$ and $X = Z + u_{1}$ (`Example (12.3 measurement error in the regressor)`), let $Z_{2} = Z + u_{2} \in \mathbb{R}^{k}$ be a second noisy measurement of the latent vector $Z$ with $\mathbb{E}\|Z\|^{2}, \mathbb{E}\|u_{1}\|^{2}, \mathbb{E}\|u_{2}\|^{2}, \mathbb{E}[e^{2}] < \infty$. Writing the observed structural equation $Y = X^{\prime}\beta + v$ with $v = e - u_{1}^{\prime}\beta$, `Definition 12.1` requires *only* uncorrelatedness rather than full statistical independence: if $\mathbb{E}[Ze] = 0$, $\mathbb{E}[u_{2}e] = 0$, $\mathbb{E}[Zu_{1}^{\prime}] = 0$, $\mathbb{E}[Zu_{2}^{\prime}] = 0$, and $\mathbb{E}[u_{2}u_{1}^{\prime}] = 0$, then (12.5) holds via $\mathbb{E}[Z_{2}v] = \mathbb{E}[(Z + u_{2})(e - u_{1}^{\prime}\beta)] = -\mathbb{E}[u_{2}u_{1}^{\prime}]\beta = 0$, (12.6) holds via $\mathbb{E}[Z_{2}Z_{2}^{\prime}] = \mathbb{E}[ZZ^{\prime}] + \mathbb{E}[u_{2}u_{2}^{\prime}] > 0$ whenever $\mathbb{E}[ZZ^{\prime}] > 0$, and full-rank relevance (12.7) holds via $\mathbb{E}[Z_{2}X^{\prime}] = \mathbb{E}[(Z + u_{2})(Z + u_{1})^{\prime}] = \mathbb{E}[ZZ^{\prime}] > 0$ (`rank = k`), consistently recovering $\beta = (\mathbb{E}[Z_{2}X^{\prime}])^{-1}\mathbb{E}[Z_{2}Y]$ without attenuation!

**Note.** Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 250-250; manuscript p. 337.

---

### Example (12.5 instruments for supply and demand)

**Depends on:** Definition 12.1, Example (12.3 supply and demand)

**Statement.**
**Supply and Demand.** An appropriate instrument for price $P$ in a demand equation is a variable $Z_{2}$ which influences supply but not demand. Such a variable affects the equilibrium values of $P$ and $Q$ but does not directly affect price except through quantity. Variables which affect supply but not demand are typically related to production costs.

An appropriate instrument for price in a supply equation is a variable which influences demand but not supply. Such a variable affects the equilibrium values of price and quantity but only affects price through quantity.

**Note (addendum).** Mathematical completion: Augmented with an observable supply cost shifter $Z_{2} \in \mathbb{R}$ (with $\mathbb{E}[Z_{2}] = 0$, $\operatorname{Var}(Z_{2}) > 0$, and $\mathbb{E}[Z_{2}e_{1}] = \mathbb{E}[Z_{2}e_{2}] = 0$), the demand-supply system of `Example (12.3 supply and demand)` becomes $Q = -\beta_{1}P + e_{1}$ (demand, excluding $Z_{2}$) and $Q = \beta_{2}P + \gamma_{2}Z_{2} + e_{2}$ (supply, with $\gamma_{2} \neq 0$ and $\beta_{1} + \beta_{2} \neq 0$). Solving for equilibrium yields the reduced form $P = \frac{-\gamma_{2}}{\beta_{1} + \beta_{2}}Z_{2} + \frac{e_{1} - e_{2}}{\beta_{1} + \beta_{2}}$ and $Q = \frac{\beta_{1}\gamma_{2}}{\beta_{1} + \beta_{2}}Z_{2} + \frac{\beta_{2}e_{1} + \beta_{1}e_{2}}{\beta_{1} + \beta_{2}}$. Consequently, $Z_{2}$ satisfies `Definition 12.1` for the demand equation: $\mathbb{E}[Z_{2}e_{1}] = 0$, $\mathbb{E}[Z_{2}^{2}] > 0$, and $\mathbb{E}[Z_{2}P] = \frac{-\gamma_{2}}{\beta_{1} + \beta_{2}}\operatorname{Var}(Z_{2}) \neq 0$, so the IV ratio $\frac{\mathbb{E}[Z_{2}Q]}{\mathbb{E}[Z_{2}P]} = -\beta_{1}$ uniquely identifies the demand slope while leaving the supply slope $\beta_{2}$ unidentified unless a separate demand shifter $Z_{1} \notin \text{supply}$ is available (Wright (1928, Appendix B)).

**Note.** Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 252-254; manuscript p. 337.

**Note (references).** (1) Wright, Philip G. (1928): *The Tariff on Animal and Vegetable Oils*, MacMillan.

---

### Example (12.5 instrument for choice variable as regressor)

**Depends on:** Definition 12.1, Example (12.3 choice variables as regressors)

**Statement.**
**Choice Variable as Regressor.** An ideal instrument affects the choice of the regressor (education) but does not directly influence the dependent variable (wages) except through the indirect effect on the regressor. We will discuss an example in the next section.

**Note.** Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 256-256; manuscript p. 337.

---

### Example (Section 12.6 College Proximity)

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order)

**Statement.**
In a influential paper David Card (1995) suggested if a potential student lives close to a college this reduces the cost of attendence and thereby raises the likelihood that the student will attend college. However, college proximity does not directly affect a student's skills or abilities so should not have a direct effect on his or her market wage. These considerations suggest that college proximity can be used as an instrument for education in a wage regression. We use the simplest model reported in Card's paper to illustrate the concepts of instrumental variables throughout the chapter.

Card used data from the National Longitudinal Survey of Young Men (NLSYM) for 1976. A baseline least squares wage regression for his data set is reported in the first column of Table 12.1. The dependent variable is the log of weekly earnings. The regressors are *education* (years of schooling), *experience* (years of work experience, calculated as *age* (years) less *education+6*), *experience*${}^{2}$/100, *Black*, *south* (an indicator for residence in the southern region of the U.S.), and *urban* (an indicator for residence in a standard metropolitan statistical area). We drop observations for which *wage* is missing. The remaining sample has 3,010 observations. His data is the file `Card1995` on the textbook website.

The point estimate obtained by least squares suggests an 7\% increase in earnings for each year of education.

Table 12.1: Instrumental Variable Wage Regressions
|  | OLS | IV(a) | IV(b) | 2SLS(a) | 2SLS(b) | LIML |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| education | 0.074 <br> (0.004) | 0.132 <br> (0.049) | 0.133 <br> (0.051) | 0.161 <br> (0.040) | 0.160 <br> (0.041) | 0.164 <br> (0.042) |
| experience | 0.084 <br> (0.007) | 0.107 <br> (0.021) | 0.056 <br> (0.026) | 0.119 <br> (0.018) | 0.047 <br> (0.025) | 0.120 <br> (0.019) |
| experience ${ }^{2} / 100$ | -0.224 <br> (0.032) | -0.228 <br> (0.035) | -0.080 <br> (0.133) | -0.231 <br> (0.037) | -0.032 <br> (0.127) | -0.231 <br> (0.037) |
| Black | -0.190 <br> (0.017) | -0.131 <br> (0.051) | -0.103 <br> (0.075) | -0.102 <br> (0.044) | -0.064 <br> (0.061) | -0.099 <br> (0.045) |
| south | -0.125 <br> (0.015) | -0.105 <br> (0.023) | -0.098 <br> (0.0284) | -0.095 <br> (0.022) | -0.086 <br> (0.026) | -0.094 <br> (0.022) |
| urban | 0.161 <br> (0.015) | 0.131 <br> (0.030) | 0.108 <br> (0.049) | 0.116 <br> (0.026) | 0.083 <br> (0.041) | 0.115 <br> (0.027) |
| Sargan |  |  |  | 0.82 | 0.52 | 0.82 |
| p-value |  |  |  | 0.37 | 0.47 | 0.37 |


Notes:

1. IV(a) uses *college* as an instrument for *education*.
2. IV(b) uses *college*, *age*, and *age*${}^{2}$/100 as instruments for *education*, *experience*, and *experience*${}^{2}$/100.
3. 2SLS(a) uses *public* and *private* as instruments for *education*.
4. 2SLS(b) uses *public*, *private*, *age*, and *age*${}^{2}$ as instruments for *education*, *experience*, and *experience*${}^{2}$/100.
5. LIML uses *public* and *private* as instruments for *education*.

As discussed in the previous sections it is reasonable to view years of education as a choice made by an individual and thus is likely endogenous for the structural return to education. This means that least squares is an estimate of a linear projection but is inconsistent for coefficient of a structural equation representing the causal impact of years of education on expected wages. Labor economics predicts that ability, education, and wages will be positively correlated. This suggests that the population projection coefficient estimated by least squares will be higher than the structural parameter (and hence upwards biased). However, the sign of the bias is uncertain because there are multiple regressors and there are other potential sources of endogeneity.

To instrument for the endogeneity of education, Card suggested that a reasonable instrument is a dummy variable indicating if the individual grew up near a college. We will consider three measures:

| *college* | Grew up in same county as a 4-year college |
| :--- | :--- |
| *public* | Grew up in same county as a 4-year public college |
| *private* | Grew up in same county as a 4-year private college. |

**Note (addendum).** Mathematical completion: Three econometric mechanisms explain why OLS ($\widehat{\beta}_{\mathrm{ols}} = 0.074$) lies *below* the IV/2SLS/LIML estimates ($0.132$–$0.164$) in `Table 12.1` despite classical upward ability-bias intuition (`Card (1995, Section IV)`): (1) classical reporting error in schooling $S = S^{*} + u$ attenuates OLS downward (`Example (12.3 measurement error in the regressor)`); (2) in a multivariate regression controlling for Mincer potential experience $\mathit{exp} = \mathit{age} - \mathit{edu} - 6$ and $\mathit{exp}^{2}/100$, endogeneity of $\mathit{edu}$ enters all three schooling/experience variables simultaneously (`Definition (12.4 exogenous regressor and partitioned structural equation)`); and (3) under heterogeneous individual returns $\beta_{i}$ (`Result (12.34 Wald identification of LATE)`), proximity-induced compliers—students from lower-income or liquidity-constrained households whose college attendance hinges on local availability—may have higher marginal returns to schooling than the population OLS variance-weighted average.

**Note.** Introduces David Card's (1995) NLSYM return-to-schooling dataset, college-proximity instruments, and Table 12.1 comparing OLS, IV, 2SLS, and LIML wage regressions. Section 12.6 Example: College Proximity. Source passage: Ch_12/Ch_12.md, lines 260-294; manuscript p. 337-338.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

### Example (12.9 Card college proximity IV and reduced form estimates)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators)

**Statement.**
To illustrate IV regression we estimate the reduced form equations, treating education as endogenous and using college as an instrumental variable. The reduced form equations for $\log$ (wage) and education are reported in the first and second columns of Table 12.2.

Table 12.2: Reduced Form Regressions
|  | log(wage) | education | education | experience | experience ${ }^{2}$ / 100 | education |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| experience | 0.053 <br> (0.007) | -0.410 <br> (0.032) |  |  |  | -0.413 <br> (0.032) |
| experience ${ }^{2}$ /100 | -0.219 <br> (0.033) | 0.073 <br> (0.170) |  |  |  | 0.093 <br> (0.171) |
| black | -0.264 <br> (0.018) | -1.006 <br> (0.088) | -1.468 <br> (0.115) | 1.468 <br> (0.115) | 0.282 <br> (0.026) | -1.006 <br> (0.088) |
| south | -0.143 <br> (0.017) | -0.291 <br> (0.078) | -0.460 <br> (0.103) | 0.460 <br> (0.103) | 0.112 <br> (0.022) | -0.267 <br> (0.079) |
| urban | 0.185 <br> (0.017) | 0.404 <br> (0.085) | 0.835 <br> (0.112) | -0.835 <br> (0.112) | -0.176 <br> (0.025) | 0.400 <br> (0.085) |
| college | 0.045 <br> (0.016) | 0.337 <br> (0.081) | 0.347 <br> (0.109) | -0.347 <br> (0.109) | -0.073 <br> (0.023) |  |
| public |  |  |  |  |  | 0.430 <br> (0.086) |
| private |  |  |  |  |  | 0.123 <br> (0.101) |
| age |  |  | 1.061 <br> (0.296) | -0.061 <br> (0.296) | -0.555 <br> (0.065) |  |
| $\mathrm{age}^{2} / 100$ |  |  | -1.876 <br> (0.516) | 1.876 <br> (0.516) | 1.313 <br> (0.116) |  |
| $F$ |  | 17.51 | 8.22 | 1581 | 1112 | 13.87 |


Of particular interest is the equation for the endogenous regressor education, and the coefficients for the excluded instruments - in this case college. The estimated coefficient equals 0.337 with a small standard error. This implies that growing up near a 4-year college increases average educational attainment by 0.3 years. This seems to be a reasonable magnitude.

Since the structural equation is just-identified with one right-hand-side endogenous variable the ILS/IV estimate for the education coefficient is the ratio of the coefficient estimates for the instrument college in the two equations, e.g. $0.045 / 0.337=0.13$, implying a $13 \%$ return to each year of education. This is substantially greater than the 7\% least squares estimate from the first column of Table 12.1. The IV estimates of the full equation are reported in the second column of Table 12.1. One first reaction is surprise that the IV estimate is larger than the OLS estimate. The endogeneity of educational choice should lead to upward bias in the OLS estimator, which predicts that the IV estimate should have been smaller than the OLS estimator. An alternative explanation may be needed. One possibility is heterogeneous education effects (when the education coefficient $\beta$ is heterogenous across individuals). In Section 12.34 we show that in this context the IV estimator picks up this treatment effect for a subset of the population, and this may explain why IV estimation results in a larger estimated coefficient.

Card (1995) also points out that if education is endogenous then so is our measure of experience as it is calculated by subtracting education from age. He suggests that we can use the variables age and age ${ }^{2}$ as instruments for experience and experience ${ }^{2}$. The age variables are exogenous (not choice variables) yet highly correlated with experience and experience ${ }^{2}$. Notice that this approach treats experience ${ }^{2}$ as a variable separate from experience. Indeed, this is the correct approach.

Following this recommendation we now have three endogenous regressors and three instruments. We present the three reduced form equations for the three endogenous regressors in the third through
fifth columns of Table 12.2. It is interesting to compare the equations for education and experience. The two sets of coefficients are simply the sign change of the other with the exception of the coefficient on age. Indeed this must be the case because the three variables are linearly related. Does this cause a problem for 2SLS? Fortunately, no. The fact that the coefficient on age is not simply a sign change means that the equations are not linearly singular. Hence Assumption (12.22) is not violated.

The IV estimates using the three instruments *college*, *age*, and *age*${}^{2}$ for the endogenous regressors *education*, *experience*, and *experience*${}^{2}$ is presented in the third column of Table 12.1. The estimate of the returns to schooling is not affected by this change in the instrument set, but the estimated return to experience profile flattens (the quadratic effect diminishes).

The IV estimator may be calculated in Stata using the `ivregress 2sls` command.

**Referenced equations:**

$$
\operatorname{rank}(\bar{\Gamma})=k . \tag{12.22}
$$

**Note (addendum).** Mathematical completion: Two exact linear-algebraic identities verify the numerical patterns in `Table 12.2`: (1) *Partitioned ILS/IV ratio in IV(a)*: By the FWL subvector formula (12.32) (`Result (12.8 rank condition and identification of structural parameters from reduced form)`), when $k_{2} = \ell_{2} = 1$, $\widehat{\beta}_{\mathrm{iv},\mathit{edu}} = \widehat{\Gamma}_{22}^{-1}\widehat{\lambda}_{2} = \widehat{\lambda}_{\mathit{college}}/\widehat{\Gamma}_{\mathit{edu},\mathit{college}}$; using the unrounded `Card1995` estimates ($\widehat{\lambda}_{\mathit{college}} \approx 0.04463$, $\widehat{\Gamma}_{\mathit{edu},\mathit{college}} \approx 0.3373$) gives $0.04463/0.3373 \approx 0.1323$, matching `Table 12.1` Column 2 ($0.132$, whereas dividing the 3-decimal rounded entries $0.045/0.337$ gives $0.1335$). (2) *Exact sign-reversal and full rank in Columns 3–4 (IV(b))*: Because potential experience is constructed deterministically as $\mathit{exp}_{i} = \mathit{age}_{i} - \mathit{edu}_{i} - 6$ and the 7-variable instrument vector $Z = (1, \mathit{black}, \mathit{south}, \mathit{urban}, \mathit{college}, \mathit{age}, \mathit{age}^{2}/100)^{\prime}$ includes both $1$ and $\mathit{age}$ in $\operatorname{col}(\boldsymbol{Z})$, linearity of OLS projection $\widehat{\Gamma} = (\boldsymbol{Z}^{\prime}\boldsymbol{Z})^{-1}\boldsymbol{Z}^{\prime}\boldsymbol{Y}_{2}$ forces $\widehat{\Gamma}_{\mathit{exp}} = e_{\mathit{age}} - \widehat{\Gamma}_{\mathit{edu}} - 6e_{1}$ *identically* in every sample! This explains why every non-constant, non-age slope in Column 4 equals the exact negative of Column 3 ($1.468 = -(-1.468)$, $-0.347 = -0.347$, $1.876 = -(-1.876)$) while the `age` coefficient satisfies $-0.061 = 1 - 1.061$! Crucially, because `age` belongs to the *excluded* instrument block $Z_{2} = (\mathit{college}, \mathit{age}, \mathit{age}^{2}/100)^{\prime}$ rather than $Z_{1}$, the $3 \times 3$ submatrix $\widehat{\Gamma}_{22}$ satisfies $\widehat{\Gamma}_{22,\mathit{edu}} + \widehat{\Gamma}_{22,\mathit{exp}} = (0, 1, 0)^{\prime} \neq 0$, so $\det(\widehat{\Gamma}_{22}) \neq 0$ and $\operatorname{rank}(\widehat{\bar{\Gamma}}) = 6$ in (12.22) holds without singularity (note that in Stata `Section 12.42`, the `perfect` option is required on `ivregress 2sls` because $\mathit{edu} + \mathit{exp} - \mathit{age} + 6 \equiv 0$ creates an exact linear combination between endogenous regressors and excluded instruments, which Stata flags by default even though $\operatorname{rank}(\boldsymbol{Z}^{\prime}\boldsymbol{X}) = k$ holds!).

**Note.** Reports Table 12.2 reduced-form regressions for Card (1995), illustrates ILS/IV division $0.045/0.337 = 0.132$, and verifies the exact linear dependency between education and experience reduced forms when age is used as an instrument. Section 12.9 Instrumental Variables Estimator. Source passage: Ch_12/Ch_12.md, lines 504-533; manuscript p. 341-343.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

### Example (12.11 Card college proximity Wald estimate)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.11 Wald estimator)

**Statement.**
We can illustrate using the Card proximity example. If we estimate a simple IV model with no covariates we obtain the estimate $\widehat{\beta}_{\mathrm{iv}}=0.19$. If we estimate the group-mean of log wages and education based on the instrument college we find

|  | near college | not near college | difference |
| :--- | :--- | :--- | :--- |
| log(wage) | 6.311 | 6.156 | 0.155 |
| education | 13.527 | 12.698 | 0.829 |
| ratio |  |  | 0.19 |

Based on these estimates the Wald estimator of the slope coefficient is $(6.311-6.156) /(13.527-12.698)=$ $0.155 / 0.829=0.19$, the same as the IV estimator.

**Note (addendum).** Mathematical completion: Numerically, $(6.311 - 6.156)/(13.527 - 12.698) = 0.155/0.829 \approx 0.18697$, which rounds to $0.19$ and coincides identically with bivariate IV using $(1, \mathit{college})^{\prime}$ (`Definition (12.11 Wald estimator)`). Notice why this unadjusted Wald estimate ($0.19$) exceeds the covariate-adjusted IV(a) estimate ($0.132$ in `Table 12.1`): in `Table 12.2`, growing up near a 4-year college covaries strongly with urban residence and non-southern residence, both of which directly enter the structural wage equation in `Table 12.1` ($\widehat{\beta}_{\mathit{urban}} = 0.131$, $\widehat{\beta}_{\mathit{south}} = -0.105$); omitting these included exogenous controls leaves regional wage differentials inside $e$ and violates $\operatorname{Cov}(\mathit{college}, e) = 0$.

**Note.** Section 12.11 Wald Estimator. Source passage: Ch_12/Ch_12.md, lines 633-641; manuscript p. 344-345.

---

### Example (12.12 Card college proximity 2SLS estimates)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.12 two-stage least squares estimator)

**Statement.**
Returning to Card's college proximity example suppose that we treat experience as exogeneous but that instead of using the single instrument college (grew up near a 4-year college) we use the two instruments (public, private) (grew up near a public/private 4-year college, respectively). In this case we have one endogenous variable (education) and two instruments (public, private). The estimated reduced form equation for education is presented in the sixth column of Table 12.2. In this specification the coefficient on public - growing up near a public 4-year college - is somewhat larger than that found for the variable college in the previous specification (column 2). Furthermore, the coefficient on private - growing up near a private 4-year college - is much smaller. This indicates that the key impact of proximity on education is via public colleges rather than private colleges.

The 2SLS estimates obtained using these two instruments are presented in the fourth column of Table 12.1. The coefficient on education increases to 0.161, indicating a 16\% return to a year of education. This is roughly twice as large as the estimate obtained by least squares in the first column.

Additionally, if we follow Card and treat experience as endogenous and use age as an instrument we now have three endogenous variables (education, experience, experience ${ }^{2}$ /100) and four instruments (public, private, age, age ${ }^{2}$ ). We present the 2SLS estimates using this specification in the fifth column of Table 12.1. The estimate of the return to education remains 16\% and the return to experience flattens.

You might wonder if we could use all three instruments - college, public, and private. The answer is no. This is because $\mathit{college}=\mathit{public}+\mathit{private}$ so the three variables are colinear. Since the instruments are linearly related the three together would violate the full-rank condition (12.6).

The 2SLS estimator may be calculated in Stata using the `ivregress 2sls` command.

**Referenced equations:**

$$
\begin{aligned}
\mathbb{E}\left[Z Z^{\prime}\right] & >0  \tag{12.6}
\end{aligned}
$$

**Note (addendum).** Mathematical completion: Two exact algebraic facts illuminate 2SLS(a) in `Table 12.1`: (1) *Collinearity of $(\mathit{college}, \mathit{public}, \mathit{private})$*: In `Card1995`, `nearc4a` (`public`) and `nearc4b` (`private`) partition `nearc4` (`college`) into mutually exclusive indicators ($\mathit{college}_{i} = \mathit{public}_{i} + \mathit{private}_{i}$ for all $i$), so $c^{\prime}Z_{i} = 0$ identically for $c = (0_{k_{1}}^{\prime}, 1, -1, -1)^{\prime} \neq 0$, giving $c^{\prime}\mathbb{E}[ZZ^{\prime}]c = 0$ and violating (12.6). (2) *Linear-combination representation of overidentified 2SLS*: For a single endogenous regressor ($k_{2} = 1$) after partialling out $Z_{1}$ via $\widetilde{\boldsymbol{Z}}_{2} = \boldsymbol{M}_{1}\boldsymbol{Z}_{2} = [\widetilde{\boldsymbol{z}}_{\mathit{pub}}, \widetilde{\boldsymbol{z}}_{\mathit{priv}}]$, the 2SLS slope (12.32) equals an affine combination of the two single-instrument IV slopes $\widehat{\beta}_{\mathrm{iv},\mathit{pub}} = (\widetilde{\boldsymbol{z}}_{\mathit{pub}}^{\prime}\boldsymbol{Y}_{1})/(\widetilde{\boldsymbol{z}}_{\mathit{pub}}^{\prime}\boldsymbol{Y}_{2}) \approx 0.16$ and $\widehat{\beta}_{\mathrm{iv},\mathit{priv}} = (\widetilde{\boldsymbol{z}}_{\mathit{priv}}^{\prime}\boldsymbol{Y}_{1})/(\widetilde{\boldsymbol{z}}_{\mathit{priv}}^{\prime}\boldsymbol{Y}_{2}) \approx 0.27$ (`Example (12.31 Card public versus private single-instrument IV comparison)`), namely $\widehat{\beta}_{2\mathrm{sls},\mathit{edu}} = \frac{\widehat{\gamma}_{\mathit{pub}}(\widetilde{\boldsymbol{z}}_{\mathit{pub}}^{\prime}\boldsymbol{Y}_{1}) + \widehat{\gamma}_{\mathit{priv}}(\widetilde{\boldsymbol{z}}_{\mathit{priv}}^{\prime}\boldsymbol{Y}_{1})}{\widehat{\gamma}_{\mathit{pub}}(\widetilde{\boldsymbol{z}}_{\mathit{pub}}^{\prime}\boldsymbol{Y}_{2}) + \widehat{\gamma}_{\mathit{priv}}(\widetilde{\boldsymbol{z}}_{\mathit{priv}}^{\prime}\boldsymbol{Y}_{2})} = w_{\mathit{pub}}\widehat{\beta}_{\mathrm{iv},\mathit{pub}} + w_{\mathit{priv}}\widehat{\beta}_{\mathrm{iv},\mathit{priv}}$ with $w_{\mathit{pub}} + w_{\mathit{priv}} = 1$. Because `public` has a much stronger first stage ($\widehat{\gamma}_{\mathit{pub}} = 0.430$, $t = 5.0$) than `private` ($\widehat{\gamma}_{\mathit{priv}} = 0.123$, $t = 1.2$ in `Table 12.2` Column 6), $w_{\mathit{pub}}$ is close to $1$, placing $\widehat{\beta}_{2\mathrm{sls},\mathit{edu}} = 0.161$ right next to $\widehat{\beta}_{\mathrm{iv},\mathit{pub}} = 0.16$.

**Note.** Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 773-781; manuscript p. 347.

---

### Example (12.13 Card college proximity LIML estimates)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.13 limited information maximum likelihood estimator)

**Statement.**
Returning to the Card college proximity example we now present the LIML estimates of the equation with the two instruments (public, private). They are reported in the final column of Table 12.1. They are quite similar to the 2SLS estimates.

The LIML estimator may be calculated in Stata using the `ivregress liml` command.

**Note (addendum).** Mathematical completion: Quantitatively, the close agreement between 2SLS(a) ($\widehat{\beta}_{2\mathrm{sls},\mathit{edu}} = 0.161$, s.e. $0.040$) and LIML ($\widehat{\beta}_{\mathrm{liml},\mathit{edu}} = 0.164$, s.e. $0.042$) in `Table 12.1` reflects both strong identification ($\mathrm{F} = 13.87$, single overidentifying restriction $\ell - k = 1$) and tiny eigenvalue excess $\widehat{\mu} = \widehat{\kappa} - 1$: from `Table 12.1`, the Anderson–Rubin / Sargan statistic is $n\widehat{\mu} \approx 0.82$ on $n = 3{,}010$ observations, so $\widehat{\kappa} \approx 1 + 0.82/3010 \approx 1.00027$, making the k-class shift $-\widehat{\mu}\boldsymbol{M}_{\boldsymbol{Z}}$ in `Result (12.19 asymptotic equivalence of LIML and 2SLS)` negligible.

**Note.** Section 12.13 Limited Information Maximum Likelihood. Source passage: Ch_12/Ch_12.md, lines 905-907; manuscript p. 349.

---

### Example (12.20 Card return to experience delta method estimates)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.5

**Statement.**
For example, let's take the parameter estimates from the fifth column of Table 12.1, which are the 2SLS estimates with three endogenous regressors and four excluded instruments. Suppose we are interested in the return to experience, which depends on the level of experience. The estimated return at experience $=10$ is $0.047-0.032 \times 2 \times 10 / 100=0.041$ and its standard error is 0.003. This implies a 4\% increase in wages per year of experience and is precisely estimated. Or suppose we are interested in the level of experience at which the function maximizes. The estimate is $50 \times 0.047 / 0.032=73$. This has a standard error of 249 . The large standard error implies that the estimate (73 years of experience) is without precision and is thus uninformative.

**Note (addendum).** Mathematical completion: Writing the quadratic log-wage profile in experience as $m(x; \beta) := \beta_{\mathrm{exp}}x + \beta_{\mathrm{exp}^{2}}(x^{2}/100)$ with 2SLS(b) point estimates $(\widehat{\beta}_{\mathrm{exp}}, \widehat{\beta}_{\mathrm{exp}^{2}}) = (0.047, -0.032)$ from `Table 12.1` Column 5, both delta-method calculations (`Theorem 12.5`) follow explicitly: (1) The marginal return at $x = 10$ is the *linear* functional $r_{1}(\beta) = \frac{\partial m}{\partial x}(10; \beta) = \beta_{\mathrm{exp}} + 0.2\beta_{\mathrm{exp}^{2}} = 0.047 + 0.2(-0.032) = 0.0406 \approx 0.041$, whose constant gradient $(1, 0.2)^{\prime}$ exploits strong negative covariance between $\widehat{\beta}_{\mathrm{exp}}$ and $\widehat{\beta}_{\mathrm{exp}^{2}}$ to achieve a tight standard error of $0.003$ even though the individual standard errors are $0.025$ and $0.127$! (2) Assuming strict concavity $\beta_{\mathrm{exp}^{2}} < 0$, the maximizing experience level solves $\beta_{\mathrm{exp}} + \frac{2}{100}\beta_{\mathrm{exp}^{2}}x^{*} = 0$, giving the nonlinear ratio $r_{2}(\beta) = -\frac{50\beta_{\mathrm{exp}}}{\beta_{\mathrm{exp}^{2}}}$, estimated at $-50(0.047)/(-0.032) = 73.4375 \approx 73$. Its Jacobian with respect to $(\beta_{\mathrm{exp}}, \beta_{\mathrm{exp}^{2}})$ is $\big(-\frac{50}{\beta_{\mathrm{exp}^{2}}}, \frac{50\beta_{\mathrm{exp}}}{\beta_{\mathrm{exp}^{2}}^{2}}\big)^{\prime} \approx (1562.5, 2294.9)^{\prime}$ at the point estimates; because $\widehat{\beta}_{\mathrm{exp}^{2}} = -0.032$ is within $0.25$ standard errors of $0$ (near violation of the open-domain condition $\beta_{\mathrm{exp}^{2}} \neq 0$ in `Assumption 7.3`), dividing by $\widehat{\beta}_{\mathrm{exp}^{2}}^{2} \approx 0.00102$ inflates the delta-method standard error to $249$ (where weak-denominator ratio inference via Fieller (1954, Section 3) produces an unbounded confidence region).

**Note.** Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1315-1315; manuscript p. 358.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)

---

### Example (12.21 Card joint Wald test for experience effects)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.6

**Statement.**
To illustrate, once again let's take the parameter estimates from the fifth column of Table 12.1 and again consider the return to experience which is determined by the coefficients on experience and experience ${ }^{2}$ / 100. Neither coefficient is statisticially significant at the 5\% level and it is unclear if the overall effect is statistically significant. We can assess this by testing the joint hypothesis that both coefficients are zero. The Wald statistic for this hypothesis is $W=244$ which is highly significant with an asymptotic p-value of 0.0000. Thus by examining the joint test in contrast to the individual tests is quite clear that experience has a non-zero effect.

**Note (addendum).** Mathematical completion: In `Table 12.1` Column 5, the individual $t$-ratios on `experience` ($0.047/0.025 = 1.88$) and `experience^2/100` ($-0.032/0.127 = -0.25$) both fail 5% significance ($|t| < 1.96$), yet the 2-d.f. joint Wald statistic (`Theorem 12.6`) is $W = 244$ ($\chi_{2}^{2}$ $p$-value $= e^{-244/2} \approx 10^{-53}$)! Geometrically, because the first-stage predictions of $\mathit{exp}$ and $\mathit{exp}^{2}/100$ from $(\mathit{age}, \mathit{age}^{2}/100)$ are strongly positively correlated over the young-men age range in NLSYM, the $2 \times 2$ submatrix $[\widehat{\boldsymbol{V}}_{\beta}]_{(\mathrm{exp}, \mathrm{exp}^{2})}$ has strong *negative* off-diagonal correlation: its confidence ellipse is a narrow diagonal sliver that crosses both coordinate axes (explaining the wide marginal standard errors) while lying far from the origin $(0, 0)$ (consistent with `Example (12.20 Card return to experience delta method estimates)`, where $\widehat{\beta}_{\mathrm{exp}} + 0.2\widehat{\beta}_{\mathrm{exp}^{2}} = 0.041$ has $t = 0.041/0.003 \approx 13.7$, so $W \ge 13.7^{2} \approx 187$ by Cauchy–Schwarz!).

**Note.** Section 12.21 Hypothesis Tests. Source passage: Ch_12/Ch_12.md, lines 1331-1331; manuscript p. 359.

---

### Example (12.24 Card Black men subsample bootstrap standard error instability)

**Depends on:** Example (Section 12.6 College Proximity), Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)

**Statement.**
To illustrate let us return to the basic Card IV wage regression from column 2 of Table 12.1 which uses college as an instrument for education. We estimate this equation for the subsample of Black men which has $n=703$ observations, and focus on the coefficient for the return to education. The coefficient estimate is reported in Table 12.3, along with asymptotic, jackknife, and two bootstrap standard errors each calculated with 10,000 bootstrap replications.

Table 12.3: Instrumental Variable Return to Education for Black Men
| Estimate | 0.11 |
| :--- | :--- |
| Asymptotic s.e. | (0.11) |
| Jackknife s.e. | (0.11) |
| Bootstrap s.e. (standard) | (1.42) |
| Bootstrap s.e. (repeat) | (4.79) |


The bootstrap standard errors are an order of magnitude larger than the asymptotic standard errors, and vary substantially across the bootstrap runs despite using 10,000 bootstrap replications. This indicates moment failure and unreliability of the bootstrap standard errors.

**Note (addendum).** Mathematical completion: On the $n = 703$ Black men subsample, the model is just-identified ($\ell_{2} = k_{2} = 1$, so $\ell_{2} - k_{2} = 0 < 2$), where `Theorem 12.7` (Kinal (1980, Theorem 1)) shows that under Gaussianity $\widehat{\beta}_{\mathrm{iv}}$ has *neither* a finite variance *nor* even a finite mean! Moreover, because the subsample first stage is substantially weaker than in the full sample, a non-trivial fraction of the $B = 10{,}000$ bootstrap draws produce near-zero partialled-out sample covariances $\widetilde{\boldsymbol{z}}_{2}^{*\prime}\boldsymbol{x}_{2}^{*} \approx 0$ and gigantic outlier draws $\widehat{\beta}_{\mathrm{iv}}^{*(b)}$ (`Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)`). Because the squared Cauchy-like bootstrap draws follow an infinite-mean Pareto($1/2$)-type tail, Khinchin's WLLN (`Theorem 6.1`) fails for $B^{-1}\sum_{b=1}^{B}(\widehat{\beta}_{\mathrm{iv}}^{*(b)} - \bar{\beta}_{\mathrm{iv}}^{*})^{2}$ as $B \to \infty$, explaining why two independent $10{,}000$-draw runs yield wildly discrepant bootstrap standard errors ($1.42$ versus $4.79$) compared to the analytical ($0.11$) and delete-1 jackknife ($0.11$) standard errors.

**Note.** Reports Table 12.3 showing severe instability of 10,000-replication bootstrap standard errors (1.42 and 4.79 versus 0.11 asymptotic s.e.) for just-identified IV on the $n = 703$ Black men subsample. Section 12.24 The Peril of Bootstrap 2SLS Standard Errors. Source passage: Ch_12/Ch_12.md, lines 1513-1524; manuscript p. 363.

**Note (references).** (1) Kinal, Terrence W. (1980): “The existence of moments of k-class estimators,” *Econometrica*, 48, 241-249. · [DOI 10.2307/1912027](https://doi.org/10.2307/1912027)

---

### Example (12.26 Barro inflation expectations and expectation errors)

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator)

**Statement.**
The examples which motivated Pagan (1984) and Murphy and Topel (1985) emerged from the macroeconomics literature, in particular the work of Barro (1977) which examined the impact of inflation expectations and expectation errors on economic output. Let $\pi$ denote realized inflation and $Z$ be variables available to economic agents. A model of inflation expectations sets $W=\mathbb{E}[\pi \mid Z]=\gamma^{\prime} Z$ and a model of expectation error sets $W=\pi-\mathbb{E}[\pi \mid Z]=\pi-\gamma^{\prime} Z$. Since expectations and errors are not observed they are replaced in applications with the fitted values $\widehat{W}_{i}=\widehat{\gamma}^{\prime} Z_{i}$ and residuals $\widehat{W}_{i}=\pi_{i}-\widehat{\gamma}^{\prime} Z_{i}$ where $\widehat{\gamma}$ is the coefficient from a regression of $\pi$ on $Z$.

**Note (addendum).** Mathematical completion: Mapping Barro's (1977) two specifications onto Sections 12.26–12.27 highlights a sharp contrast first proved by Pagan (1984, Theorems 3 and 7): (1) In the *anticipated-inflation* specification $Y_{i} = (\gamma^{\prime}Z_{i})\beta + v_{i}$ estimated by regressing $Y_{i}$ on $\widehat{W}_{i} = \widehat{\gamma}^{\prime}Z_{i}$ (`Theorem 12.11`), whenever $\beta \neq 0$ first-stage estimation error $(\gamma - \widehat{\gamma})^{\prime}Z_{i}\beta$ inflates the asymptotic variance so naive second-step OLS standard errors are inconsistent and must be replaced by the 2SLS formula using $\widehat{e}_{i} = Y_{i} - \pi_{i}\widehat{\beta}$. (2) In the pure *unanticipated-inflation* (expectation-error) specification $Y_{i} = (\pi_{i} - \gamma^{\prime}Z_{i})\alpha + \nu_{i}$ with $\mathbb{E}[Z_{i}\nu_{i}] = 0$ and $\mathbb{E}[Z_{i}u_{i}] = 0$ (`Theorem 12.12` with $\beta = 0$), regressing $Y_{i}$ on $\widehat{u}_{i} = \pi_{i} - \widehat{\gamma}^{\prime}Z_{i}$ satisfies $\sqrt{n}(\widehat{\alpha} - \alpha) = (n^{-1}\widehat{\boldsymbol{u}}^{\prime}\widehat{\boldsymbol{u}})^{-1}(n^{-1/2}\boldsymbol{u}^{\prime}\boldsymbol{\nu}) + o_{p}(1)$ because $n^{-1/2}(\widehat{\boldsymbol{u}} - \boldsymbol{u})^{\prime}\boldsymbol{\nu} = -(n^{-1}\boldsymbol{u}^{\prime}\boldsymbol{Z})(n^{-1}\boldsymbol{Z}^{\prime}\boldsymbol{Z})^{-1}(n^{-1/2}\boldsymbol{Z}^{\prime}\boldsymbol{\nu}) = o_{p}(1)\cdot O_{p}(1) = o_{p}(1)$—so unadjusted second-step OLS standard errors on $\widehat{u}_{i}$ *are* asymptotically valid without generated-regressor correction! (When *both* $\widehat{W}_{i}$ and $\widehat{u}_{i}$ enter jointly as in `Definition (12.27 expectation-error generated regressor model and joint OLS estimator)`, $\widehat{\alpha}$ retains its unadjusted variance $\boldsymbol{V}_{\alpha\alpha}$ while $\widehat{\beta}$ requires the composite residual $e_{i} = Y_{i} - \pi_{i}\beta$ whenever $\alpha \neq \beta$.)

**Note.** Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1581-1581; manuscript p. 364.

**Note (references).** (1) Barro, Robert J. (1977): “Unanticipated money growth and unemployment in the United States,” *American Economic Review*, 67, 101-115. · [JSTOR: 1807224](https://www.jstor.org/stable/1807224) (2) Murphy, Kevin M. and Robert H. Topel (1985): “Estimation and inference in two-step econometric models,” *Journal of Business and Economic Statistics*, 3, 370-379. · [DOI 10.1080/07350015.1985.10509471](https://doi.org/10.1080/07350015.1985.10509471) (3) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

---

### Example (12.29 Card control function endogeneity test)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.29 control function Wald and F endogeneity tests), Theorem 12.14

**Statement.**
We illustrate using the Card proximity example using the two instruments public and private. We first estimate the reduced form for education, obtain the residual, and then estimate the control function regression. The residual has a coefficient -0.088 with a standard error of 0.037 and a t-statistic of 2.4. Since the latter exceeds the 5\% critical value (its p-value is 0.017) we reject exogeneity. This means that the 2SLS estimates are statistically different from the least squares estimates of the structural equation and supports our decision to treat education as an endogenous variable. (Alternatively, the $F$ statistic is $2.4^{2}=5.7$ with the same p-value).

**Note (addendum).** Mathematical completion: Checking the arithmetic from (12.63) (`Theorem 12.14`): $\widehat{\alpha} = -0.088$ with robust standard error $0.037$ gives $|t| = 0.088/0.037 \approx 2.378 \approx 2.4$, $W = t^{2} \approx 5.66 \approx 5.7$, and two-sided normal $p$-value $2(1 - \Phi(2.378)) \approx 0.0174 \approx 0.017$. Moreover, the *negative* sign of $\widehat{\alpha} = -0.088 < 0$ is algebraically tied to $\widehat{\beta}_{\mathrm{ols},\mathit{edu}} = 0.074 < \widehat{\beta}_{2\mathrm{sls},\mathit{edu}} = 0.161$ (`Table 12.1`): by the FWL identity in `Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic)`, for $k_{2} = 1$, $\widehat{\beta}_{\mathrm{ols},\mathit{edu}} - \widehat{\beta}_{2\mathrm{sls},\mathit{edu}} = \frac{\widehat{\boldsymbol{u}}_{2}^{\prime}\widehat{\boldsymbol{u}}_{2}}{\boldsymbol{x}_{2}^{\prime}\boldsymbol{M}_{1}\boldsymbol{x}_{2}}\widehat{\alpha}$! Indeed, since $\boldsymbol{x}_{2}^{\prime}\boldsymbol{M}_{1}\boldsymbol{x}_{2} = \boldsymbol{x}_{2}^{\prime}\boldsymbol{P}_{2}\boldsymbol{x}_{2} + \widehat{\boldsymbol{u}}_{2}^{\prime}\widehat{\boldsymbol{u}}_{2}$ where the partial $R^{2}$ of `education` on `(public, private)` is tiny ($1 - \frac{\widehat{\boldsymbol{u}}_{2}^{\prime}\widehat{\boldsymbol{u}}_{2}}{\boldsymbol{x}_{2}^{\prime}\boldsymbol{M}_{1}\boldsymbol{x}_{2}} \approx \frac{2 \times 13.87}{3010} \approx 0.009$), we have $\widehat{\beta}_{\mathrm{ols},\mathit{edu}} - \widehat{\beta}_{2\mathrm{sls},\mathit{edu}} \approx 0.991 \times (-0.088) = -0.087 = 0.074 - 0.161$ to three decimal places! Note also that under heterogeneous returns to schooling (`Section 12.34`), rejecting $\mathbb{H}_{0} : \alpha = 0$ can reflect $\mathrm{LATE} \neq \beta_{\mathrm{ols}}^{*}$ rather than classical omitted-variable correlation in a constant-effect model.

**Note.** Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2086-2086; manuscript p. 374.

---

### Example (12.30 Card subset endogeneity tests)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.30 subset endogeneity Durbin-Wu-Hausman test)

**Statement.**
In Stata, the command `estat endogenous` (adding the variable name to specify which variable to test for exogeneity) after `ivregress` without a robust covariance option reports the $F$ version of this statistic as "Wu-Hausman F". For example, in the Card proximity example using the four instruments *public*, *private*, *age*, and *age*${}^{2}$, if we estimate the equation by 2SLS with a non-robust covariance matrix and then compute the endogeneity test for *education* we find $F=272$ with a p-value of 0.0000, but if we compute the test for *experience* and its square we find $F=2.98$ with a p-value of 0.051. In this model, the assumption of exogeneity with homogenous coefficients is rejected for *education* but the result for *experience* is unclear.

**Note (addendum).** Mathematical completion: Notice why the subset Wu–Hausman $F$ statistic testing exogeneity of `education` alone ($F = 272$, $p = 0.0000$) is vastly larger than the endogeneity test in `Example (12.29 Card control function endogeneity test)` ($F = 5.7$) where `experience` was treated as exogenous: in the four-instrument specification $Z_{2} = (\mathit{public}, \mathit{private}, \mathit{age}, \mathit{age}^{2})^{\prime}$, augmenting the instrument set with `education` under $\mathbb{H}_{0}$ makes both $\mathit{age}$ and $\mathit{education}$ exogenous instruments simultaneously, which determines $\mathit{experience} = \mathit{age} - \mathit{education} - 6$ *without error* in the first stage (`Example (12.9 Card college proximity IV and reduced form estimates)`) and forces `education` to match the much lower OLS-like slope! Also note that Stata's non-robust `estat endogenous` uses the homoskedastic DWH variance difference (`Definition (12.30 subset endogeneity Durbin-Wu-Hausman test)`); with `, r` specified, Stata reports Wooldridge's (1995) heteroskedasticity-robust regression score/Wald test.

**Note.** Section 12.30 Subset Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2185-2185; manuscript p. 376.

**Note (references).** (1) Wooldridge, Jeffrey M. (1995): “Score diagnostics for linear models estimated by two stage least squares,” in *Advances in Econometrics and Quantitative Economics: Essays in Honor of Professor C. R. Rao*, G. S. Maddala, Peter C. B. Phillips, and T. N. Srinivasan (editors), 66-87. Blackwell. · [ISBN 1-55786-382-2](https://openlibrary.org/isbn/1557863822)

---

### Example (12.31 Card public versus private single-instrument IV comparison)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.31 overidentification restriction)

**Statement.**
For example, take the 2SLS estimates in the fourth column of Table 12.1 which use *public* and *private* as instruments for *education*. Suppose we instead estimate by IV using just *public* as an instrument and then repeat using *private*. The IV coefficient for *education* in the first case is 0.16 and in the second case 0.27. These appear to be quite different. However, the second estimate has a large standard error (0.16) so the difference may be sampling variation. An overidentification test addresses this question.

**Note (addendum).** Mathematical completion: When $\ell - k = 1$ with $k_{2} = 1$ and $\ell_{2} = 2$ (`public` and `private`), testing the single overidentifying restriction $\mathbb{E}[Ze] = 0$ (`Theorem 12.16`) is algebraically and asymptotically equivalent (under conditional homoskedasticity and full-rank relevance of each instrument) to a Hausman-type Wald test of equality between the two single-instrument IV limits $\operatorname{plim}\widehat{\beta}_{\mathrm{iv},\mathit{public}} = \operatorname{plim}\widehat{\beta}_{\mathrm{iv},\mathit{private}}$ ($0.16$ versus $0.27$, Newey (1985, Section 3))! Because `private` is a very weak single instrument ($\widehat{\gamma}_{\mathit{private}} = 0.123$, s.e. $0.101$, individual $t = 1.22$ in `Table 12.2` Column 6, explaining the wide IV standard error $0.16$), the difference $0.27 - 0.16 = 0.11$ is well within sampling noise ($S = 0.82$, $p = 0.37$ in `Table 12.1`). Caveat under heterogeneous treatment effects (`Section 12.34`): even if both `public` and `private` are completely valid instruments, they shift distinct complier subpopulations (students induced to attend by a nearby public college versus a nearby private college), so $\operatorname{plim}\widehat{\beta}_{\mathrm{iv},\mathit{public}} \neq \operatorname{plim}\widehat{\beta}_{\mathrm{iv},\mathit{private}}$ can arise purely from LATE heterogeneity across complier groups (Angrist and Imbens (1995, Section 3)).

**Note.** Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2217-2217; manuscript p. 376.

**Note (references).** (1) Angrist, Joshua D. and Guido W. Imbens (1995): “Two-stage least squares estimation of average causal effects in models with variable treatment intensity,” *Journal of the American Statistical Association*, 90, 431-442. · [DOI 10.1080/01621459.1995.10476535](https://doi.org/10.1080/01621459.1995.10476535) (2) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x)

---

### Example (12.31 Card Sargan overidentification tests)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.16

**Statement.**
We illustrate the methods with the Card college proximity example. We have estimated two overidentified models by 2SLS in columns 4 \& 5 of Table 12.1. In each case the number of overidentifying restrictions is 1. We report the Sargan statistic and its asymptotic p-value (calculated using the $\chi_{1}^{2}$ distribution) in the table. Both p-values (0.37 and 0.47) are far from significant indicating that there is no evidence that the models are misspecified.

**Note (addendum).** Mathematical completion: Two methodological observations apply to the Sargan entries in `Table 12.1`: (1) In `Section 12.42`, Columns 4–6 of `Table 12.1` are estimated with heteroskedasticity-robust standard errors (`, r`), whereas the classical Sargan statistic (12.67) requires conditional homoskedasticity $\mathbb{E}[e^{2} \mid Z] = \sigma^{2}$ (`Theorem 12.16`); under conditional heteroskedasticity, valid overidentification testing uses either Hansen's two-step GMM $J$ statistic (`Theorem 13.14`) or the recentered pairs-bootstrap Sargan $p$-value $p^{*}$ (`Procedure (12.33 recentered bootstrap Sargan overidentification test)`). (2) In Column 6 (LIML), the reported overidentification statistic $0.82$ ($p = 0.37$) is the Anderson and Rubin (1950, Theorem 4) likelihood-ratio statistic $n(\widehat{\kappa} - 1)$, which is first-order asymptotically equivalent to Sargan's $S = 0.82$ under homoskedasticity (`Result (12.19 asymptotic equivalence of LIML and 2SLS)`).

**Note.** Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2254-2254; manuscript p. 378.

**Note (references).** (1) Anderson, Theodore W. and Herman Rubin (1950): “The asymptotic properties of estimates of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 21, 570-582. · [DOI 10.1214/aoms/1177729752](https://doi.org/10.1214/aoms/1177729752)

---

### Example (12.32 Card parental education subset overidentification test)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.17

**Statement.**
We illustrate using the Card college proximity example. Our reported 2SLS estimates have $\ell-k=1$ so there is no role for a subset overidentification test. (Recall, the number of overidentifying restrictions must exceed one.) To illustrate we add extra instruments to the estimates in column 5 of Table 12.1 (the 2SLS estimates using *public*, *private*, *age*, and $\mathit{age}^{2}$ as instruments for *education*, *experience*, and $\mathit{experience}^{2} / 100$). We add two instruments: the years of education of the *father* and the *mother* of the worker. These variables had been used in the earlier labor economics literature as instruments but Card did not. (He used them as regression controls in some specifications.) The motivation for using parent's education as instruments is the hypothesis that parental education influences children's educational attainment but does not directly influence their ability. The more modern labor economics literature has disputed this idea, arguing that children are educated in part at home and thus parent's education has a direct impact on the skill attainment of children (and not just an indirect impact via educational attainment). The older view was that parent's education is a valid instrument, the modern view is that it is not valid. We can test this dispute using a overidentification subset test.

We do this by estimating the wage equation by 2SLS using *public*, *private*, *age*, $\mathit{age}^{2}$, *father*, and *mother*, as instruments for *education*, *experience*, and $\mathit{experience}^{2} / 100$). We do not report the parameter estimates here but observe that this model is overidentified with 3 overidentifying restrictions. We calculate the Sargan overidentification statistic. It is 7.9 with an asymptotic p-value (calculated using $\chi_{3}^{2}$ ) of 0.048. This is a mild rejection of the null hypothesis of correct specification. As we argued in the previous section this by itself is not reason to reject the model. Now we consider a subset overidentification test. We are interested in testing the validity of the two instruments *father* and *mother*, not the instruments *public*, *private*, *age*, $\mathit{age}^{2}$. To test the hypothesis that these two instruments are uncorrelated with the structural error we compute the difference in Sargan statistic, $C=7.9-0.5=7.4$, which has a p-value (calculated using $\chi_{2}^{2}$ ) of 0.025. This is marginally statistically significant, meaning that there is evidence that *father* and *mother* are not valid instruments for the wage equation. Since the p-value is not smaller than 1\% it is not overwhelming evidence but it still supports Card's decision to not use parental education as instruments for the wage equation.

**Note (addendum).** Mathematical completion: Verifying the degrees-of-freedom and asymptotic conditions (`Theorem 12.17`): the baseline 2SLS(b) instrument set $Z_{a}$ has $\ell_{2,a} = 4$ excluded instruments (`public`, `private`, `age`, `age^2`) for $k_{2} = 3$ endogenous regressors ($\ell_{a} - k = 1 \ge 1$, full subset rank verified in `Table 12.2` Columns 3–5, baseline Sargan $S_{a} = 0.52$ in `Table 12.1` Column 5 rounded to $0.5$). Adding $Z_{b} = (\mathit{father}, \mathit{mother})^{\prime}$ ($\ell_{b} = 2$) gives $\ell - k = 3$ overidentifying restrictions with $S = 7.9$ ($\mathbb{P}(\chi_{3}^{2} > 7.9) = 0.0481$) and difference-in-Sargan $C = 7.9 - 0.5 = 7.4$ ($\mathbb{P}(\chi_{2}^{2} > 7.4) = 0.0247$). Note that dropping missing parental-education observations in `Card1995` must be held identical across $S$ and $S_{a}$ (and using the common residual variance denominator $\widehat{\sigma}^{2}$, i.e., $C^{*} = N$ in `Theorem 12.17`, guarantees $C^{*} \ge 0$ in finite samples).

**Note.** Section 12.32 Subset OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2333-2335; manuscript p. 380.

---

### Example (12.34 pandemic face-mask mandate compliers and defiers)

**Depends on:** Definition (12.34 potential outcomes and complier types for binary IV)

**Statement.**
As another example, suppose we are interested in the effect of wearing a face mask $X$ on health $Y$ during a virus pandemic. Wearing a face mask is a choice made by the individual so should be viewed as endogenous. For an instrument $Z$ consider a government policy that requires face masks to be worn in public. The "Compliers" are those who wear a face mask if there is a policy but otherwise do not. The "Deniers" are those who do the converse. That is, these individuals would have worn a face mask based on the evidence of a pandemic but rebel against a government policy. Once again, identification requires that there are no Deniers.

**Note (addendum).** Mathematical completion: Note the terminology variant in this passage ('Deniers' twice for the `[X(1) = 0, X(0) = 1]` stratum called 'Defiers' in `Definition (12.34 potential outcomes and complier types for binary IV)`). Beyond monotonicity $\mathbb{P}(X(1) < X(0)) = 0$, infectious-disease policy applications face two additional `Causalean` requirements implicit in `Definition (12.34 potential outcomes and complier types for binary IV)` and `Assumption 12.3`: (1) *SUTVA / no-interference failure under contagion*—other individuals' mask wearing induced by the mandate $Z = 1$ directly reduces a Never-Taker's or Always-Taker's viral exposure, violating $Y_{i}(x, 1) = Y_{i}(x, 0)$ (exclusion fails via general-equilibrium/spillover transmission!); and (2) *Endogenous policy timing*—mandates $Z$ enacted in response to local infection surges violate $U \perp Z$ unless conditioned on baseline epidemic state (`Frölich (2007, Theorem 1)`).

**Note.** Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2454-2454; manuscript p. 383.

**Note (references).** (1) Frölich, M. (2007), "Nonparametric IV estimation of local average treatment effects with covariates", Journal of Econometrics 139(1), 35-75. · [DOI 10.1016/j.jeconom.2006.06.004](https://doi.org/10.1016/j.jeconom.2006.06.004)

---

### Example (12.38 Card weak-instrument F tests and confidence intervals)

**Depends on:** Example (Section 12.6 College Proximity), Procedure (12.38 Stock-Yogo first-stage F test for weak instruments), Procedure (12.38 two-step confidence interval and p-value under a single weak instrument)

**Statement.**
To illustrate the Stock-Yogo and extended procedures let us return to the Card proximity example. Take the IV estimates reported in the second column of Table 12.1 which used *college* proximity as a single instrument. The reduced form estimates for the endogenous variable *education* are reported in the second column of Table 12.2. The excluded instrument *college* has a t-ratio of 4.2 which implies an $F$ statistic of 17.8. The $F$ statistic exceeds the rule-of thumb of 10 so the structural estimates pass the Stock-Yogo threshold. Based on their recommendation this means that we can interpret the estimates conventionally. However, the conventional confidence interval, e.g. for the returns to education $0.132 \pm 0.049 \times 1.96=[0.04,0.23]$, has an asymptotic coverage of 80\% rather than the nominal 95\% rate.

Now consider the extended procedure. Given $\mathrm{F}=17.8$ we calculate the lower bound $\mu_{L}^{2}=6.6$. This implies a critical value of $C=2.7$. Hence an improved confidence interval for the returns to education in this equation is $0.132 \pm 0.049 \times 2.7=[0.01,0.26]$. This is a wider confidence interval but has improved asymptotic coverage of 90\%. The p-value for $\beta_{2}=0$ is $p=0.012$.

Next, take the 2SLS estimates reported in the fourth column of Table 11.1 which use the two instruments *public* and *private*. The reduced form equation is reported in column six of Table 12.2. An $F$ statistic for exclusion of the two instruments is $\mathrm{F}=13.9$ which exceeds the 15\% size threshold for 2SLS and all thresholds for LIML, indicating that the structural estimates pass the Stock-Yogo threshold test and can be interpreted conventionally.

**Note (printed slip).** The third paragraph refers to 'the fourth column of Table 11.1'; read 'Table 12.1'.

**Note (addendum).** Mathematical completion: **Exact numerical verification and corrections for the extended two-step calculations**: Using `Procedure (12.38 two-step confidence interval and p-value under a single weak instrument)` at the reported inputs $\mathrm{F} = 17.8$, $\widehat{\beta}_{2} = 0.132$, and $s(\widehat{\beta}_{2}) = 0.049$ (`Table 12.1` Column 2): (1) Step 1 solving $G(17.8, \mu_{L}^{2}) = 0.95$ yields $\mu_{L}^{2} = 6.6261$ (matching $\mu_{L}^{2} = 6.6$); (2) Step 2 solving $G(\mu_{L}^{2}/4 + c\mu_{L}, \mu_{L}^{2}/4) = 0.95$ yields $c = \big(Q(0.95, 1.6565) - 1.6565\big)/\sqrt{6.6261} = (8.5966 - 1.6565)/2.5741 = 2.6961$ (matching $c = 2.7$, and since $\mu_{L}^{2} = 6.63 \le 63.08$, the lower-tail term in (12.85) vanishes identically); (3) **Confidence-interval arithmetic slip**: $0.132 \pm 0.049 \times 2.7 = [-0.0003, 0.2643]$ (or $[-0.0001, 0.2641]$ at unrounded $c = 2.6961$, rounding to **$[0.00, 0.26]$** rather than the printed $[0.01, 0.26]$!); and (4) **$p$-value discrepancy**: For $\mathbb{H}_{0} : \beta_{2} = 0$, $|T| = 0.132/0.049 = 2.6939$ is virtually *equal* to the 5%-level adjusted critical value $c = 2.6961$, so Step 4 evaluates to $p = 1 - G\big(\frac{6.6261}{4} + 2.6939\sqrt{6.6261}, \frac{6.6261}{4}\big) + 0 = 1 - G(8.5909, 1.6565) = \mathbf{0.0502}$ (right on the $5\%$ boundary, *not* the printed $p = 0.012$; note even the unadjusted normal two-sided $p$-value is $2(1 - \Phi(2.6939)) = 0.0071$). Note also that `Table 12.1` reports heteroskedasticity-robust $s(\widehat{\beta}_{2}) = 0.049$ and `Table 12.2` reports robust $F = 17.51$ (`Montiel Olea and Pflueger (2013, Proposition 1)` effective $F$ for $\ell_{2} = 1$), whereas $\mathrm{F} = 17.8$ and `Table 12.4` are homoskedastic.

**Note.** Section 12.38 Testing for Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 3195-3199; manuscript p. 398-399.

**Note (references).** (1) Montiel Olea, José Luis and Carolin Pflueger (2013): “A robust test for weak instruments,” *Journal of Business and Economic Statistics*, 31, 358-369. · [DOI 10.1080/00401706.2013.806694](https://doi.org/10.1080/00401706.2013.806694)

---

### Example (Section 12.40 Acemoglu Johnson and Robinson 2001)

**Depends on:** Definition 12.1, Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.12 two-stage least squares estimator), Theorem 12.14, Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Statement.**
One particularly well-cited instrumental variable regression is in Acemoglu, Johnson, and Robinson (2001) with additional details published in (2012). They are interested in the effect of political institutions on economic performance. The theory is that good institutions (rule-of-law, property rights) should result in a country having higher long-term economic output than if the same country had poor institutions. To investigate this question they focus on a sample of 64 former European colonies. Their data is in the file `AJR2001` on the textbook website.

The authors' premise is that modern political institutions have been influenced by colonization. In particular they argue that colonizing countries tended to set up colonies as either an "extractive state" or as a "migrant colony". An extractive state was used by the colonizer to extract resources for the colonizing country but was not largely settled by the European colonists. In this case the colonists had no incentive to set up good political institutions. In contrast, if a colony was set up as a "migrant colony" then large numbers of European settlers migrated to the colony to live. These settlers desired institutions similar to those in their home country and hence had an incentive to set up good political institutions. The nature of institutions is quite persistent over time so these $19^{th}$-century foundations affect the nature of modern institutions. The authors conclude that the $19^{th}$-century nature of the colony is predictive of the nature of modern institutions and hence modern economic growth.

To start the investigation they report an OLS regression of log GDP per capita in 1995 on a measure of political institutions they call *risk* which is a measure of legal protection against expropriation. This variable ranges from 0 to 10, with 0 the lowest protection against appropriation and 10 the highest. For each country the authors take the average value of the index over 1985 to 1995 (the mean is 6.5 with a standard deviation of 1.5). Their reported OLS estimates (intercept omitted) are

$$
\widehat{\log (\mathit{GDP\ per\ Capita})}=\underset{(0.06)}{0.52} \ \mathit{risk} . \tag{12.86}
$$

These estimates imply a 52\% difference in GDP between countries with a 1-unit difference in *risk*.

The authors argue that the *risk* is endogenous since economic output influences political institutions and because the variable *risk* is undoubtedly measured with error. These issues induce least-square bias in different directions and thus the overall bias effect is unclear.

To correct for endogeneity bias the authors argue the need for an instrumental variable which does not directly affect economic performance yet is associated with political institutions. Their innovative suggestion was to use the mortality rate which faced potential European settlers in the $19^{th}$ century. Colonies with high expected mortality were less attractive to European settlers resulting in lower levels of European migrants. As a consequence the authors expect such colonies to be more likely structured as an extractive state rather than a migrant colony. To measure the expected mortality rate the authors use estimates provided by historical research of the annualized deaths per 1000 soldiers, labeled *mortality*. (They used military mortality rates as the military maintained high-quality records.) The first-stage regression is

$$
\mathit{risk}=\underset{(0.13)}{-0.61} \ \log (\mathit{mortality})+\widehat{u} . \tag{12.87}
$$

These estimates confirm that $19^{th}$-century high mortality rates are associated with lower quality modern institutions. Using log(*mortality*) as an instrument for *risk*, they estimate the structural equation using 2SLS and report

$$
\widehat{\log (\mathit{GDP\ per\ Capita})}=\underset{(0.16)}{0.94} \ \mathit{risk} . \tag{12.88}
$$

This estimate is much higher than the OLS estimate from (12.86). The estimate is consistent with a near doubling of GDP due to a 1-unit difference in the risk index.

These are simple regressions involving just one right-hand-side variable. The authors considered a range of other models. Included in these results are a reversal of a traditional finding. In a conventional least squares regression two relevant variables for output are *latitude* (distance from the equator) and *africa* (a dummy variable for countries from Africa) both of which are difficult to interpret causally. But in the proposed instrumental variables regression the variables *latitude* and *africa* have much smaller - and statistically insignificant - coefficients.

To assess the specification we can use the Stock-Yogo and endogeneity tests. The Stock-Yogo test is from the reduced form (12.87). The instrument has a t-ratio of 4.8 (or $F=23$ ) which exceeds the Stock-Yogo critical value and hence can be treated as strong. For an endogeneity test we take the least squares residual $\widehat{u}$ from this equation and include it in the structural equation and estimate by least squares. We find a coefficient on $\widehat{u}$ of $-0.57$ with a t-ratio of 4.7 which is highly significant. We conclude that the least squares and 2SLS estimates are statistically different and reject the hypothesis that the variable *risk* is exogenous for the GDP structural equation.

In Exercise 12.22 you will replicate and extend these results using the authors' data.

This paper is a creative and careful use of instrumental variables. The creativity stems from the historical analysis which lead to the focus on mortality as a potential predictor of migration choices. The care comes in the implementation as the authors needed to gather country-level data on political institutions and mortality from distinct sources. Putting these pieces together is the art of the project.

**Note (addendum).** Mathematical completion: Cross-checking (12.86)–(12.88) on the $n = 64$ colony sample (`Section 12.42` includes intercepts in all regressions, omitted from the printed displays, and uses homoskedastic standard errors): (1) The reduced-form OLS slope of $\log(\mathit{GDP})$ on $\log(\mathit{mortality})$ is $\widehat{\lambda}_{2} \approx -0.573$, so by `Definition (12.9 instrumental variables and indirect least squares estimators)` the ILS/IV ratio is $\widehat{\beta}_{\mathrm{iv}} = \widehat{\lambda}_{2}/\widehat{\Gamma}_{22} \approx (-0.573)/(-0.607) \approx 0.944$ (matching $0.94$ in (12.88), and first-stage $F = (-0.607/0.127)^{2} \approx 22.9 \approx 23 > 16.4$ in `Table 12.4`). (2) In the control-function regression `reg loggdp risk u`, $\widehat{\alpha} = -0.57$ ($|t| = 4.7$, exact $F_{1, 61} = 22.1$ under conditional normality in `Theorem 12.15`) is strongly negative, reflecting severe classical/institutional measurement-error attenuation in the 1985–1995 expropriation-risk index (`Example (12.3 measurement error in the regressor)`) outweighing upward reverse-causality bias in OLS ($\widehat{\beta}_{\mathrm{ols}} = 0.52 < \widehat{\beta}_{\mathrm{iv}} = 0.94$). Note that with $n = 64$ cross-country observations clustered by colonizer or historical mortality-estimate imputations (Albouy (2012, Section II)), homoskedastic first-stage $F$ and standard errors should be supplemented with cluster-robust effective-$F$ (`Montiel Olea and Pflueger (2013, Proposition 1)`) and Anderson–Rubin confidence sets (`Anderson and Rubin (1949, Section 3)`).

**Note.** Replicates Acemoglu, Johnson, and Robinson's (2001) settler-mortality IV regression of log GDP per capita on expropriation risk in (12.86)-(12.88) with Stock-Yogo and endogeneity diagnostics. Section 12.40 Example: Acemoglu, Johnson, and Robinson (2001). Source passage: Ch_12/Ch_12.md, lines 3316-3350; manuscript p. 401-403.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369) (2) Albouy, David Y. (2012): “The colonial origins of comparative development: An empirical investigation: Comment,” *American Economic Review*, 102, 3059-3076. · [DOI 10.1257/aer.102.6.3059](https://doi.org/10.1257/aer.102.6.3059) (3) Anderson, Theodore W. and H. Rubin (1949): “Estimation of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 20, 46-63. · [DOI 10.1214/aoms/1177730090](https://doi.org/10.1214/aoms/1177730090) (4) Montiel Olea, José Luis and Carolin Pflueger (2013): “A robust test for weak instruments,” *Journal of Business and Economic Statistics*, 31, 358-369. · [DOI 10.1080/00401706.2013.806694](https://doi.org/10.1080/00401706.2013.806694)

---

### Example (Section 12.41 Angrist and Krueger 1991)

**Depends on:** Definition 12.1, Definition (12.12 two-stage least squares estimator), Definition (12.13 limited information maximum likelihood estimator), Theorem 12.19, Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Statement.**
Another influential instrument variable regression is Angrist and Krueger (1991). Their concern, similar to Card (1995), is estimation of the structural returns to education while treating educational attainment as endogenous. Like Card, their goal is to find an instrument which is exogenous for wages yet has an impact on education. A subset of their data in the file `AK1991` on the textbook website.

Their creative suggestion was to focus on compulsory school attendance policies and their interaction with birthdates. Compulsory schooling laws vary across states in the United States, but typically require that youth remain in school until their sixteenth or seventeenth birthday. Angrist and Krueger argue that compulsory schooling has a causal effect on wages - youth who would have chosen to drop out of school stay in school for more years - and thus have more education which causally impacts their earnings as adults.

Angrist and Krueger observe that these policies have differential impact on youth who are born early or late in the school year. Students who are born early in the calendar year are typically older when they enter school. Consequently when they attain the legal dropout age they have attended less school than those born near the end of the year. This means that birthdate (early in the calendar year versus late) exogenously impacts educational attainment and thus wages through education. Yet birthdate must be exogenous for the structural wage equation as there is no reason to believe that birthdate itself has a causal impact on a person's ability or wages. These considerations together suggest that birthdate is a valid instrumental variable for education in a causal wage equation.

Typical wage datasets include age but not birthdates. To obtain information on birthdate, Angrist and Krueger used U.S. Census data which includes an individual's quarter of birth (January-March, April-June, etc.). They use this variable to construct 2SLS estimates of the return to education.

Their paper carefully documents that educational attainment varies by quarter of birth (as predicted by the above discussion), and reports a large set of least squares and 2SLS estimates. We focus on two estimates at the core of their analysis, reported in column (6) of their Tables V and VII. This involves data from the 1980 census with men born in 1930-1939, with 329,509 observations. The first equation is

$$
\widehat{\log (\mathit{wage})}=\underset{(0.016)}{0.081} \ \mathit{edu}-\underset{(0.026)}{0.230} \ \mathit{Black}+\underset{(0.017)}{0.158} \ \mathit{urban}+\underset{(0.005)}{0.244} \ \mathit{married} \tag{12.89}
$$

where *edu* is years of education and *Black*, *urban*, and *married* are dummy variables indicating race (1 if Black, 0 otherwise), lives in a metropolitan area, and if married. In addition to the reported coefficients the equation also includes as regressors nine year-of-birth dummies and eight region-of-residence dummies. The equation is estimated by 2SLS. The instrumental variables are the 30 interactions of three quarter-of-birth times ten year-of-birth dummy variables.

This equation indicates an 8\% increase in wages due to each year of education.

Angrist and Krueger observe that the effect of compulsory education laws are likely to vary across states, so expand the instrument set to include interactions with state-of-birth. They estimate the following equation by 2SLS

$$
\widehat{\log (\mathit{wage})}=\underset{(0.009)}{0.083} \ \mathit{edu}-\underset{(0.011)}{0.233} \ \mathit{Black}+\underset{(0.009)}{0.151} \ \mathit{urban}+\underset{(0.004)}{0.244} \ \mathit{married} . \tag{12.90}
$$

This equation also adds fifty state-of-birth dummy variables as regressors. The instrumental variables are the 180 interactions of quarter-of-birth times year-of-birth dummy variables, plus quarter-of-birth times state-of-birth interactions.

This equation shows a similar estimated causal effect of education on wages as in (12.89). More notably, the standard error is smaller in (12.90) suggesting improved precision by the expanded instrumental variable set.

However, these estimates seem excellent candidates for weak instruments and many instruments. Indeed, this paper (published in 1991) helped spark these two literatures. We can use the Stock-Yogo tools to explore the instrument strength and the implications for the Angrist-Krueger estimates.

We first take equation (12.89). Using the original Angrist-Krueger data we estimate the corresponding reduced form and calculate the $F$ statistic for the 30 excluded instruments. We find $\mathrm{F}=4.8$. It has an asymptotic p-value of 0.000 suggesting that we can reject (at any significance level) the hypothesis that the coefficients on the excluded instruments are zero. Thus Angrist and Krueger appear to be correct that quarter of birth helps to explain educational attainment and are thus a valid instrumental variable set. However, using the Stock-Yogo test, $\mathrm{F}=4.8$ is not high enough to reject the hypothesis that the instruments are weak. Specifically, for $\ell_{2}=30$ and 15\% size the critical value for the $F$ statistic is 45. The actual value of 4.8 is far below 45. Since we cannot reject that the instruments are weak this indicates that we cannot interpret the 2SLS estimates and test statistics in (12.89) as reliable.

Second, take (12.90) with the expanded regressor and instrument set. Estimating the corresponding reduced form we find the $F$ statistic for the 180 excluded instruments is $\mathrm{F}=2.43$ which also has an asymptotic p-value of 0.000 indicating that we can reject at any significance level the hypothesis that the excluded instruments have no effect on educational attainment. However, using the Stock-Yogo test we also cannot reject the hypothesis that the instruments are weak. While Stock and Yogo did not calculate the critical values for $\ell_{2}=180$, the 2SLS critical values are increasing in $\ell_{2}$ so we can use those for $\ell_{2}=30$ as a lower bound. The observed value of $\mathrm{F}=2.43$ is far below the level needed for significance. Consequently the results in (12.90) cannot be viewed as reliable. In particular, the observation that the standard errors in (12.90) are smaller than those in (12.89) should not be interpreted as evidence of greater precision. Rather, they should be viewed as evidence of unreliability due to weak instruments.

When instruments are weak one constructive suggestion is to use LIML estimation rather than 2SLS. Another constructive suggestion is to alter the instrument set. While Angrist and Krueger used a large number of instrumental variables we can consider a smaller set. Take equation (12.89). Rather than estimating it using the 30 interaction instruments consider using only the three quarter-of-birth dummy variables. We report the reduced form estimates here:

$$
\widehat{\mathit{edu}}=-\underset{(0.02)}{1.57} \ \mathit{Black}+\underset{(0.01)}{1.05} \ \mathit{urban}+\underset{(0.016)}{0.225} \ \mathit{married}+\underset{(0.016)}{0.050} \ Q_{2}+\underset{(0.016)}{0.101} \ Q_{3}+\underset{(0.016)}{0.142} \ Q_{4} \tag{12.91}
$$

where $Q_{2}, Q_{3}$, and $Q_{4}$ are dummy variables for birth in the $2^{nd}, 3^{rd}$, and $4^{th}$ quarter. The regression also includes nine year-of-birth and eight region-of-residence dummy variables.

The reduced form coefficients in (12.91) on the quarter-of-birth dummies are instructive. The coefficients are positive and increasing, consistent with the Angrist-Krueger hypothesis that individuals born later in the year achieve higher average education. Focusing on the weak instrument problem the $F$ test for exclusion of these three variables is $\mathrm{F}=31$. The Stock-Yogo critical value is 12.8 for $\ell_{2}=3$ and a size of $15 \%$, and is 22.3 for a size of $10 \%$. Since $\mathrm{F}=31$ exceeds both these thresholds we can reject the hypothesis that this reduced form is weak. Estimating the model by 2SLS with these three instruments we find

$$
\widehat{\log (\mathit{wage})}=\underset{(0.021)}{0.099} \ \mathit{edu}-\underset{(0.033)}{0.201} \ \mathit{Black}+\underset{(0.022)}{0.139} \ \mathit{urban}+\underset{(0.006)}{0.240} \ \mathit{married} . \tag{12.92}
$$

These estimates indicate a slightly larger (10\%) causal impact of education on wages but with a larger standard error. The Stock-Yogo analysis indicates that we can interpret the confidence intervals from these estimates as having asymptotic coverage 85\%.

While the original Angrist-Krueger estimates suffer due to weak instruments their paper is a very creative and thoughtful application of the **natural experiment** methodology. They discovered a completely exogenous variation present in the world - birthdate - and showed how this has a small but measurable effect on educational attainment and thereby on earnings. Their crafting of this natural experiment regression is clever and demonstrates a style of analysis which can successfully underlie an effective instrumental variables empirical analysis.

**Note (addendum).** Mathematical completion: `Theorem 12.18` (weak IV) and `Theorem 12.19` (Bekker many-instrument asymptotics; Bound, Jaeger, and Baker (1995, Table 1)) quantitatively explain every pattern across (12.89), (12.90), and (12.92) on the $n = 329{,}509$ Census sample: (1) Under conditional homoskedasticity with $k_{2} = 1$, the first-stage concentration parameter satisfies $\mathbb{E}[\mathrm{F}] \approx 1 + \mu^{2}/\ell_{2}$, so the Staiger–Stock / Bekker relative bias of 2SLS toward OLS ($\widehat{\beta}_{\mathrm{ols}} \approx 0.071$ in Angrist and Krueger (1991, Table V)) is approximately $\frac{1}{\mathrm{F}}$! Moving from $\ell_{2} = 3$ ($\mathrm{F} = 31$, relative bias $\approx 1/31 \approx 3\%$, $\widehat{\beta}_{2\mathrm{sls}} = 0.099$ in (12.92)) to $\ell_{2} = 30$ ($\mathrm{F} = 4.8$, relative bias $\approx 1/4.8 \approx 21\%$, $\widehat{\beta}_{2\mathrm{sls}} = 0.081$ in (12.89)) and $\ell_{2} = 180$ ($\mathrm{F} = 2.43$, relative bias $\approx 1/2.43 \approx 41\%$, $\widehat{\beta}_{2\mathrm{sls}} = 0.083$ in (12.90)) pulls 2SLS steadily toward OLS while *spuriously shrinking* conventional 2SLS standard errors from $0.021$ to $0.016$ to $0.009$ because overfitting noise in $\boldsymbol{P}_{\boldsymbol{Z}}\boldsymbol{X}$ inflates $n^{-1}\boldsymbol{X}^{\prime}\boldsymbol{P}_{\boldsymbol{Z}}\boldsymbol{X} \xrightarrow{p} H + \alpha\Sigma_{22} > H$ (`Definition (12.19 IV-representation covariance matrix estimator for LIML)`)! (2) Verify the $85\%$ asymptotic coverage figure stated after (12.92): for $\ell_{2} = 3$, $\mathrm{F} = 31$ exceeds the `Table 12.4` 2SLS threshold $22.3$ for maximal size $r = 0.10$ (not merely $12.8$ for $r = 0.15$); subtracting the $0.05$ first-stage Stock–Yogo pretest level via the Bonferroni bound $r + 0.05 = 0.10 + 0.05 = 0.15$ (`Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)`) yields guaranteed unconditional asymptotic coverage $1 - 0.15 = 85\%$!

**Note.** Examines Angrist and Krueger's (1991) quarter-of-birth natural experiment for the return to schooling in (12.89)-(12.92), illustrating weak-instrument and many-instrument diagnostics. Section 12.41 Example: Angrist and Krueger (1991). Source passage: Ch_12/Ch_12.md, lines 3354-3404; manuscript p. 403-405.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1991): “Does compulsory school attendance affect schooling and earnings?” *Quarterly Journal of Economics*, 106, 979-1014. · [DOI 10.2307/2937954](https://doi.org/10.2307/2937954) (2) Bound, John, David A. Jaeger, and Regina M. Baker (1995): “Problems with instrumental variables estimation when the correlation between the instruments and the endogenous explanatory variable is weak,” *Journal of the American Statistical Association*, 90, 443-450. · [DOI 10.1080/01621459.1995.10476536](https://doi.org/10.1080/01621459.1995.10476536) (3) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

### Example (Section 12.42 Programming)

**Depends on:** Example (Section 12.6 College Proximity), Example (Section 12.40 Acemoglu Johnson and Robinson 2001), Example (Section 12.41 Angrist and Krueger 1991)

**Statement.**
We now present Stata code for some of the empirical work reported in this chapter.

**Stata do File for Card Example**

```stata
use Card1995.dta, clear
set more off
gen exp = age76 - ed76 - 6
gen exp2 = (exp^2)/100
* Drop observations with missing wage
drop if lwage76==.
* Table 12.1 regressions
reg lwage76 ed76 exp exp2 black reg76r smsa76r, r
ivregress 2sls lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4), r
ivregress 2sls lwage76 black reg76r smsa76r (ed76 exp exp2 = nearc4 age76 age2), r perfect
ivregress 2sls lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4a nearc4b), r
ivregress 2sls lwage76 black reg76r smsa76r (ed76 exp exp2 = nearc4a nearc4b age76 age2), r perfect
ivregress liml lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4a nearc4b), r
* Table 12.2 regressions
reg lwage76 exp exp2 black reg76r smsa76r nearc4, r
reg ed76 exp exp2 black reg76r smsa76r nearc4, r
reg ed76 black reg76r smsa76r nearc4 age76 age2, r
reg exp black reg76r smsa76r nearc4 age76 age2, r
reg exp2 black reg76r smsa76r nearc4 age76 age2, r
reg ed76 exp exp2 black reg76r smsa76r nearc4a nearc4b, r
reg lwage76 ed76 exp exp2 smsa76r reg76r, r
reg lwage76 nearc4 exp exp2 smsa76r reg76r, r
reg ed76 nearc4 exp exp2 smsa76r reg76r, r
```

**Stata do File for Acemoglu-Johnson-Robinson Example**

```stata
use AJR2001.dta, clear
reg loggdp risk
reg risk logmort0
predict u, residual
ivregress 2sls loggdp (risk=logmort0)
reg loggdp risk u
```

**Stata do File for Angrist-Krueger Example**

```stata
use AK1991.dta, clear
ivregress 2sls logwage black smsa married i.yob i.region (edu = i.qob#i.yob)
ivregress 2sls logwage black smsa married i.yob i.region i.state (edu = i.qob#i.yob i.qob#i.state)
reg edu black smsa married i.yob i.region i.qob#i.yob
testparm i.qob#i.yob
reg edu black smsa married i.yob i.region i.state i.qob#i.yob i.qob#i.state
testparm i.qob#i.yob i.qob#i.state
reg edu black smsa married i.yob i.region i.qob
testparm i.qob
ivregress 2sls logwage black smsa married i.yob i.region (edu = i.qob)
```

**Note (addendum).** Mathematical completion: Two replication details in the Stata code blocks correspond directly to theoretical results in Chapter 12: (1) In the `Card1995` block, the option `perfect` on the two three-endogenous-variable commands `ivregress 2sls ... (ed76 exp exp2 = ...), r perfect` disables Stata's collinearity check between endogenous regressors and instruments, which would otherwise halt on the exact identity `exp = age76 - ed76 - 6` even though the reduced-form rank condition (12.22) holds (`Example (12.9 Card college proximity IV and reduced form estimates)`), while the final three `reg` lines drop `black` (replicating an auxiliary check without race). (2) In the `AJR2001` and `AK1991` blocks, `ivregress 2sls` and `reg` are invoked *without* `, r`, producing the homoskedastic standard errors and homoskedastic `testparm` first-stage $F$ statistics needed for direct comparison with Stock–Yogo `Table 12.4` (`Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)`).

**Note.** Provides complete Stata do-files replicating the chapter's regressions for Card (1995), Acemoglu, Johnson, and Robinson (2001), and Angrist and Krueger (1991). Section 12.42 Programming. Source passage: Ch_12/Ch_12.md, lines 3408-3462; manuscript p. 405-407.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369) (2) Angrist, Joshua D. and Alan B. Krueger (1991): “Does compulsory school attendance affect schooling and earnings?” *Quarterly Journal of Economics*, 106, 979-1014. · [DOI 10.2307/2937954](https://doi.org/10.2307/2937954) (3) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)
