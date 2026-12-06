[Econometrics: records](../README.md) / [`examples_ch12`](../examples_ch12.md) / part 1 of 2

### Example (12.3 measurement error in the regressor)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Measurement error in the regressor.** Suppose that ( $Y, Z$ ) are joint random variables, $𝔼[Y \mid Z]=Z^{\prime} \beta$ is linear, and $\beta$ is the structural parameter. $Z$ is not observed. Instead we observe $X=Z+u$ where $u$ is a $k \times 1$ measurement error, independent of $e$ and $Z$. This is an example of a latent variable model, where "latent" refers to an unobserved structural variable.

The model $X=Z+u$ with $Z$ and $u$ independent and $𝔼[u]=0$ is known as **classical measurement error**. This means that $X$ is a noisy but unbiased measure of $Z$.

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
    𝔼[X v]=𝔼\left[(Z+u)\left(e-u^{\prime} \beta\right)\right]=-𝔼\left[u u^{\prime}\right] \beta \neq 0
$$

if ${\beta \neq 0}$ and $𝔼\left[u u^{\prime}\right] \neq 0$. As we learned in the previous section, if $𝔼[X v] \neq 0$ then least squares estimation will be inconsistent.

We can calculate the form of the projection coefficient (which is consistently estimated by least squares). For simplicity suppose that $k=1$. We find

$$
    \beta^{\ast}=\beta+\frac{𝔼[X v]}{𝔼\left[X^{2}\right]}=\beta\left(1-\frac{𝔼\left[u^{2}\right]}{𝔼\left[X^{2}\right]}\right) .
$$

Since $𝔼\left[u^{2}\right] / 𝔼\left[X^{2}\right]\lt1$ the projection coefficient shrinks the structural parameter $\beta$ towards zero. This is called **measurement error bias** or **attenuation bias**.

To illustrate, Figure 12.1(a) displays the impact of measurement error on the regression line. The three solid points are pairs $(Y, Z)$ which are measured without error. The regression function drawn through these three points is marked as "No Measurement Error". The six open circles mark pairs $(Y, X)$ where $X=Z+u$ with $u=\lbrace+1,-1\rbrace$. Thus $X$ is a mis-measured version of $Z$. The six open circles spread the joint distribution along the x-axis, but not along the y-axis. The regression line drawn for these six points is marked as "With Measurement Error". You can see that the latter regression line is flattened relative to the original regression function. This is the attenuation bias due to measurement error.

*[Figure 12.1: image not reproduced; see manuscript p. 334.]*
Figure 12.1: Examples of Endogeneity

**Note (addendum).** Mathematical completion: Three precision extensions complete the classical measurement-error analysis (`Result (12.2 inconsistency and endogeneity bias of OLS)`): (1) *Centered slope versus uncentered projection*: In an equation with an intercept $Y = \alpha + Z^{\ast}\beta _ {1} + e$ where observed $X = Z^{\ast} + u$ has $\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u) = 0$, $\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, e) = \mathop{\mathrm{Cov}}\nolimits(u, e) = 0$, $\sigma _ {Z^{\ast}}^{2} := \mathop{\mathrm{Var}}\nolimits(Z^{\ast}) \gt 0$, and $\sigma _ {u}^{2} := \mathop{\mathrm{Var}}\nolimits(u) \gt 0$, the population linear projection slope on $X$ equals $\beta _ {1}^{\ast} = \frac{\mathop{\mathrm{Cov}}\nolimits(X, Y)}{\mathop{\mathrm{Var}}\nolimits(X)} = \beta _ {1}\frac{\sigma _ {Z^{\ast}}^{2}}{\sigma _ {Z^{\ast}}^{2} + \sigma _ {u}^{2}} = \beta _ {1}\lambda$, where the *reliability ratio* $\lambda := \frac{\sigma _ {Z^{\ast}}^{2}}{\sigma _ {Z^{\ast}}^{2} + \sigma _ {u}^{2}} \in (0, 1)$ strictly attenuates $\beta _ {1}^{\ast}$ toward zero (the text's uncentered formula $\beta(1 - 𝔼[u^{2}]/𝔼[X^{2}])$ implicitly assumes $𝔼[Z] = 0$ or no intercept; note $𝔼[u^{2}]/𝔼[X^{2}] = 𝔼[u^{2}]/(𝔼[Z^{2}] + 𝔼[u^{2}]) \lt 1$ requires $𝔼[Z^{2}] \gt 0$, and in Figure 12.1(a) with $Z \in \lbrace-1, 0, 1\rbrace$, $Y = Z$, and independent Rademacher $u \in \lbrace-1, +1\rbrace$, $𝔼[Z^{2}] = 2/3$ and $𝔼[u^{2}] = 1$ attenuate the slope from ${1}$ to $\frac{2/3}{5/3} = 0.4$). (2) *Multivariate contamination (*$k \gt 1$): When $X = Z + u \in ℝ^{k}$ with $𝔼[ZZ^{\prime}] \gt 0$ and $\Sigma _ {uu} := 𝔼[uu^{\prime}] \ge 0$, $\beta^{\ast} = (𝔼[ZZ^{\prime}] + \Sigma _ {uu})^{-1}𝔼[ZZ^{\prime}]\beta = \big(𝑰 _ {k} - (𝔼[ZZ^{\prime}] + \Sigma _ {uu})^{-1}\Sigma _ {uu}\big)\beta$; even if only the first coordinate $X _ {1}$ is measured with error ($\Sigma _ {uu} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {u _ {1}}^{2}, 0){}$), correlation $𝔼[Z _ {1}Z _ {2}^{\prime}] \neq 0$ transmits bias to the OLS coefficients of the *perfectly measured* regressors $Z _ {2}$! (3) *Contrast with non-classical measurement error*: Under Berkson / optimal-forecast error $Z = X + \eta$ where $𝔼[\eta \mid X] = 0$ (e.g., $X = 𝔼[Z \mid ℐ]$ is a rational expectation), $Y = X^{\prime}\beta + (\eta^{\prime}\beta + e)$ satisfies $𝔼[\eta^{\prime}\beta + e \mid X] = 0$, producing *zero* attenuation bias in OLS of $Y$ on $X$; conversely, under mean-reverting non-classical error $X = Z^{\ast} + u$ with $\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u) \lt 0$, $\beta _ {1}^{\ast} = \beta _ {1}\frac{\sigma _ {Z^{\ast}}^{2} + \mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u)}{\sigma _ {Z^{\ast}}^{2} + 2\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u) + \sigma _ {u}^{2}}$ can over-attenuate or even reverse the sign of $\beta _ {1}$ when $\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u) \lt -\sigma _ {Z^{\ast}}^{2}$ (Bound, Brown, and Mathiowetz (2001, Section 2.1)).

**Note.** Defines classical measurement error $X = Z + u$ and derives measurement error (attenuation) bias in scalar OLS. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 64-99; manuscript p. 333.

**Note (references).** (1) Bound, John, Charles Brown, and Nancy Mathiowetz (2001): “Measurement error in survey data,” in James J. Heckman and Edward E. Leamer (editors) *Handbook of Econometrics*, Volume 5, 3705-3843, North Holland. · [DOI 10.1016/s1573-4412(01)05012-7](https://doi.org/10.1016/s1573-4412%2801%2905012-7)

---

### Example (12.3 supply and demand)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Supply and Demand.** The variables $Q$ and $P$ (quantity and price) are determined jointly by the demand equation

$$
    Q=-\beta _ {1} P+e _ {1}
$$

and the supply equation

$$
    Q=\beta _ {2} P+e _ {2} .
$$

Assume that $e=\left(e _ {1}, e _ {2}\right)$ satisfies $𝔼[e]=0$ and $𝔼\left[e e^{\prime}\right]=𝑰 _ {2}$ (the latter for simplicity). The question is: if we regress $Q$ on $P$, what happens?

It is helpful to solve for $Q$ and $P$ in terms of the errors. In matrix notation,

$$
    \left[\begin{array}{cc}
    1 & \beta _ {1} \cr
    1 & -\beta _ {2}
    \end{array}\right]\binom{Q}{P}=\binom{e _ {1}}{e _ {2}}
$$

so

$$
    \begin{aligned}
    \binom{Q}{P} & =\left[\begin{array}{cc}
    1 & \beta _ {1} \cr
    1 & -\beta _ {2}
    \end{array}\right]^{-1}\binom{e _ {1}}{e _ {2}} \cr
    & =\left[\begin{array}{cc}
    \beta _ {2} & \beta _ {1} \cr
    1 & -1
    \end{array}\right]\binom{e _ {1}}{e _ {2}}\left(\frac{1}{\beta _ {1}+\beta _ {2}}\right) \cr
    & =\binom{\left(\beta _ {2} e _ {1}+\beta _ {1} e _ {2}\right) /\left(\beta _ {1}+\beta _ {2}\right)}{\left(e _ {1}-e _ {2}\right) /\left(\beta _ {1}+\beta _ {2}\right)} .
    \end{aligned}
$$

The projection of $Q$ on $P$ yields $Q=\beta^{\ast} P+e^{\ast}$ with $𝔼\left[P e^{\ast}\right]=0$ and the projection coefficient is

$$
    \beta^{\ast}=\frac{𝔼[P Q]}{𝔼\left[P^{2}\right]}=\frac{\beta _ {2}-\beta _ {1}}{2} .
$$

The projection coefficient $\beta^{\ast}$ equals neither the demand slope $\beta _ {1}$ nor the supply slope $\beta _ {2}$, but equals an average of the two. (The fact that it is a simple average is an artifact of the covariance structure.)

The OLS estimator satisfies $\widehat{\beta} \xrightarrow[p]{ } \beta^{\ast}$ and the limit does not equal either $\beta _ {1}$ or $\beta _ {2}$. This is called **simultaneous equations bias**. This occurs generally when $Y$ and $X$ are jointly determined, as in a market equilibrium.

Generally, when both the dependent variable and a regressor are simultaneously determined then the regressor should be treated as endogenous.

To illustrate, Figure 12.1(b) draws a supply/demand model with Quantity on the y -axis and Price on the x-axis. The supply and demand equations are $Q=P+\varepsilon _ {1}$ and $Q=4-P-\varepsilon _ {2}$, respectively. Suppose that the errors each have the Rademacher distribution $\varepsilon \in\lbrace-1,+1\rbrace$. This model has four equilibrium outcomes, marked by the four points in the figure. The regression line through these four points has a slope of zero and is marked as "Regression". This is what would be measured by a least squares regression of observed quantity on observed price. This is endogeneity bias due to simultaneity.

**Note (addendum).** Mathematical completion: Solving the simultaneous linear system requires the non-parallelism determinant condition $\det\bigl[\substack{1\cr 1}\mkern4mu \substack{\beta _ {1}\cr -\beta _ {2}}\bigr] = -(\beta _ {1} + \beta _ {2}) \neq 0$ (achieved under normal downward-sloping demand $\beta _ {1} \gt 0$ and upward-sloping supply $\beta _ {2} \gt 0$). Relaxing the simplifying covariance normalization $𝔼[ee^{\prime}] = 𝑰 _ {2}$ to a general zero-mean covariance matrix $𝔼[ee^{\prime}] = \bigl[\substack{\sigma _ {1}^{2}\cr \sigma _ {12}}\mkern4mu \substack{\sigma _ {12}\cr \sigma _ {2}^{2}}\bigr]$ with $\mathop{\mathrm{Var}}\nolimits(e _ {1} - e _ {2}) = \sigma _ {1}^{2} - 2\sigma _ {12} + \sigma _ {2}^{2} \gt 0$ (so $𝔼[P^{2}] \gt 0$), direct substitution of $P = (e _ {1} - e _ {2})/(\beta _ {1} + \beta _ {2})$ and $Q = (\beta _ {2}e _ {1} + \beta _ {1}e _ {2})/(\beta _ {1} + \beta _ {2})$ yields the exact general simultaneity limit $\beta^{\ast} = \frac{𝔼[PQ]}{𝔼[P^{2}]} = \frac{\beta _ {2}(\sigma _ {1}^{2} - \sigma _ {12}) - \beta _ {1}(\sigma _ {2}^{2} - \sigma _ {12})}{\sigma _ {1}^{2} - 2\sigma _ {12} + \sigma _ {2}^{2}}$. In particular, when demand and supply shocks are uncorrelated ($\sigma _ {12} = 0$), $\beta^{\ast} = w\beta _ {2} + (1 - w)(-\beta _ {1})$ with $w := \frac{\sigma _ {1}^{2}}{\sigma _ {1}^{2} + \sigma _ {2}^{2}} \in [0, 1]$ is a convex variance-weighted average of the supply slope $\beta _ {2}$ (traced out by demand shifts $\sigma _ {1}^{2}$) and the demand slope $-\beta _ {1}$ (traced out by supply shifts $\sigma _ {2}^{2}$), reducing to $(\beta _ {2} - \beta _ {1})/2$ when $\sigma _ {1}^{2} = \sigma _ {2}^{2}$. In Figure 12.1(b), $Q = P + \varepsilon _ {1}$ and $Q = 4 - P - \varepsilon _ {2}$ with independent Rademacher $\varepsilon _ {1}, \varepsilon _ {2} \in \lbrace-1, +1\rbrace$ yield the four equally likely equilibria $(P, Q) \in \lbrace(1, 2), (2, 3), (2, 1), (3, 2)\rbrace$, for which $\bar{P} = 2$, $\bar{Q} = 2$, and $\mathop{\mathrm{Cov}}\nolimits(P, Q) = 0$ give exact zero projection slope.

**Note.** Derives simultaneous equations bias when quantity and price are jointly determined in market equilibrium. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 101-152; manuscript p. 334-335.

---

### Example (12.3 choice variables as regressors)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Choice Variables as Regressors.** Take the classic wage equation

$$
    \log (\mathit{wage})=\beta \mathit{education}+e
$$

with $\beta$ the average causal effect of education on wages. If wages are affected by unobserved ability, and individuals with high ability self-select into higher education, then $e$ contains unobserved ability, so *education* and $e$ will be positively correlated. Hence *education* is endogenous. The positive correlation means that the linear projection coefficient $\beta^{\ast}$ will be upward biased relative to the structural coefficient $\beta$. Thus least squares (which is estimating the projection coefficient) will tend to over-estimate the causal effect of education on wages.

This type of endogeneity occurs generally when $Y$ and $X$ are both choices made by an economic agent, even if they are made at different points in time.

Generally, when both the dependent variable and a regressor are choice variables made by the same agent, the variables should be treated as endogenous.

This example was illustrated back in Figure 2.8 which displayed the joint distribution of wages and education of the population of Jennifers and Georges. In Figure 2.8, the plotted Average Causal Effect is the structural impact (on average in the population) of college education on wages. The plotted regression line has a larger slope, as it adds the endogeneity bias due to the fact that education is a choice variable.

**Note (addendum).** Mathematical completion: Formalizing via omitted latent ability $A$ (Griliches (1977, Section 2)), suppose $\log(\mathit{wage}) = \alpha + \beta\thinspace\mathit{education} + \gamma A + u$ with $\mathop{\mathrm{Var}}\nolimits(\mathit{education}) \gt 0$ and $\mathop{\mathrm{Cov}}\nolimits(\mathit{education}, u) = 0$, so $e = \alpha + \gamma A + u$. By `Result (12.2 inconsistency and endogeneity bias of OLS)`, the bivariate linear projection slope equals $\beta^{\ast} = \beta + \gamma\frac{\mathop{\mathrm{Cov}}\nolimits(\mathit{education}, A)}{\mathop{\mathrm{Var}}\nolimits(\mathit{education})}$, which strictly exceeds $\beta$ whenever ability raises wages (${\gamma \gt 0}$) and higher-ability agents self-select into more schooling ($\mathop{\mathrm{Cov}}\nolimits(\mathit{education}, A) \gt 0$).

**Note.** Illustrates upward ability bias in a log-wage regression when schooling is chosen by the individual. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 154-166; manuscript p. 335.

**Note (references).** (1) Griliches, Zvi (1977): “Estimating the returns to schooling: Some econometric problems,” *Econometrica*, 45, 1-22. · [DOI 10.2307/1913285](https://doi.org/10.2307/1913285)

---

### Example (12.5 instrument for measurement error in the regressor)

**Depends on:** Definition 12.1, Example (12.3 measurement error in the regressor)

**Statement.**
**Measurement error in the regressor.** When $X$ is a mis-measured version of $Z$ a common choice for an instrument $Z _ {2}$ is an alternative measurement of $Z$. For this $Z _ {2}$ to satisfy the property of an instrumental variable the measurement error in $Z _ {2}$ must be independent of that in $X$.

**Note (addendum).** Mathematical completion: In the classical errors-in-variables setup $Y = Z^{\prime}\beta + e$ and $X = Z + u _ {1}$ (`Example (12.3 measurement error in the regressor)`), let $Z _ {2} = Z + u _ {2} \in ℝ^{k}$ be a second noisy measurement of the latent vector $Z$ with $𝔼\Vert Z\Vert^{2}, 𝔼\Vert u _ {1}\Vert^{2}, 𝔼\Vert u _ {2}\Vert^{2}, 𝔼[e^{2}] \lt \infty$. Writing the observed structural equation $Y = X^{\prime}\beta + v$ with $v = e - u _ {1}^{\prime}\beta$, `Definition 12.1` requires *only* uncorrelatedness rather than full statistical independence: if $𝔼[Z e] = 0$, $𝔼[u _ {2}e] = 0$, $𝔼[Zu _ {1}^{\prime}] = 0$, $𝔼[Zu _ {2}^{\prime}] = 0$, and $𝔼[u _ {2}u _ {1}^{\prime}] = 0$, then (12.5) holds via $𝔼[Z _ {2}v] = 𝔼[(Z + u _ {2})(e - u _ {1}^{\prime}\beta)] = -𝔼[u _ {2}u _ {1}^{\prime}]\beta = 0$, (12.6) holds via $𝔼[Z _ {2}Z _ {2}^{\prime}] = 𝔼[ZZ^{\prime}] + 𝔼[u _ {2}u _ {2}^{\prime}] \gt 0$ whenever $𝔼[ZZ^{\prime}] \gt 0$, and full-rank relevance (12.7) holds via $𝔼[Z _ {2}X^{\prime}] = 𝔼[(Z + u _ {2})(Z + u _ {1})^{\prime}] = 𝔼[ZZ^{\prime}] \gt 0$ (`rank = k`), consistently recovering $\beta = (𝔼[Z _ {2}X^{\prime}])^{-1}𝔼[Z _ {2}Y]$ without attenuation!

**Note.** Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 250-250; manuscript p. 337.

---

### Example (12.5 instruments for supply and demand)

**Depends on:** Definition 12.1, Example (12.3 supply and demand)

**Statement.**
**Supply and Demand.** An appropriate instrument for price $P$ in a demand equation is a variable $Z _ {2}$ which influences supply but not demand. Such a variable affects the equilibrium values of $P$ and $Q$ but does not directly affect price except through quantity. Variables which affect supply but not demand are typically related to production costs.

An appropriate instrument for price in a supply equation is a variable which influences demand but not supply. Such a variable affects the equilibrium values of price and quantity but only affects price through quantity.

**Note (addendum).** Mathematical completion: Augmented with an observable supply cost shifter $Z _ {2} \in ℝ$ (with $𝔼[Z _ {2}] = 0$, $\mathop{\mathrm{Var}}\nolimits(Z _ {2}) \gt 0$, and $𝔼[Z _ {2}e _ {1}] = 𝔼[Z _ {2}e _ {2}] = 0$), the demand-supply system of `Example (12.3 supply and demand)` becomes $Q = -\beta _ {1}P + e _ {1}$ (demand, excluding $Z _ {2}$) and $Q = \beta _ {2}P + \gamma _ {2}Z _ {2} + e _ {2}$ (supply, with $\gamma _ {2} \neq 0$ and $\beta _ {1} + \beta _ {2} \neq 0$). Solving for equilibrium yields the reduced form $P = \frac{-\gamma _ {2}}{\beta _ {1} + \beta _ {2}}Z _ {2} + \frac{e _ {1} - e _ {2}}{\beta _ {1} + \beta _ {2}}$ and $Q = \frac{\beta _ {1}\gamma _ {2}}{\beta _ {1} + \beta _ {2}}Z _ {2} + \frac{\beta _ {2}e _ {1} + \beta _ {1}e _ {2}}{\beta _ {1} + \beta _ {2}}$. Consequently, $Z _ {2}$ satisfies `Definition 12.1` for the demand equation: $𝔼[Z _ {2}e _ {1}] = 0$, $𝔼[Z _ {2}^{2}] \gt 0$, and $𝔼[Z _ {2}P] = \frac{-\gamma _ {2}}{\beta _ {1} + \beta _ {2}}\mathop{\mathrm{Var}}\nolimits(Z _ {2}) \neq 0$, so the IV ratio $\frac{𝔼[Z _ {2}Q]}{𝔼[Z _ {2}P]} = -\beta _ {1}$ uniquely identifies the demand slope while leaving the supply slope $\beta _ {2}$ unidentified unless a separate demand shifter $Z _ {1} \notin \text{supply}$ is available (Wright (1928, Appendix B)).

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
| &nbsp; | OLS | IV(a) | IV(b) | 2SLS(a) | 2SLS(b) | LIML |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| education | 0.074 <br> (0.004) | 0.132 <br> (0.049) | 0.133 <br> (0.051) | 0.161 <br> (0.040) | 0.160 <br> (0.041) | 0.164 <br> (0.042) |
| experience | 0.084 <br> (0.007) | 0.107 <br> (0.021) | 0.056 <br> (0.026) | 0.119 <br> (0.018) | 0.047 <br> (0.025) | 0.120 <br> (0.019) |
| experience ${ }^{2} / 100$ | -0.224 <br> (0.032) | -0.228 <br> (0.035) | -0.080 <br> (0.133) | -0.231 <br> (0.037) | -0.032 <br> (0.127) | -0.231 <br> (0.037) |
| Black | -0.190 <br> (0.017) | -0.131 <br> (0.051) | -0.103 <br> (0.075) | -0.102 <br> (0.044) | -0.064 <br> (0.061) | -0.099 <br> (0.045) |
| south | -0.125 <br> (0.015) | -0.105 <br> (0.023) | -0.098 <br> (0.0284) | -0.095 <br> (0.022) | -0.086 <br> (0.026) | -0.094 <br> (0.022) |
| urban | 0.161 <br> (0.015) | 0.131 <br> (0.030) | 0.108 <br> (0.049) | 0.116 <br> (0.026) | 0.083 <br> (0.041) | 0.115 <br> (0.027) |
| Sargan | &nbsp; | &nbsp; | &nbsp; | 0.82 | 0.52 | 0.82 |
| p-value | &nbsp; | &nbsp; | &nbsp; | 0.37 | 0.47 | 0.37 |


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

**Note (addendum).** Mathematical completion: Three econometric mechanisms explain why OLS ($\widehat{\beta} _ {\mathrm{ols}} = 0.074$) lies *below* the IV/2SLS/LIML estimates (${0.132}\text{–}{0.164}$) in `Table 12.1` despite classical upward ability-bias intuition (`Card (1995, Section IV)`): (1) classical reporting error in schooling $S = S^{\ast} + u$ attenuates OLS downward (`Example (12.3 measurement error in the regressor)`); (2) in a multivariate regression controlling for Mincer potential experience $\mathit{exp} = \mathit{age} - \mathit{edu} - 6$ and $\mathit{exp}^{2}/100$, endogeneity of $\mathit{edu}$ enters all three schooling/experience variables simultaneously (`Definition (12.4 exogenous regressor and partitioned structural equation)`); and (3) under heterogeneous individual returns $\beta _ {i}$ (`Result (12.34 Wald identification of LATE)`), proximity-induced compliers—students from lower-income or liquidity-constrained households whose college attendance hinges on local availability—may have higher marginal returns to schooling than the population OLS variance-weighted average.

**Note.** Introduces David Card's (1995) NLSYM return-to-schooling dataset, college-proximity instruments, and Table 12.1 comparing OLS, IV, 2SLS, and LIML wage regressions. Section 12.6 Example: College Proximity. Source passage: Ch_12/Ch_12.md, lines 260-294; manuscript p. 337-338.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

### Example (12.9 Card college proximity IV and reduced form estimates)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators)

**Statement.**
To illustrate IV regression we estimate the reduced form equations, treating education as endogenous and using college as an instrumental variable. The reduced form equations for $\log$ (wage) and education are reported in the first and second columns of Table 12.2.

Table 12.2: Reduced Form Regressions
| &nbsp; | log(wage) | education | education | experience | experience ${ }^{2}$ / 100 | education |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| experience | 0.053 <br> (0.007) | -0.410 <br> (0.032) | &nbsp; | &nbsp; | &nbsp; | -0.413 <br> (0.032) |
| experience ${ }^{2}$ /100 | -0.219 <br> (0.033) | 0.073 <br> (0.170) | &nbsp; | &nbsp; | &nbsp; | 0.093 <br> (0.171) |
| black | -0.264 <br> (0.018) | -1.006 <br> (0.088) | -1.468 <br> (0.115) | 1.468 <br> (0.115) | 0.282 <br> (0.026) | -1.006 <br> (0.088) |
| south | -0.143 <br> (0.017) | -0.291 <br> (0.078) | -0.460 <br> (0.103) | 0.460 <br> (0.103) | 0.112 <br> (0.022) | -0.267 <br> (0.079) |
| urban | 0.185 <br> (0.017) | 0.404 <br> (0.085) | 0.835 <br> (0.112) | -0.835 <br> (0.112) | -0.176 <br> (0.025) | 0.400 <br> (0.085) |
| college | 0.045 <br> (0.016) | 0.337 <br> (0.081) | 0.347 <br> (0.109) | -0.347 <br> (0.109) | -0.073 <br> (0.023) | &nbsp; |
| public | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | 0.430 <br> (0.086) |
| private | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | 0.123 <br> (0.101) |
| age | &nbsp; | &nbsp; | 1.061 <br> (0.296) | -0.061 <br> (0.296) | -0.555 <br> (0.065) | &nbsp; |
| $\mathrm{age}^{2} / 100$ | &nbsp; | &nbsp; | -1.876 <br> (0.516) | 1.876 <br> (0.516) | 1.313 <br> (0.116) | &nbsp; |
| $F$ | &nbsp; | 17.51 | 8.22 | 1581 | 1112 | 13.87 |


Of particular interest is the equation for the endogenous regressor education, and the coefficients for the excluded instruments - in this case college. The estimated coefficient equals 0.337 with a small standard error. This implies that growing up near a 4-year college increases average educational attainment by 0.3 years. This seems to be a reasonable magnitude.

Since the structural equation is just-identified with one right-hand-side endogenous variable the ILS/IV estimate for the education coefficient is the ratio of the coefficient estimates for the instrument college in the two equations, e.g. ${0.045} / 0.337=0.13$, implying a $13 {\char"25}$ return to each year of education. This is substantially greater than the 7\% least squares estimate from the first column of Table 12.1. The IV estimates of the full equation are reported in the second column of Table 12.1. One first reaction is surprise that the IV estimate is larger than the OLS estimate. The endogeneity of educational choice should lead to upward bias in the OLS estimator, which predicts that the IV estimate should have been smaller than the OLS estimator. An alternative explanation may be needed. One possibility is heterogeneous education effects (when the education coefficient $\beta$ is heterogenous across individuals). In Section 12.34 we show that in this context the IV estimator picks up this treatment effect for a subset of the population, and this may explain why IV estimation results in a larger estimated coefficient.

Card (1995) also points out that if education is endogenous then so is our measure of experience as it is calculated by subtracting education from age. He suggests that we can use the variables age and age ${ }^{2}$ as instruments for experience and experience ${ }^{2}$. The age variables are exogenous (not choice variables) yet highly correlated with experience and experience ${ }^{2}$. Notice that this approach treats experience ${ }^{2}$ as a variable separate from experience. Indeed, this is the correct approach.

Following this recommendation we now have three endogenous regressors and three instruments. We present the three reduced form equations for the three endogenous regressors in the third through
fifth columns of Table 12.2. It is interesting to compare the equations for education and experience. The two sets of coefficients are simply the sign change of the other with the exception of the coefficient on age. Indeed this must be the case because the three variables are linearly related. Does this cause a problem for 2SLS? Fortunately, no. The fact that the coefficient on age is not simply a sign change means that the equations are not linearly singular. Hence Assumption (12.22) is not violated.

The IV estimates using the three instruments *college*, *age*, and *age*${}^{2}$ for the endogenous regressors *education*, *experience*, and *experience*${}^{2}$ is presented in the third column of Table 12.1. The estimate of the returns to schooling is not affected by this change in the instrument set, but the estimated return to experience profile flattens (the quadratic effect diminishes).

The IV estimator may be calculated in Stata using the `ivregress 2sls` command.

**Referenced equations:**

$$
    \mathop{\mathrm{rank}}\nolimits(\bar{\Gamma})=k . \qquad (12.22)
$$

**Note (addendum).** Mathematical completion: Two exact linear-algebraic identities verify the numerical patterns in `Table 12.2`: (1) *Partitioned ILS/IV ratio in IV(a)*: By the FWL subvector formula (12.32) (`Result (12.8 rank condition and identification of structural parameters from reduced form)`), when $k _ {2} = \ell _ {2} = 1$, $\widehat{\beta} _ {\mathrm{iv},\mathit{edu}} = \widehat{\Gamma} _ {22}^{-1}\widehat{\lambda} _ {2} = \widehat{\lambda} _ {\mathit{college}}/\widehat{\Gamma} _ {\mathit{edu},\mathit{college}}$; using the unrounded `Card1995` estimates ($\widehat{\lambda} _ {\mathit{college}} \approx 0.04463$, $\widehat{\Gamma} _ {\mathit{edu},\mathit{college}} \approx 0.3373$) gives $0.04463/0.3373 \approx 0.1323$, matching `Table 12.1` Column 2 (${0.132}$, whereas dividing the 3-decimal rounded entries ${0.045}/0.337$ gives ${0.1335}$). (2) *Exact sign-reversal and full rank in Columns 3–4 (IV(b))*: Because potential experience is constructed deterministically as $\mathit{exp} _ {i} = \mathit{age} _ {i} - \mathit{edu} _ {i} - 6$ and the 7-variable instrument vector $Z = (1, \mathit{black}, \mathit{south}, \mathit{urban}, \mathit{college}, \mathit{age}, \mathit{age}^{2}/100)^{\prime}$ includes both ${1}$ and $\mathit{age}$ in $\mathop{\mathrm{col}}\nolimits(𝒁)$, linearity of OLS projection $\widehat{\Gamma} = (𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝒀 _ {2}$ forces $\widehat{\Gamma} _ {\mathit{exp}} = e _ {\mathit{age}} - \widehat{\Gamma} _ {\mathit{edu}} - 6e _ {1}$ *identically* in every sample! This explains why every non-constant, non-age slope in Column 4 equals the exact negative of Column 3 (${1.468} = -(-1.468)$, $-0.347 = -0.347$, ${1.876} = -(-1.876){}$) while the `age` coefficient satisfies $-0.061 = 1 - 1.061$! Crucially, because `age` belongs to the *excluded* instrument block $Z _ {2} = (\mathit{college}, \mathit{age}, \mathit{age}^{2}/100)^{\prime}$ rather than $Z _ {1}$, the ${3 \times 3}$ submatrix $\widehat{\Gamma} _ {22}$ satisfies $\widehat{\Gamma} _ {22,\mathit{edu}} + \widehat{\Gamma} _ {22,\mathit{exp}} = (0, 1, 0)^{\prime} \neq 0$, so $\det(\widehat{\Gamma} _ {22}) \neq 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{\bar{\Gamma}}) = 6$ in (12.22) holds without singularity (note that in Stata `Section 12.42`, the `perfect` option is required on `ivregress 2sls` because $\mathit{edu} + \mathit{exp} - \mathit{age} + 6 \equiv 0$ creates an exact linear combination between endogenous regressors and excluded instruments, which Stata flags by default even though $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ holds!).

**Note.** Reports Table 12.2 reduced-form regressions for Card (1995), illustrates ILS/IV division ${0.045}/0.337 = 0.132$, and verifies the exact linear dependency between education and experience reduced forms when age is used as an instrument. Section 12.9 Instrumental Variables Estimator. Source passage: Ch_12/Ch_12.md, lines 504-533; manuscript p. 341-343.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

### Example (12.11 Card college proximity Wald estimate)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.11 Wald estimator)

**Statement.**
We can illustrate using the Card proximity example. If we estimate a simple IV model with no covariates we obtain the estimate $\widehat{\beta} _ {\mathrm{iv}}=0.19$. If we estimate the group-mean of log wages and education based on the instrument college we find

| &nbsp; | near college | not near college | difference |
| :--- | :--- | :--- | :--- |
| log(wage) | 6.311 | 6.156 | 0.155 |
| education | 13.527 | 12.698 | 0.829 |
| ratio | &nbsp; | &nbsp; | 0.19 |

Based on these estimates the Wald estimator of the slope coefficient is $(6.311-6.156) /(13.527-12.698)=$ ${0.155} / 0.829=0.19$, the same as the IV estimator.

**Note (addendum).** Mathematical completion: Numerically, $(6.311 - 6.156)/(13.527 - 12.698) = 0.155/0.829 \approx 0.18697$, which rounds to ${0.19}$ and coincides identically with bivariate IV using $(1, \mathit{college})^{\prime}$ (`Definition (12.11 Wald estimator)`). Notice why this unadjusted Wald estimate (${0.19}$) exceeds the covariate-adjusted IV(a) estimate (${0.132}$ in `Table 12.1`): in `Table 12.2`, growing up near a 4-year college covaries strongly with urban residence and non-southern residence, both of which directly enter the structural wage equation in `Table 12.1` ($\widehat{\beta} _ {\mathit{urban}} = 0.131$, $\widehat{\beta} _ {\mathit{south}} = -0.105$); omitting these included exogenous controls leaves regional wage differentials inside $e$ and violates $\mathop{\mathrm{Cov}}\nolimits(\mathit{college}, e) = 0$.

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
    𝔼\left[Z Z^{\prime}\right] & \gt0  \qquad (12.6)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Two exact algebraic facts illuminate 2SLS(a) in `Table 12.1`: (1) *Collinearity of* $(\mathit{college}, \mathit{public}, \mathit{private})$: In `Card1995`, `nearc4a` (`public`) and `nearc4b` (`private`) partition `nearc4` (`college`) into mutually exclusive indicators ($\mathit{college} _ {i} = \mathit{public} _ {i} + \mathit{private} _ {i}$ for all $i$), so $c^{\prime}Z _ {i} = 0$ identically for $c = (0 _ {k _ {1}}^{\prime}, 1, -1, -1)^{\prime} \neq 0$, giving $c^{\prime}𝔼[ZZ^{\prime}]c = 0$ and violating (12.6). (2) *Linear-combination representation of overidentified 2SLS*: For a single endogenous regressor ($k _ {2} = 1$) after partialling out $Z _ {1}$ via $\widetilde{𝒁} _ {2} = 𝑴 _ {1}𝒁 _ {2} = [\widetilde{𝒛} _ {\mathit{pub}}, \widetilde{𝒛} _ {\mathit{priv}}]$, the 2SLS slope (12.32) equals an affine combination of the two single-instrument IV slopes $\widehat{\beta} _ {\mathrm{iv},\mathit{pub}} = (\widetilde{𝒛} _ {\mathit{pub}}^{\prime}𝒀 _ {1})/(\widetilde{𝒛} _ {\mathit{pub}}^{\prime}𝒀 _ {2}) \approx 0.16$ and $\widehat{\beta} _ {\mathrm{iv},\mathit{priv}} = (\widetilde{𝒛} _ {\mathit{priv}}^{\prime}𝒀 _ {1})/(\widetilde{𝒛} _ {\mathit{priv}}^{\prime}𝒀 _ {2}) \approx 0.27$ (`Example (12.31 Card public versus private single-instrument IV comparison)`), namely $\widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} = \frac{\widehat{\gamma} _ {\mathit{pub}}(\widetilde{𝒛} _ {\mathit{pub}}^{\prime}𝒀 _ {1}) + \widehat{\gamma} _ {\mathit{priv}}(\widetilde{𝒛} _ {\mathit{priv}}^{\prime}𝒀 _ {1})}{\widehat{\gamma} _ {\mathit{pub}}(\widetilde{𝒛} _ {\mathit{pub}}^{\prime}𝒀 _ {2}) + \widehat{\gamma} _ {\mathit{priv}}(\widetilde{𝒛} _ {\mathit{priv}}^{\prime}𝒀 _ {2})} = w _ {\mathit{pub}}\widehat{\beta} _ {\mathrm{iv},\mathit{pub}} + w _ {\mathit{priv}}\widehat{\beta} _ {\mathrm{iv},\mathit{priv}}$ with $w _ {\mathit{pub}} + w _ {\mathit{priv}} = 1$. Because `public` has a much stronger first stage ($\widehat{\gamma} _ {\mathit{pub}} = 0.430$, $t = 5.0$) than `private` ($\widehat{\gamma} _ {\mathit{priv}} = 0.123$, $t = 1.2$ in `Table 12.2` Column 6), $w _ {\mathit{pub}}$ is close to ${1}$, placing $\widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} = 0.161$ right next to $\widehat{\beta} _ {\mathrm{iv},\mathit{pub}} = 0.16$.

**Note.** Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 773-781; manuscript p. 347.

---

[Next part](part_02.md)
