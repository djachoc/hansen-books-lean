[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (Section 20.30 Angrist and Lavy 1999)

**Depends on:** Definition (20.19 clustered series regression and CR1 CR3 variance estimators), Definition (20.22 partially linear series model), Definition (20.26 NPIV model and series 2SLS estimator)

**Statement.**
To illustrate nonparametric instrumental variables in practice we follow Horowitz (2011) by extending the empirical work reported in Angrist and Lavy (1999). Their paper is concerned with measuring the causal effect of the number of students in an elementary school classroom on academic achievement. They address this using a sample of 4067 Israeli $4{ }^{\text {th }}$ and $5^{\text {th }}$ grade classrooms. The dependent variable is the classroom average score on an achievement test. Here we consider the reading score avgverb. The explanatory variables are the number of students in the classroom (classize), the number of students in the grade at the school (enrollment), and a school-level index of students' socioeconomic status that the authors call percent disadvantaged. The variables enrollment and disadvantaged are treated as exogenous but classize is treated as endogenous because wealthier schools may be able to offer smaller class sizes.

The authors suggest the following instrumental variable for classsize. Israeli regulations specify that class sizes must be capped at 40. This means that classize should be perfectly predictable from enrollment. If the regulation is followed a school with up to 40 students will have one classroom in the grade and schools with 41-80 students will have two classrooms. The precise prediction is that classsize equals

$$
    p=\frac{\text { enrollment }}{1+\lfloor 1-\text { enrollment/40 }\rfloor} \qquad (20.42)
$$

where $\lfloor a\rfloor$ is the integer part of $a$. Angrist and Lavy use $p$ as an instrumental variable for classize.

They estimate several specifications. We focus on equation (6) from their Table VII which specifies avgverb as a linear function of classize, disadvantaged, enrollment, grade4, and the interaction of classize and disadvantaged, where grade4 is a dummy indicator for $4{ }^{\text {th }}$ grade classrooms. The equation is estimated by instrumental variables, using $p$ and $p \times$ disadvantaged as instruments. The observations are treated as clustered at the level of the school. Their estimates show a negative and statistically significant impact of classsize on reading test scores.

We are interested in a nonparametric version of their equation. To keep the specification reasonably
parsimonious yet flexible we use the following equation.

$$
    \begin{aligned}
    \text { avgverb } & =\beta _ {1}\left(\frac{\text { classize }}{40}\right)+\beta _ {2}\left(\frac{\text { classize }}{40}\right)^{2}+\beta _ {3}\left(\frac{\text { classize }}{40}\right)^{3} \cr
    & +\beta _ {4}\left(\frac{\text { disadvantaged }}{14}\right)+\beta _ {5}\left(\frac{\text { disadvantaged }}{14}\right)^{2}+\beta _ {6}\left(\frac{\text { disadvantaged }}{14}\right)^{3} \cr
    & +\beta _ {7}\left(\frac{\text { classize }}{40}\right)\left(\frac{\text { disadvantaged }}{14}\right)+\beta _ {8} \text { enrollment }+\beta _ {9} \text { grade } 4+\beta _ {10}+e .
    \end{aligned}
$$

This is a cubic equation in classize and disadvantaged, with a single interaction term, and linear in enrollment and grade4. The cubic in disadvantaged was selected by a delete-cluster cross-validation regression without classize. The cubic in classize was selected to allow for a minimal degree of nonparametric flexibility without overparameterization. The variables classize and disadvantaged were scaled by 40 and 14, respectively, so that the regression is well conditioned. The scaling for classize was selected so that the variable essentially falls in [0, 1] and the scaling for disadvantaged was selected so that its mean is 1.

Table 20.1: Nonparametric Instrumental Variable Regression for Reading Test Score

| &nbsp; | &nbsp; |
| :--- | :--- |
| classize/40 | 34.2 (33.4) |
| (classize/40) $^{2}$ | -61.2 (53.0) |
| (classize/40) ${ }^{3}$ | 29.0 (26.8) |
| disadvantaged/14 | -12.4 (1.7) |
| (disadvantaged/14) ${ }^{2}$ | 3.33 (0.54) |
| (disadvantaged/14) ${ }^{3}$ | -0.377 (0.078) |
| (classize/40)(disadvantaged/14) | 0.81 (1.77) |
| enrollment | 0.015 (0.007) |
| grade 4 | -1.96 (0.16) |
| Intercept | 77.0 (6.9) |

The equation is estimated by 2SLS using $(p / 40),(p / 40)^{2},(p / 40)^{3}$ and $(p / 40) \times($ disadvantaged $/ 14)$ as instruments for the four variables involving classize. The parameter estimates are reported in Table 20.1. The standard errors are clustered at the level of the school. Most of the individual coefficients do not have interpretable meaning, except the positive coefficient on enrollment shows that larger schools achieve slightly higher testscores, and the negative coefficient on grade4 shows that $4^{\text {th }}$ grade students have somewhat lower testscores than $5^{\text {th }}$ grade students.

To obtain a better interpretation of the results we display the estimated regression functions in Figure 20.8. Panel (a) displays the estimated effect of classize on reading test scores. Panel (b) displays the estimated effect of disadvantaged. In both figures the other variables are set at their sample means ${ }^{12}$.

*[Figure 20.8: image not reproduced; see manuscript p. 737.]*
Figure 20.8: Nonparametric Instrumental Variables Estimates of the Effect of Classize and Disadvantaged on Reading Test Scores

In panel (a) we can see that increasing class size decreases the average test score. This is consistent with the results from the linear model estimated by Angrist and Lavy (1999). The estimated effect is remarkably close to linear.

In panel (b) we can see that increasing the percentage of disadvantaged students greatly decreases the average test score. This effect is substantially greater in magnitude than the effect of classsize. The effect also appears to be nonlinear. The effect is precisely estimated with tight pointwise confidence bands.

We can also use the estimated model for hypothesis testing. The question addressed by Angrist and Lavy was whether or not classsize has an effect on test scores. Within the nonparametric model estimated here this hypothesis holds under the linear restriction $ℍ _ {0}: \beta _ {1}=\beta _ {2}=\beta _ {3}=\beta _ {7}=0$. Examining the individual coefficient estimates and standard errors it is unclear if this is a significant effect as none of these four coefficient estimates is statistically different from zero. This hypothesis is better tested by a Wald test (using cluster-robust variance estimates). This statistic is 12.7 which has an asymptotic p-value of 0.013. This suppports the hypothesis that class size has a negative effect on student performance.

We can also use the model to quantify the impact of class size on test scores. Consider the impact of increasing a class from 20 to 40 students. In the above model the predicted impact on test scores is

$$
    \theta=\frac{1}{2} \beta _ {1}+\frac{3}{4} \beta _ {2}+\frac{7}{8} \beta _ {3}+\frac{1}{2} \beta _ {4} .
$$

This is a linear function of the coefficients. The point estimate is $\widehat{\theta}=-2.96$ with a standard error of 1.21. (The point estimate is identical to the difference between the endpoints of the estimated function shown in panel (a).) This is a small but substantive impact.

**Note (printed slip).** Equation (20.42) for Maimonides' rule prints $p = \frac{\text{enrollment}}{1 + \lfloor 1 - \text{enrollment}/40 \rfloor}$, whose denominator vanishes for $\text{enrollment} \in (40, 80]$ (integer enrollments ${41, \ldots, 80}$) and is negative above ${80}$; read $p = \frac{\text{enrollment}}{1 + \lfloor (\text{enrollment} - 1)/40 \rfloor}$, matching the rule stated in the preceding sentence.

**Note (printed slip).** The predicted impact display for increasing class size from ${20}$ to ${40}$ students prints $\theta = \frac{1}{2} \beta _ 1 + \frac{3}{4} \beta _ 2 + \frac{7}{8} \beta _ 3 + \frac{1}{2} \beta _ 4$, using the disadvantaged main-effect coefficient $\beta _ 4$ instead of the interaction coefficient $\beta _ 7$ (evaluated at the unit mean of $\text{disadvantaged}/14$, $\frac{1}{2}\beta _ 1 + \frac{3}{4}\beta _ 2 + \frac{7}{8}\beta _ 3 + \frac{1}{2}\beta _ 7$ reproduces the reported point estimate $-2.96$).

**Note (addendum).** Mathematical completion: Three analytical checks confirm the reported series 2SLS results: (1) With $K = L = 10$ (${6}$ exogenous regressors plus ${4}$ endogenous terms `(classize/40)^j` for $j = 1, 2, 3$ and `(classize/40)(disadvantaged/14)` instrumented by the corresponding ${4}$ functions of $p/40$), the specification is **just-identified**, so series 2SLS coincides algebraically with indirect least squares $\widehat{\beta} _ {10} = (𝒁 _ {10}^{\prime}𝑿 _ {10})^{-1}𝒁 _ {10}^{\prime}𝒀$ (`Definition (20.26 NPIV model and series 2SLS estimator)`), where identification leverages the discontinuous Maimonides jumps of $p(\text{enr}) = \frac{\text{enr}}{1 + \lfloor(\text{enr} - 1)/40\rfloor}$ at $\text{enr} \in \lbrace41, 81, 121, \dots\rbrace$ conditional on smooth linear `enrollment`. (2) Under $ℍ _ {0} : \beta _ {1} = \beta _ {2} = \beta _ {3} = \beta _ {7} = 0$ ($q = 4$ linear restrictions), the school-clustered Wald statistic $W = 12.7$ is referred to $\chi _ {4}^{2}$, whose exact upper-tail probability is $ℙ[\chi _ {4}^{2} \ge 12.7] = (1 + 12.7/2)e^{-12.7/2} \approx 7.35 \times 0.0017467 \approx 0.01284$, matching the reported $p$-value ${0.013}$. (3) Increasing `classize` from ${20}$ ($c _ {1} = 1/2$) to ${40}$ ($c _ {2} = 1$) at the sample mean $\overline{\text{disadvantaged}/14} = 1$ gives $c _ {2} - c _ {1} = 1/2$, $c _ {2}^{2} - c _ {1}^{2} = 3/4$, $c _ {2}^{3} - c _ {1}^{3} = 7/8$, and corrected contrast $\theta = \frac{1}{2}\beta _ {1} + \frac{3}{4}\beta _ {2} + \frac{7}{8}\beta _ {3} + \frac{1}{2}\beta _ {7}$; plugging in the rounded Table 20.1 estimates ($\widehat{\beta} _ {1} = 34.2, \widehat{\beta} _ {2} = -61.2, \widehat{\beta} _ {3} = 29.0, \widehat{\beta} _ {7} = 0.81$) gives ${17.1} - 45.9 + 25.375 + 0.405 = -3.02$, agreeing with the unrounded estimate $\widehat{\theta} = -2.96$ ($\text{SE} = 1.21$, $t = -2.45$).

**Note.** Empirical NPIV application extending Angrist and Lavy (1999) on 4067 Israeli $4^{\text{th}}$ and $5^{\text{th}}$ grade classrooms (following Horowitz, 2011), estimating a cubic series specification in classize and disadvantaged by 2SLS with school-clustered standard errors (Table 20.1 and Figure 20.8). Section 20.30 Example: Angrist and Lavy (1999). Source passage: Ch_20/Ch_20.md, lines 1043-1102; manuscript p. 735-737.

**Note (references).** (1) Angrist, Joshua D. and Victor Lavy (1999): “Using Maimonides’ rule to estimate the effect of class size on scholastic achievement,” *Quarterly Journal of Economics*, 114, 533-575. · [DOI 10.1162/003355399556061](https://doi.org/10.1162/003355399556061) (2) Horowitz, Joel (2011): “Applied nonparametric instrumental variables estimation,” *Econometrica*, 79, 347-394. · [DOI 10.3982/ecta8662](https://doi.org/10.3982/ecta8662)
