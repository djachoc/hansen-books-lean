# Econometrics: Conditional Expectation and Projection, examples

Records of *Econometrics* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Example (2.2 random wage draw)

**Depends on:** Definition (2.2 probability distribution)

**Statement.**
A useful thought experiment is to imagine dialing a telephone number selected at random, and then asking the person who responds to tell us their wage rate. (Assume for simplicity that all workers have equal access to telephones and that the person who answers your call will answer honestly.) In this thought experiment, the wage of the person you have called is a single draw from the distribution $F$ of wages in the population. By making many such phone calls we can learn the full distribution.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 21-21; manuscript p. 12.

---

### Example (2.2 US wage density)

**Depends on:** Definition (2.2 probability density function)

**Statement.**
*[Figure 2.1: image not reproduced; see manuscript p. 13.]*

(a) Wage Density    (b) Log Wage Density
Figure 2.1: Density of Wages and Log Wages

In Figure 2.1(a) we display an estimate ${ }^{1}$ of the probability density function of U.S. wage rates in 2009. We see that the density is peaked around \$15, and most of the probability mass appears to lie between \$10 and \$40. These are ranges for typical wage rates in the U.S. population.

${ }^{1}$ The distribution and density are estimated nonparametrically from the sample of 50,742 full-time non-military wage-earners reported in the March 2009 Current Population Survey. The wage rate is constructed as annual individual wage and salary earnings divided by hours worked.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 31-36, 2156-2156; manuscript p. 13.

---

### Example (2.2 mean and log wages)

**Depends on:** Definition (2.2 expectation)

**Statement.**
The expectation is a convenient measure of central tendency because it is a linear operator and arises naturally in many economic models. A disadvantage of the expectation is that it is not robust ${ }^{3}$ especially in the presence of substantial skewness or thick tails, both which are features of the wage distribution as can be seen in Figure 2.1(a). Another way of viewing this is that $64 \%$ of workers earn less than the mean wage of \$23.90, suggesting that it is incorrect to describe the mean \$23.90 as a "typical" wage rate.

In this context it is useful to transform the data by taking the natural logarithm ${ }^{4}$. Figure 2.1(b) shows the density of log hourly wages $\log(\mathit{wage})$ for the same population. The density of log wages is less skewed and fat-tailed than the density of the level of wages, so its mean

$$
    \mathbb{E}[\log (\mathit{wage})]=2.95
$$

is a better (more robust) measure ${ }^{5}$ of central tendency of the distribution. For this reason, wage regressions typically use log wages as a dependent variable rather than the level of wages.

${ }^{3}$ The expectation is sensitive to pertubations in the tails of the distribution.

${ }^{4}$ Throughout the text, we will use $\log (y)$ or $\log y$ to denote the natural logarithm of $y$.

${ }^{5}$ More precisely, the geometric mean $\exp (\mathbb{E}[\log W])=\$ 19.11$ is a robust measure of central tendency.

**Note (addendum).** Mathematical completion: In Footnote 5, $\exp(2.95) = 19.10595\ldots \approx \$19.11$, and the strict inequality $\exp(\mathbb{E}[\log(\mathit{wage})]) = \$19.11 < \$23.90 = \mathbb{E}[\mathit{wage}]$ is a necessary consequence of `Result (Jensen's Inequality B.27)` applied to strictly convex $g(u) = e^{u}$ for any non-degenerate positive random variable $\mathit{wage} > 0$ with $\mathbb{E}[\mathit{wage}] < \infty$ and $\mathbb{E}\vert\log(\mathit{wage})\vert < \infty$. Moreover, logarithmic transformation exponentially compresses upper tails: if $\mathit{wage} > 0$ satisfies $\mathbb{E}[\mathit{wage}^{\delta}] < \infty$ and $\mathbb{E}[\mathit{wage}^{-\delta}] < \infty$ for any $\delta > 0$ (even with infinite variance $\mathbb{E}[\mathit{wage}^{2}] = \infty$, as in Pareto tails with index $\alpha \in (0, 2]$), then $\mathbb{E}[\vert\log(\mathit{wage})\vert^{r}] < \infty$ for every $r \in (0, \infty)$.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 60-68, 2160-2164; manuscript p. 13-14.

---

### Example (2.3 mean wages by gender)

**Depends on:** Definition (2.2 expectation)

**Statement.**
We saw in Figure 2.1(b) the density of log wages. Is this distribution the same for all workers, or does the wage distribution vary across subpopulations? To answer this question, we can compare wage distributions for different groups – for example, men and women. To investigate, we plot in Figure 2.2(a) the densities of log wages for U.S. men and women. We can see that the two wage densities take similar shapes but the density for men is somewhat shifted to the right.

The values 3.05 and 2.81 are the mean log wages in the subpopulations of men and women workers. They are called the **conditional expectation** (or **conditional mean**) of log wages given gender. We can write their specific values as

$$
    \begin{gathered}
    \mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]=3.05 \cr
    \mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}]=2.81 .
    \end{gathered}
$$

We call these expectations "conditional" as they are conditioning on a fixed value of the variable *gender*. While you might not think of a person's gender as a random variable, it is random from the viewpoint of econometric analysis. If you randomly select an individual, the gender of the individual is unknown and thus random. (In the population of U.S. workers, the probability that a worker is a woman happens to be 43\%.) In observational data, it is most appropriate to view all measurements as random variables, and the means of subpopulations are then conditional means.

It is important to mention at this point that we in no way attribute causality or interpretation to the difference in the conditional expectation of log wages between men and women. There are multiple potential explanations.

As the two densities in Figure 2.2(a) appear similar, a hasty inference might be that there is not a meaningful difference between the wage distributions of men and women. Before jumping to this conclusion let us examine the differences in the distributions more carefully. As we mentioned above, the primary difference between the two densities appears to be their means. This difference equals


$$
    \begin{aligned}
    \mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]-\mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}] & =3.05-2.81 \cr
    & =0.24 . \tag{2.1}
    \end{aligned}
$$

*[Figure 2.2: image not reproduced; see manuscript p. 15.]*

(a) Women and Men    (b) By Gender and Race
Figure 2.2: Log Wage Density by Gender and Race

A difference in expected log wages of 0.24 is often interpreted as an average 24\% difference between the wages of men and women, which is quite substantial. (For a more complete explanation see Section 2.4.)

**Note.** Section 2.3 Conditional Expectation. Source passage: Ch_02/Ch_02.md, lines 74-104; manuscript p. 14-15.

---

### Example (2.3 gender and race gaps)

**Depends on:** Example (2.3 mean wages by gender)

**Statement.**
Consider further splitting the male and female subpopulations by race, dividing the population into whites, Blacks, and other races. We display the log wage density functions of four of these groups in Figure 2.2(b). Again we see that the primary difference between the four density functions is their central tendency.

Focusing on the means of these distributions, Table 2.1 reports the mean log wage for each of the six sub-populations.

Table 2.1: Mean Log Wages by Gender and Race
| &nbsp; | men | women |
| :--- | :--- | :--- |
| white | 3.07 | 2.82 |
| Black | 2.86 | 2.73 |
| other | 3.03 | 2.86 |


Once again we stress that we in no way attribute causality or interpretation to the differences across the entries of the table. The reason why we use these particular sub-populations to illustrate conditional expectation is because differences in economic outcomes between gender and racial groups in the United States (and elsewhere) are widely discussed; part of the role of social science is to carefully document such patterns, and part of its role is to craft models and explanations. Conditional expectations (by themselves) can help in the documentation and description; conditional expectations by themselves are neither a model nor an explanation.

The entries in Table 2.1 are the conditional means of $\log(\mathit{wage})$ given *gender* and *race*. For example

$$
    \mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{white}]=3.07
$$

and

$$
    \mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman},\mathit{race}=\mathit{Black}]=2.73 .
$$

One benefit of focusing on conditional means is that they reduce complicated distributions to a single summary measure, and thereby facilitate comparisons across groups. Because of this simplifying property, conditional means are the primary interest of regression analysis and are a major focus in econometrics.

Table 2.1 allows us to easily calculate average wage differences between groups. For example, we can see that the wage gap between men and women continues after disaggregation by race, as the average gap between white men and white women is 25\%, and that between Black men and Black women is 13\%. We also can see that there is a race gap, as the average wages of Blacks are substantially less than the other race categories. In particular, the average wage gap between white men and Black men is 21\%, and that between white women and Black women is 9\%.

**Note.** Section 2.3 Conditional Expectation. Source passage: Ch_02/Ch_02.md, lines 106-134; manuscript p. 15-16.

---

### Example (2.4 CPS wage comparisons)

**Depends on:** Definition (2.4 geometric means), Result (2.4 percentage differences and logarithms), Example (2.3 mean wages by gender)

**Statement.**
The reason why this latter observation is important is because many econometric equations take the semi-log form

$$
    \begin{aligned}
    & \mathbb{E}[\log Y \mid \mathit{group}=1]=\mu_{1} \cr
    & \mathbb{E}[\log Y \mid \mathit{group}=2]=\mu_{2}
    \end{aligned}
$$

and considerable attention is given to the difference $\mu_{1}-\mu_{2}$. For example, in the previous section we compared the average log wages for men and women and found that the difference is 0.24. In that section we stated that this difference is often interpreted as the average percentage difference. This is not quite right, but is not quite wrong either. What the above calculation shows is that this difference is approximately the percentage difference in the geometric mean. So $\mu_{1}-\mu_{2}$ is an average percentage difference, where "average" refers to geometric rather than arithmetic mean.

To compare different measures of percentage difference see Table 2.2. In the first two columns we report average wages for men and women in the CPS population using four "averages": arithmetic mean, median, geometric mean, and mean log. For both groups the arithmetic mean is higher than the median and geometric mean, and the latter two are similar to one another. This is a common feature of skewed distributions such as the wage distribution. The third column reports the percentage difference between the first two columns (using men's wages as the base). For example, the first entry of 34\% states that the mean wage for men is $34 \%$ higher than the mean wage for women. The next entries show that the median and geometric mean for men is 26\% higher than those for women. The final entry in this column is 100 times the simple difference between the mean log wage, which is $24 \%$. As shown above, the difference in the mean of the log transformation is approximately the percentage difference in the geometric mean, and this approximation is excellent for differences under 10\%.

Table 2.2: Average Wages and Percentage Differences
| &nbsp; | men | women | \% Difference |
| :--- | :--- | :--- | :--- |
| Arithmetic Mean | \$26.80 | \$20.00 | 34\% |
| Median | \$21.14 | \$16.83 | 26\% |
| Geometric Mean | \$21.03 | \$16.64 | 26\% |
| Mean log Wage | 3.05 | 2.81 | 24\% |

**Note (printed slip).** The text says the third column of Table 2.2 is computed “using men's wages as the base”. The entries use women's wages as the base: (26.80 − 20.00)/20.00 = 34%, as the next sentence says (“34% higher than the mean wage for women”). With men's wages as the base the first entry would be 25%.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note that Table 2.2 uses women's wages as the base ($(26.80 - 20.00)/20.00 = 34.0\%$, $(21.14 - 16.83)/16.83 \approx 25.61\%$, $(21.03 - 16.64)/16.64 \approx 26.38\%$), note two exact mathematical relationships across the rows: (1) $\theta_{\text{men}} = \$21.03 < \$26.80$ and $\theta_{\text{women}} = \$16.64 < \$20.00$ reflect strict Jensen's inequality $\exp(\mathbb{E}[\log Y \mid G]) < \mathbb{E}[Y \mid G]$ (`Result (Jensen's Inequality B.27)`); and (2) from the reported geometric means, the unrounded log-mean difference is $\log(21.03) - \log(16.64) \approx 3.04595 - 2.81181 = 0.23414$ (rounded to ${3.05} - 2.81 = 0.24$ in row 4), whose exact exponentiated gap $100(\exp(0.23414) - 1) \approx 26.38\%$ exceeds the linear log difference $23.41\%$ by the second-order convexity remainder $100(e^{\Delta} - 1 - \Delta) \approx 2.97$ percentage points (`Result (2.4 percentage differences and logarithms)`).

**Note.** Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 194-205, 213-219; manuscript p. 17-18.

---

### Example (2.5 education and wages)

**Depends on:** Example (2.3 gender and race gaps)

**Statement.**
An important determinant of wages is education. In many empirical studies economists measure educational attainment by the number of years ${ }^{7}$ of schooling. We will write this variable as *education*.

The conditional expectation of $\log(\mathit{wage})$ given *gender*, *race*, and *education* is a single number for each category. For example

$$
    \mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{white}, \mathit{education}=12]=2.84 .
$$

We display in Figure 2.3 the conditional expectation of $\log(\mathit{wage})$ as a function of *education*, separately for (white) men and women. The plot is quite revealing. We see that the conditional expectation is increasing in years of education, but at a different rate for schooling levels above and below nine years. Another striking feature of Figure 2.3 is that the gap between men and women is roughly constant for all education levels. As the variables are measured in logs this implies a constant average percentage gap between men and women regardless of educational attainment.

*[Figure 2.3: image not reproduced; see manuscript p. 18.]*
Figure 2.3: Expected Log Wage as a Function of Education

${ }^{7}$ Here, *education* is defined as years of schooling beyond kindergarten. A high school graduate has $\mathit{education}=12$, a college graduate has $\mathit{education}=16$, a Master's degree has $\mathit{education}=18$, and a professional degree (medical, law or PhD) has $\mathit{education}=20$.

**Note.** Section 2.5 Conditional Expectation Function. Source passage: Ch_02/Ch_02.md, lines 211-211, 222-231, 2168-2168; manuscript p. 17-18.

---

### Example (2.6 wages and experience)

**Depends on:** Definition (2.6 conditional density), Definition (2.6 conditional expectation from a density)

**Statement.**
As an example, take $Y=\log(\mathit{wage})$ and $X=\mathit{experience}$, the latter the number of years of potential labor market experience ${ }^{8}$. The contours of their joint density are plotted in Figure 2.4(a) for the population of white men with 12 years of education.

For example, take the density contours in Figure 2.4(a) and slice through the contour plot at a specific value of *experience*, and then renormalize the slice so that it is a proper density. This gives us the conditional density of $\log(\mathit{wage})$ for white men with 12 years of education and this level of experience. We do this for three levels of *experience* (5, 10, and 25 years), and plot these densities in Figure 2.4(b). We can see that the distribution of wages shifts to the right and becomes more diffuse as experience increases.

*[Figure 2.4: image not reproduced; see manuscript p. 20.]*

(a) Joint Density of Log Wage and Experience    (b) Conditional Density of Log Wage given Experience
Figure 2.4: Log Wage and Experience

In Figure 2.4(a) the CEF of $\log(\mathit{wage})$ given *experience* is plotted as the solid line. We can see that the CEF is a smooth but nonlinear function. The CEF is initially increasing in *experience*, flattens out around $\mathit{experience}=30$, and then decreases for high levels of experience.

${ }^{8}$ As there is no direct measure for experience, we instead define *experience* as $\mathit{age}-\mathit{education}-6$

**Note.** Section 2.6 Continuous Variables. Source passage: Ch_02/Ch_02.md, lines 266-266, 281-281, 283-286, 299-299, 2170-2170; manuscript p. 19-20.

---

### Example (2.7 gender weighted average)

**Depends on:** Theorem 2.1, Example (2.3 mean wages by gender)

**Statement.**
Going back to our investigation of average log wages for men and women, the simple law states that

$$
    \begin{aligned}
    & \mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}] \mathbb{P}[\mathit{gender}=\mathit{man}] \cr
    & +\mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}] \mathbb{P}[\mathit{gender}=\mathit{woman}] \cr
    & =\mathbb{E}[\log (\mathit{wage})] .
    \end{aligned}
$$

Or numerically,

$$
    3.05 \times 0.57+2.81 \times 0.43=2.95 \text {. }
$$

**Note (addendum).** Mathematical completion: The identity relies on $\{\mathit{gender} = \mathit{man}\}$ and $\{\mathit{gender} = \mathit{woman}\}$ forming a measurable binary partition of the worker population (${0.57} + 0.43 = 1.00$), and the numerical display rounds $3.05 \times 0.57 + 2.81 \times 0.43 = 1.7385 + 1.2083 = 2.9468$ to two decimal places (${2.95}$).

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 324-338; manuscript p. 21.

---

### Example (2.7 race weighted average)

**Depends on:** Theorem 2.2, Example (2.3 gender and race gaps)

**Statement.**
As an example

$$
    \begin{aligned}
    & \mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{white}] \mathbb{P}[\mathit{race}=\mathit{white} \mid \mathit{gender}=\mathit{man}] \cr
    & +\mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{Black}] \mathbb{P}[\mathit{race}=\mathit{Black} \mid \mathit{gender}=\mathit{man}] \cr
    & +\mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{other}] \mathbb{P}[\mathit{race}=\mathit{other} \mid \mathit{gender}=\mathit{man}] \cr
    & =\mathbb{E}[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]
    \end{aligned}
$$

or numerically

$$
    3.07 \times 0.84+2.86 \times 0.08+3.03 \times 0.08=3.05 \text {. }
$$

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 351-366; manuscript p. 21.

---

### Example (2.8 error and experience)

**Depends on:** Definition (2.8 mean independence), Definition (2.8 CEF error)

**Statement.**
As an example, the contours of the joint density of the regression error $e$ and *experience* are plotted in Figure 2.5 for the same population as Figure 2.4. Notice that the shape of the conditional distribution varies with the level of *experience*.

*[Figure 2.5: image not reproduced; see manuscript p. 23.]*
Figure 2.5: Joint Density of Regression Error and Experience

**Note.** Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 444-447; manuscript p. 23.

---

### Example (2.8 dependent normal product)

**Depends on:** Definition (2.8 mean independence)

**Statement.**
As a simple example of a case where $X$ and $e$ are mean independent yet dependent let $e=X u$ where $X$ and $u$ are independent $\mathrm{N}(0,1)$. Then conditional on $X$ the error $e$ has the distribution $\mathrm{N}\left(0, X^{2}\right)$. Thus $\mathbb{E}[e \mid X]=0$ and $e$ is mean independent of $X$, yet $e$ is not fully independent of $X$. Mean independence does not imply full independence.

**Note (addendum).** Mathematical completion: Rigorous verification of all three properties for independent $X, u \sim \mathrm{N}(0, 1)$ and $e = X u$: (1) conditional on $X = x$, $xu \sim \mathrm{N}(0, x^{2})$ for $x \ne 0$ (`hansen_2022_probabilitystatistics :: Theorem 5.1`) and equals the degenerate point mass $\delta_{0} = \mathrm{N}(0, 0)$ at $x = 0$; (2) by `hansen_2022_probabilitystatistics :: Theorem 4.5`, $\mathbb{E}\vert e\vert = \mathbb{E}\vert X\vert\,\mathbb{E}\vert u\vert = 2/\pi < \infty$, so `Theorem 2.3` and `Davidson (1994, Corollary 10.23)` give $\mathbb{E}[e \mid X] = X\mathbb{E}[u \mid X] = X\mathbb{E}[u] = 0$ $\mathbb{P}$-a.s.; and (3) $e$ and $X$ fail statistical independence because $\operatorname{cov}(X^{2}, e^{2}) = \mathbb{E}[X^{4}u^{2}] - \mathbb{E}[X^{2}]\mathbb{E}[X^{2}u^{2}] = 3 \cdot 1 - 1 \cdot 1 = 2 \ne 0$ (`hansen_2022_probabilitystatistics :: Theorem 5.4`), contradicting `hansen_2022_probabilitystatistics :: Theorem 4.7` and `hansen_2022_probabilitystatistics :: Theorem 4.8`.

**Note.** Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 449-449; manuscript p. 23-24.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (2.12 wage dispersion by gender)

**Depends on:** Definition (2.12 conditional standard deviation)

**Statement.**
As an example of how the conditional variance depends on observables, compare the conditional log wage densities for men and women displayed in Figure 2.2. The difference between the densities is not purely a location shift but is also a difference in spread. Specifically, we can see that the density for men's log wages is somewhat more spread out than that for women, while the density for women's wages is somewhat more peaked. Indeed, the conditional standard deviation for men's wages is 3.05 and that for women is 2.81 . So while men have higher average wages they are also somewhat more dispersed.

**Note (addendum).** The text gives the conditional standard deviations of log wages as 3.05 for men and 2.81 for women. These are the numbers that Section 2.3 and Table 2.2 report as the mean log wages of men and women, and they are far too large to be standard deviations of the densities in Figure 2.2, almost all of whose mass lies between 1 and 5. Treat the two values as a printed slip; the chapter does not report the actual standard deviations.

**Note.** Figure 2.2 in Section 2.3 gives the two estimated log wage densities. Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 578-578; manuscript p. 26.

---

### Example (2.12 education and variance decomposition)

**Depends on:** Theorem 2.8

**Statement.**
For example, if $X$ is education level, then the first term is the expected variance of the conditional expectation by education level. The second term is the variance after controlling for education.

**Note (printed slip).** The text describes the first term of Theorem 2.8 as “the expected variance of the conditional expectation by education level” and the second as “the variance after controlling for education”. In the identity var[Y] = E[var[Y &#124; X]] + var[E[Y &#124; X]] the first term is the expected variance of Y within education levels (the within-group variance) and the second is the variance across education levels of the conditional mean (the across-group variance).

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 589-589; manuscript p. 27.

---

### Example (2.14 holding wage regressors fixed)

**Depends on:** Definition (2.14 regression derivative)

**Statement.**
For example, in a regression of wages on education, experience, race and gender, the regression derivative with respect to education shows the marginal effect of education on expected wages, holding constant experience, race, and gender. But it does not hold constant an individual's unobservable characteristics (such as ability), nor variables not included in the regression (such as the quality of education).

**Note.** Section 2.14 Regression Derivative. Source passage: Ch_02/Ch_02.md, lines 702-702; manuscript p. 29.

---

### Example (2.16 quadratic conditional mean)

**Depends on:** Definition (2.15 linear CEF model), Definition (2.14 regression derivative)

**Statement.**
For example, suppose we have two scalar variables $X_{1}$ and $X_{2}$. The CEF could take the quadratic form

$$
    m\left(x_{1}, x_{2}\right)=x_{1} \beta_{1}+x_{2} \beta_{2}+x_{1}^{2} \beta_{3}+x_{2}^{2} \beta_{4}+x_{1} x_{2} \beta_{5}+\beta_{6} . \tag{2.14}
$$

This equation is quadratic in the regressors $\left(x_{1}, x_{2}\right)$ yet linear in the coefficients $\beta=\left(\beta_{1}, \ldots, \beta_{6}\right)^{\prime}$. We still call (2.14) a linear CEF because it is a linear function of the coefficients. At the same time, it has nonlinear effects because it is nonlinear in the underlying variables $x_{1}$ and $x_{2}$. The key is to understand that (2.14) is quadratic in the variables $\left(x_{1}, x_{2}\right)$ yet linear in the coefficients $\beta$.

To simplify the expression we define the transformations $x_{3}=x_{1}^{2}, x_{4}=x_{2}^{2}, x_{5}=x_{1} x_{2}$, and $x_{6}=1$, and redefine the regressor vector as $x=\left(x_{1}, \ldots, x_{6}\right)^{\prime}$. With this redefinition, $m\left(x_{1}, x_{2}\right)=x^{\prime} \beta$ which is linear in $\beta$. For most econometric purposes (estimation and inference on $\beta$ ) the linearity in $\beta$ is all that is important.

An exception is in the analysis of regression derivatives. In nonlinear equations such as (2.14) the regression derivative should be defined with respect to the original variables not with respect to the transformed variables. Thus

$$
    \begin{aligned}
    & \frac{\partial}{\partial x_{1}} m\left(x_{1}, x_{2}\right)=\beta_{1}+2 x_{1} \beta_{3}+x_{2} \beta_{5} \cr
    & \frac{\partial}{\partial x_{2}} m\left(x_{1}, x_{2}\right)=\beta_{2}+2 x_{2} \beta_{4}+x_{1} \beta_{5} .
    \end{aligned}
$$

We see that in the model (2.14), the regression derivatives are not a simple coefficient, but are functions of several coefficients plus the levels of $\left(x_{1}, x_{2}\right)$. Consequently it is difficult to interpret the coefficients individually. It is more useful to interpret them as a group.

**Note (addendum).** Mathematical completion: Expressing (2.14) as $m(x_{1}, x_{2}) = x^{\prime}\beta$ on the lifted vector $x = (x_{1}, x_{2}, x_{1}^{2}, x_{2}^{2}, x_{1}x_{2}, 1)^{\prime} \in \mathbb{R}^{6}$ requires fourth moments $\mathbb{E}[X_{1}^{4}] < \infty$ and $\mathbb{E}[X_{2}^{4}] < \infty$ for $\mathbb{E}\Vert x\Vert^{2} < \infty$ in `Assumption 2.1` (since $x_{1}^{2}x_{2}^{2} \le \frac{1}{2}(x_{1}^{4} + x_{2}^{4})$), and $\mathbb{E}[xx^{\prime}] > 0$ requires the joint support of $(X_{1}, X_{2})$ in $\mathbb{R}^{2}$ not to lie $\mathbb{P}$-almost surely on any algebraic conic $c_{1}x_{1} + c_{2}x_{2} + c_{3}x_{1}^{2} + c_{4}x_{2}^{2} + c_{5}x_{1}x_{2} + c_{6} = 0$ with $(c_{1}, \ldots, c_{6}) \ne 0$ (for example, if $X_{1} \in \{0, 1\}$ is binary, $X_{1}^{2} - X_{1} = 0$ makes $\mathbb{E}[xx^{\prime}]$ singular).

**Note.** Section 2.16 Linear CEF with Nonlinear Effects. Source passage: Ch_02/Ch_02.md, lines 772-791; manuscript p. 31.

---

### Example (2.17 recoding a gender indicator)

**Depends on:** Definition (2.17 dummy variable), Definition (2.15 linear CEF model)

**Statement.**
Consider the simple case of a single binary regressor. In this case the conditional expectation can only take two distinct values. For example,

$$
    \mathbb{E}[Y \mid \mathit{gender}]=\left\{\begin{array}{ccc}
    \mu_{0} & \text { if } & \mathit{gender}=\mathit{man} \cr
    \mu_{1} & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right.
$$

To facilitate a mathematical treatment we record dummy variables with the values $\{0,1\}$. For example

$$
    X_{1}=\left\{\begin{array}{ccc}
    0 & \text { if } & \mathit{gender}=\mathit{man} \cr
    1 & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right. \tag{2.15}
$$

Given this notation we write the conditional expectation as a linear function of the dummy variable $X_{1}$. Thus $\mathbb{E}\left[Y \mid X_{1}\right]=\beta_{1} X_{1}+\beta_{2}$ where $\beta_{1}=\mu_{1}-\mu_{0}$ and $\beta_{2}=\mu_{0}$. In this simple regression equation the intercept $\beta_{2}$ is equal to the conditional expectation of $Y$ for the $X_{1}=0$ subpopulation (men) and the slope $\beta_{1}$ is equal to the difference in the conditional expectations between the two subpopulations.

Alternatively, we could have defined $X_{1}$ as

$$
    X_{1}=\left\{\begin{array}{ccc}
    1 & \text { if } & \mathit{gender}=\mathit{man} \cr
    0 & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right. \tag{2.16}
$$

In this case, the regression intercept is the expectation for women (rather than for men) and the regression slope has switched signs. The two regressions are equivalent but the interpretation of the coefficients has changed. Therefore it is always important to understand the precise definitions of the variables, and illuminating labels are helpful. For example, labelling $X_{1}$ as "gender" does not help distinguish between definitions (2.15) and (2.16). Instead, it is better to label $X_{1}$ as "women" or "female" if definition (2.15) is used, or as "men" or "male" if (2.16) is used.

**Note (addendum).** Mathematical completion: Writing $X_{1} = \mathbb{1}\{\mathit{gender} = \mathit{woman}\}$ in (2.15) and $\tilde{X}_{1} = 1 - X_{1} = \mathbb{1}\{\mathit{gender} = \mathit{man}\}$ in (2.16), the augmented regressor vectors are related by the nonsingular involutory transformation $\binom{\tilde{X}_{1}}{1} = \bigl[\begin{smallmatrix}-1 & 1\cr 0 & 1\end{smallmatrix}\bigr]\binom{X_{1}}{1}$, transforming $(\beta_{1}, \beta_{2})^{\prime} = (\mu_{1} - \mu_{0}, \mu_{0})^{\prime}$ into $(\tilde{\beta}_{1}, \tilde{\beta}_{2})^{\prime} = \bigl[\begin{smallmatrix}-1 & 0\cr 1 & 1\end{smallmatrix}\bigr](\beta_{1}, \beta_{2})^{\prime} = (\mu_{0} - \mu_{1}, \mu_{1})^{\prime}$; both design matrices have determinant $\det\mathbb{E}[XX^{\prime}] = \operatorname{var}[X_{1}] = p(1 - p)$ ($p := \mathbb{P}[X_{1} = 1]$) and satisfy `Assumption 2.1` part 3 if and only if ${0} < p < 1$ (and $\mathbb{E}\vert Y\vert < \infty$ defines $\mu_{0}, \mu_{1}$).

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 801-830; manuscript p. 31-32.

---

### Example (2.17 gender and marital status)

**Depends on:** Definition (2.17 dummy variable), Example (2.17 recoding a gender indicator), Definition (2.15 linear CEF model)

**Statement.**
Now suppose we have two dummy variables $X_{1}$ and $X_{2}$. For example, $X_{2}=1$ if the person is married, else $X_{2}=0$. The conditional expectation given $X_{1}$ and $X_{2}$ takes at most four possible values:

$$
    \mathbb{E}\left[Y \mid X_{1}, X_{2}\right]=\left\{\begin{array}{lll}
    \mu_{00} & \text { if } & X_{1}=0 \text { and } X_{2}=0 \quad \text { (unmarried men) } \cr
    \mu_{01} & \text { if } & X_{1}=0 \text { and } X_{2}=1 \quad \text { (married men) } \cr
    \mu_{10} & \text { if } & X_{1}=1 \text { and } X_{2}=0 \quad \text { (unmarried women) } \cr
    \mu_{11} & \text { if } & X_{1}=1 \text { and } X_{2}=1 \quad \text { (married women). }
    \end{array}\right.
$$

In this case we can write the conditional mean as a linear function of $X, X_{2}$ and their product $X_{1} X_{2}$ :

$$
    \mathbb{E}\left[Y \mid X_{1}, X_{2}\right]=\beta_{1} X_{1}+\beta_{2} X_{2}+\beta_{3} X_{1} X_{2}+\beta_{4}
$$

where $\beta_{1}=\mu_{10}-\mu_{00}, \beta_{2}=\mu_{01}-\mu_{00}, \beta_{3}=\mu_{11}-\mu_{10}-\mu_{01}+\mu_{00}$, and $\beta_{4}=\mu_{00}$.

We can view the coefficient $\beta_{1}$ as the effect of gender on expected log wages for unmarried wage earners, the coefficient $\beta_{2}$ as the effect of marriage on expected log wages for men wage earners, and the coefficient $\beta_{3}$ as the difference between the effects of marriage on expected log wages among women and among men. Alternatively, it can also be interpreted as the difference between the effects of gender on expected log wages among married and non-married wage earners. Both interpretations are equally valid. We often describe $\beta_{3}$ as measuring the **interaction** between the two dummy variables, or the **interaction effect**, and describe $\beta_{3}=0$ as the case when the interaction effect is zero.

In this setting we can see that the CEF is linear in the three variables $\left(X_{1}, X_{2}, X_{1} X_{2}\right)$. To put the model in the framework of Section 2.15 we define the regressor $X_{3}=X_{1} X_{2}$ and the regressor vector as

$$
    X=\left(\begin{array}{c}
    X_{1} \cr
    X_{2} \cr
    X_{3} \cr
    1
    \end{array}\right) .
$$

So while we started with two dummy variables, the number of regressors (including the intercept) is four.

**Note (printed slip).** The sentence after the four-case display prints “a linear function of X, X₂ and their product X₁X₂”. Read X₁, X₂ and their product X₁X₂.

**Note (addendum).** Mathematical completion: Evaluating $\beta_{4} + \beta_{1}x_{1} + \beta_{2}x_{2} + \beta_{3}x_{1}x_{2}$ at the four points $(0, 0), (1, 0), (0, 1), (1, 1)$ gives $(\mu_{00}, \mu_{10}, \mu_{01}, \mu_{11})^{\prime} = \boldsymbol{L}(\beta_{4}, \beta_{1}, \beta_{2}, \beta_{3})^{\prime}$ with unit lower-triangular matrix $\boldsymbol{L}$ ($\det\boldsymbol{L} = 1$), whose exact inverse yields $\beta_{4} = \mu_{00}$, $\beta_{1} = \mu_{10} - \mu_{00}$, $\beta_{2} = \mu_{01} - \mu_{00}$, and the difference-in-differences interaction $\beta_{3} = (\mu_{11} - \mu_{01}) - (\mu_{10} - \mu_{00}) = (\mu_{11} - \mu_{10}) - (\mu_{01} - \mu_{00})$; moreover, $\mathbb{E}[XX^{\prime}] > 0$ holds (uniquely identifying $\beta_{1}, \ldots, \beta_{4}$ under $\mathbb{E}\vert Y\vert < \infty$) if and only if all four cells have strictly positive probability $\mathbb{P}[X_{1} = j, X_{2} = \ell] > 0$ for $(j, \ell) \in \{0, 1\}^{2}$.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 832-864; manuscript p. 32.

---

### Example (2.17 three race categories)

**Depends on:** Definition (2.17 dummy variable), Definition (2.15 linear CEF model)

**Statement.**
We started this section by saying that the conditional expectation is linear whenever all regressors take only a finite number of possible values. How can we see this? Take a **categorical** variable, such as *race*. For example, we earlier divided *race* into three categories. We can record categorical variables using numbers to indicate each category, for example

$$
    X_{3}=\left\{\begin{array}{lll}
    1 & \text { if } & \mathit{white} \cr
    2 & \text { if } & \mathit{Black} \cr
    3 & \text { if } & \mathit{other.}
    \end{array}\right.
$$

When doing so, the values of $X_{3}$ have no meaning in terms of magnitude, they simply indicate the relevant category.

When the regressor is categorical the conditional expectation of $Y$ given $X_{3}$ takes a distinct value for each possibility:

$$
    \mathbb{E}\left[Y \mid X_{3}\right]=\left\{\begin{array}{lll}
    \mu_{1} & \text { if } & X_{3}=1 \cr
    \mu_{2} & \text { if } & X_{3}=2 \cr
    \mu_{3} & \text { if } & X_{3}=3 .
    \end{array}\right.
$$

This is not a linear function of $X_{3}$ itself, but it can be made a linear function by constructing dummy variables for two of the three categories. For example

$$
    \begin{aligned}
    & X_{4}=\left\{\begin{array}{llc}
    1 & \text { if } & \mathit{Black} \cr
    0 & \text { if } & \mathit{not\nobreakspace Black}
    \end{array}\right. \cr
    & X_{5}=\left\{\begin{array}{llc}
    1 & \text { if } & \mathit{other} \cr
    0 & \text { if } & \mathit{not\nobreakspace other} .
    \end{array}\right.
    \end{aligned}
$$

In this case, the categorical variable $X_{3}$ is equivalent to the pair of dummy variables $\left(X_{4}, X_{5}\right)$. The explicit relationship is

$$
    X_{3}=\left\{\begin{array}{lll}
    1 & \text { if } & X_{4}=0 \text { and } X_{5}=0 \cr
    2 & \text { if } & X_{4}=1 \text { and } X_{5}=0 \cr
    3 & \text { if } & X_{4}=0 \text { and } X_{5}=1 .
    \end{array}\right.
$$

Given these transformations, we can write the conditional expectation of $Y$ as a linear function of $X_{4}$ and $X_{5}$

$$
    \mathbb{E}\left[Y \mid X_{3}\right]=\mathbb{E}\left[Y \mid X_{4}, X_{5}\right]=\beta_{1} X_{4}+\beta_{2} X_{5}+\beta_{3} .
$$

We can write the CEF as either $\mathbb{E}\left[Y \mid X_{3}\right]$ or $\mathbb{E}\left[Y \mid X_{4}, X_{5}\right]$ (they are equivalent), but it is only linear as a function of $X_{4}$ and $X_{5}$.

This setting is similar to the case of two dummy variables, with the difference that we have not included the interaction term $X_{4} X_{5}$. This is because the event $\left\{X_{4}=1\right.$ and $\left.X_{5}=1\right\}$ is empty by construction, so $X_{4} X_{5}=0$ by definition.

**Note (addendum).** Mathematical completion: Because $\Phi(x_{3}) := (\mathbb{1}\{x_{3} = 2\}, \mathbb{1}\{x_{3} = 3\})$ maps $\{1, 2, 3\}$ bijectively onto $\{(0, 0), (1, 0), (0, 1)\}$ with Borel inverse $x_{3} = 1 + x_{4} + 2x_{5}$, the generated sub-$\sigma$-algebras coincide ($\sigma(X_{3}) = \sigma(X_{4}, X_{5})$ by Davidson (1994, Theorem 10.4)), proving $\mathbb{E}[Y \mid X_{3}] = \mathbb{E}[Y \mid X_{4}, X_{5}]$ $\mathbb{P}$-almost surely whenever $\mathbb{E}\vert Y\vert < \infty$, with $\beta_{3} = \mu_{1}$, $\beta_{1} = \mu_{2} - \mu_{1}$, and $\beta_{2} = \mu_{3} - \mu_{1}$. Note also the *dummy-variable trap*: including a third category indicator $X_{6} := \mathbb{1}\{X_{3} = 1\}$ alongside $(X_{4}, X_{5}, 1)^{\prime}$ violates `Assumption 2.1` part 3 because $X_{4} + X_{5} + X_{6} - 1 = 0$ identically, whereas $(X_{4}, X_{5}, 1)^{\prime}$ has positive definite design matrix if and only if $\mathbb{P}[X_{3} = j] > 0$ for all $j \in \{1, 2, 3\}$.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 882-937; manuscript p. 33.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (Section 2.19 Illustrations of Best Linear Predictor)

**Depends on:** Definition 2.5, Definition (2.15 linear CEF model)

**Statement.**
We illustrate the best linear predictor (projection) using three log wage equations introduced in earlier sections.

For our first example, we consider a model with the two dummy variables for gender and race similar to Table 2.1. As we learned in Section 2.17, the entries in this table can be equivalently expressed by a linear CEF. For simplicity, let's consider the CEF of $\log(\mathit{wage})$ as a function of *Black* and *female*.

$$
    \mathbb{E}[\log (\mathit{wage}) \mid \mathit{Black},\mathit{female}]=-0.20 \mathit{Black}-0.24 \mathit{female}+0.10 \mathit{Black} \times \mathit{female}+3.06 . \tag{2.34}
$$

This is a CEF as the variables are binary and all interactions are included.

Now consider a simpler model omitting the interaction effect. This is the linear projection on the variables *Black* and *female*

$$
    \mathscr{P}[\log (\mathit{wage}) \mid \mathit{Black},\mathit{female}]=-0.15 \mathit{Black}-0.23 \mathit{female}+3.06 . \tag{2.35}
$$

What is the difference? The full CEF (2.34) shows that the race gap is differentiated by gender: it is 20\% for Black men (relative to non-Black men) and 10\% for Black women (relative to non-Black women). The projection model (2.35) simplifies this analysis, calculating an average 15\% wage gap for Black wage earners, ignoring the role of gender. Notice that this is despite the fact that *gender* is included in (2.35).

*[Figure 2.6: image not reproduced; see manuscript p. 39.]*

(a) Projections onto Education

(b) Projections onto Experience
Figure 2.6: Projections of Log Wage onto Education and Experience

For our second example we consider the CEF of log wages as a function of years of education for white men which was illustrated in Figure 2.3 and is repeated in Figure 2.6(a). Superimposed on the figure are two projections. The first (given by the dashed line) is the linear projection of log wages on years of education

$$
    \mathscr{P}[\log (\mathit{wage}) \mid \mathit{education}]=0.11 \mathit{education}+1.5 .
$$

This simple equation indicates an average 11\% increase in wages for every year of education. An inspection of the Figure shows that this approximation works well for $\mathit{education}\geq 9$, but under-predicts for individuals with lower levels of education. To correct this imbalance we use a linear spline equation which allows different rates of return above and below 9 years of education:

$$
    \begin{aligned}
    & \mathscr{P}[\log (\mathit{wage}) \mid \mathit{education},(\mathit{education}-9) \times \mathbb{1}\{\mathit{education}>9\}] \cr
    & =0.02 \mathit{education}+0.10 \times(\mathit{education}-9) \times \mathbb{1}\{\mathit{education}>9\}+2.3 .
    \end{aligned}
$$

This equation is displayed in Figure 2.6(a) using the solid line, and appears to fit much better. It indicates a 2\% increase in mean wages for every year of education below 9, and a 12\% increase in mean wages for every year of education above 9. It is still an approximation to the conditional mean but it appears to be fairly reasonable.

For our third example we take the CEF of log wages as a function of years of experience for white men with 12 years of education, which was illustrated in Figure 2.4 and is repeated as the solid line in Figure 2.6(b). Superimposed on the figure are two projections. The first (given by the dot-dashed line) is the linear projection on experience

$$
    \mathscr{P}[\log (\mathit{wage}) \mid \mathit{experience}]=0.011 \mathit{experience}+2.5
$$

and the second (given by the dashed line) is the linear projection on experience and its square

$$
    \mathscr{P}[\log (\mathit{wage}) \mid \mathit{experience}]=0.046 \mathit{experience}-0.0007 \mathit{experience}^{2}+2.3 .
$$

It is fairly clear from an examination of Figure 2.6(b) that the first linear projection is a poor approximation. It over-predicts wages for young and old workers, under-predicts for the rest, and misses the strong downturn in expected wages for older wage-earners. The second projection fits much better. We can call this equation a **quadratic projection** because the function is quadratic in *experience*.

**Note (addendum).** Mathematical completion: Three analytical points clarify the three empirical projections: (1) *Omitted interaction in (2.34) vs (2.35)*: By `Result (2.24 omitted variable bias)`, omitting $X_{3} := \mathit{Black} \times \mathit{female}$ (whose CEF slope in (2.34) is $\beta_{3} = +0.10$) shifts the coefficient vector on $(\mathit{Black}, \mathit{female}, 1)^{\prime}$ by $\Gamma_{12}\beta_{3}$, where $\Gamma_{12}$ projects $\mathit{Black} \times \mathit{female}$ linearly onto $(\mathit{Black}, \mathit{female}, 1)^{\prime}$, weighting the gender-specific race gaps ($-0.20$ for men, $-0.10$ for women) into $-0.15$. (2) *Continuity and kink of the linear spline*: Writing $s = \mathit{education}$ and $(s - 9)_{+} := (s - 9)\mathbb{1}\{s > 9\}$, the spline $0.02s + 0.10(s - 9)_{+} + 2.3$ is continuous at the knot $s = 9$ (both one-sided limits equal ${2.48}$) with piecewise-constant slope ${0.02}$ for $s < 9$ and ${0.02} + 0.10 = 0.12$ for $s > 9$ (non-differentiable at $s = 9$). (3) *Quadratic projection notation*: The display $\mathscr{P}[\log(\mathit{wage}) \mid \mathit{experience}] = 0.046\,\mathit{experience} - 0.0007\,\mathit{experience}^{2} + 2.3$ is shorthand for the linear projection $\mathscr{P}[\log(\mathit{wage}) \mid \mathit{experience},\, \mathit{experience}^{2},\, 1]$ onto the three-dimensional quadratic basis, attaining its concave maximum at $\mathit{experience}^{*} = \frac{0.046}{2 \times 0.0007} = \frac{230}{7} \approx 32.86$ years.

**Note.** Section 2.19 Illustrations of Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1191-1245; manuscript p. 38-40.

---

### Example (2.24 education and ability)

**Depends on:** Result (2.24 omitted variable bias)

**Statement.**
For example, suppose $Y$ is log wages, $X_{1}$ is education, and $X_{2}$ is intellectual ability. It seems reasonable to suppose that education and intellectual ability are positively correlated (highly able individuals attain higher levels of education) which means $\Gamma_{12}>0$. It also seems reasonable to suppose that conditional on education, individuals with higher intelligence will earn higher wages on average, so that $\beta_{2}>0$. This implies that $\Gamma_{12} \beta_{2}>0$ and $\gamma_{1}=\beta_{1}+\Gamma_{12} \beta_{2}>\beta_{1}$. Therefore, it seems reasonable to expect that in a regression of wages on education with intelligence omitted (as the latter is not measured), the coefficient on education is higher than in a regression where intelligence is included. In other words, in this context the omitted variable biases the regression coefficient upwards. It is possible, for example, that $\beta_{1}=0$ so that education has no direct effect on wages yet $\gamma_{1}=\Gamma_{12} \beta_{2}>0$ meaning that the regression coefficient on education alone is positive, but is a consequence of the unmodeled correlation between education and intellectual ability.

**Note.** Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1451-1451; manuscript p. 43.

---

### Example (2.24 three nested projections)

**Depends on:** Result (2.22 regression coefficient sub-vectors), Result (2.24 omitted variable bias)

**Statement.**
Unfortunately, the above simple characterization of omitted variable bias does not immediately carry over to more complicated settings, as discovered by Luca, Magnus, and Peracchi (2018). For example, suppose we compare three nested projections

$$
    \begin{aligned}
    & Y=X_{1}^{\prime} \gamma_{1}+u_{1} \cr
    & Y=X_{1}^{\prime} \delta_{1}+X_{2}^{\prime} \delta_{2}+u_{2} \cr
    & Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+X_{3}^{\prime} \beta_{3}+e .
    \end{aligned}
$$

We can call them short, medium, and long regressions. Suppose that the parameter of interest is $\beta_{1}$ in the long regression. We are interested in the consequences of omitting $X_{3}$ when estimating the medium regression, and of omitting both $X_{2}$ and $X_{3}$ when estimating the short regression. In particular we are interested in the question: Is it better to estimate the short or medium regression, given that both omit $X_{3}$ ? Intuition suggests that the medium regression should be "less biased" but it is worth investigating in greater detail. By similar calculations to those above, we find that

$$
    \begin{aligned}
    & \gamma_{1}=\beta_{1}+\Gamma_{12} \beta_{2}+\Gamma_{13} \beta_{3} \cr
    & \delta_{1}=\beta_{1}+\Gamma_{13 \cdot 2} \beta_{3}
    \end{aligned}
$$

where $\Gamma_{13 \cdot 2}=\boldsymbol{Q}_{11 \cdot 2}^{-1} \boldsymbol{Q}_{13 \cdot 2}$ using the notation from Section 2.22.

We see that the bias in the short regression coefficient is $\Gamma_{12} \beta_{2}+\Gamma_{13} \beta_{3}$ which depends on both $\beta_{2}$ and $\beta_{3}$, while that for the medium regression coefficient is $\Gamma_{13 \cdot 2} \beta_{3}$ which only depends on $\beta_{3}$. So the bias for the medium regression is less complicated and intuitively seems more likely to be smaller than that of the short regression. However it is impossible to strictly rank the two. It is quite possible that $\gamma_{1}$ is less biased than $\delta_{1}$. Thus as a general rule it is unknown if estimation of the medium regression will be less biased than estimation of the short regression.

**Note (addendum).** Mathematical completion (omitted derivations of short/medium bias formulas and explicit collider counterexample): Assume `Assumption 2.1` holds for $(X_{1}^{\prime}, X_{2}^{\prime}, X_{3}^{\prime})^{\prime}$. (1) *Derivations*: Projecting $Y = X_{1}^{\prime}\beta_{1} + X_{2}^{\prime}\beta_{2} + X_{3}^{\prime}\beta_{3} + e$ ($\mathbb{E}[X_{j}e] = 0$, $j = 1, 2, 3$) onto $X_{1}$ directly gives $\gamma_{1} = \boldsymbol{Q}_{11}^{-1}\mathbb{E}[X_{1}(X_{1}^{\prime}\beta_{1} + X_{2}^{\prime}\beta_{2} + X_{3}^{\prime}\beta_{3} + e)] = \beta_{1} + \Gamma_{12}\beta_{2} + \Gamma_{13}\beta_{3}$ where $\Gamma_{1j} := \boldsymbol{Q}_{11}^{-1}\boldsymbol{Q}_{1j}$. For the medium projection onto $(X_{1}^{\prime}, X_{2}^{\prime})^{\prime}$, let $U_{1} := X_{1} - \boldsymbol{Q}_{12}\boldsymbol{Q}_{22}^{-1}X_{2}$ be the projection residual of $X_{1}$ on $X_{2}$, which satisfies $\mathbb{E}[U_{1}X_{2}^{\prime}] = \boldsymbol{0}$, $\mathbb{E}[U_{1}U_{1}^{\prime}] = \boldsymbol{Q}_{11 \cdot 2} > 0$, $\mathbb{E}[U_{1}e] = 0$, and $\mathbb{E}[U_{1}X_{3}^{\prime}] = \boldsymbol{Q}_{13} - \boldsymbol{Q}_{12}\boldsymbol{Q}_{22}^{-1}\boldsymbol{Q}_{23} =: \boldsymbol{Q}_{13 \cdot 2}$; by the multivariate FWL formula (`Result (2.23 coefficient decomposition)`), $\delta_{1} = \boldsymbol{Q}_{11 \cdot 2}^{-1}\mathbb{E}[U_{1}Y] = \boldsymbol{Q}_{11 \cdot 2}^{-1}\mathbb{E}[U_{1}(X_{1}^{\prime}\beta_{1} + X_{2}^{\prime}\beta_{2} + X_{3}^{\prime}\beta_{3} + e)] = \beta_{1} + \boldsymbol{Q}_{11 \cdot 2}^{-1}\boldsymbol{Q}_{13 \cdot 2}\beta_{3} = \beta_{1} + \Gamma_{13 \cdot 2}\beta_{3}$. (2) *Explicit witness where the medium regression is strictly more biased than the short regression* (cf. Luca, Magnus, and Peracchi (2018)): Let $Z_{1}, Z_{2}, Z_{3} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, set scalar $X_{1} = Z_{1} + Z_{2}$, collider $X_{2} = Z_{1} + Z_{3}$, omitted variable $X_{3} = Z_{3}$, and $Y = X_{1}\beta_{1} + X_{3}$ ($\beta_{2} = 0$, $\beta_{3} = 1$, $e = 0$). Since $\mathbb{E}[X_{1}X_{3}] = 0$ ($\Gamma_{13} = 0$) and $\beta_{2} = 0$, the short regression has *zero* bias ($\gamma_{1} = \beta_{1}$), whereas $Q_{11} = Q_{22} = 2$ and $Q_{12} = Q_{23} = 1$ give $Q_{11 \cdot 2} = 3/2$, $Q_{13 \cdot 2} = 0 - 1 \cdot (1/2) \cdot 1 = -1/2$, and $\Gamma_{13 \cdot 2} = -1/3$, so controlling for $X_{2}$ induces nonzero collider bias $\delta_{1} - \beta_{1} = -1/3 \ne 0$.

**Note.** Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1453-1474; manuscript p. 43-44.

**Note (references).** (1) De Luca, Giuseppe, Jan R. Magnus, and Franco Peracchi (2018): “Balanced variable addition in linear models” *Journal of Economic Surveys*, 32, 1183-1200. · [DOI 10.1111/joes.12245](https://doi.org/10.1111/joes.12245)

---

### Example (2.26 grouped family heights)

**Depends on:** Definition (2.26 regression fallacy)

**Statement.**
The regression fallacy arises in related empirical situations. Suppose you sort families into groups by the heights of the parents, and then plot the average heights of each subsequent generation over time. If the population is stable, the regression property implies that the plots lines will converge – children's height will be more average than their parents. The regression fallacy is to incorrectly conclude that the population is converging. A message to be learned from this example is that such plots are misleading for inferences about convergence.

**Note (addendum).** Mathematical completion: Formally, if a stationary across-generation Markov process $\{X_{t}\}_{t \ge 0}$ satisfies $\mathbb{E}[X_{t}] \equiv \mu$, $\operatorname{var}[X_{t}] \equiv \sigma^{2} \in (0, \infty)$, and linear CEF $\mathbb{E}[X_{t+1} \mid X_{t}, \ldots, X_{0}] = (1 - \rho)\mu + \rho X_{t}$ with $\vert\rho\vert < 1$, then for any initial parent-height group $A \in \mathcal{B}(\mathbb{R})$ with $\mathbb{P}[X_{0} \in A] > 0$, iterating `Theorem 2.2` gives $\mathbb{E}[X_{m} \mid X_{0} \in A] - \mu = \rho^{m}(\mathbb{E}[X_{0} \mid X_{0} \in A] - \mu) \to 0$ exponentially as $m \to \infty$, even though unconditional cross-sectional dispersion $\operatorname{var}[X_{m}] \equiv \sigma^{2}$ is completely constant across all $m \ge 0$.

**Note.** Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1563-1563; manuscript p. 45.

---

### Example (2.26 department store profits)

**Depends on:** Definition (2.26 regression fallacy)

**Statement.**
The regression fallacy is subtle. It is easy for intelligent economists to succumb to its temptation. A famous example is *The Triumph of Mediocrity in Business* by Horace Secrist published in 1933. In this book, Secrist carefully and with great detail documented that in a sample of department stores over 1920-1930, when he divided the stores into groups based on 1920-1921 profits, and plotted the average profits of these groups for the subsequent 10 years, he found clear and persuasive evidence for convergence "toward mediocrity". Of course, there was no discovery – regression to the mean is a necessary feature of stable distributions.

**Note.** Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1565-1565; manuscript p. 46.

---

### Example (2.28 quadratic conditional mean)

**Depends on:** Definition 2.5, Definition (2.5 conditional expectation function)

**Statement.**
To see these points in a simple example, suppose that the true process is $Y=X+X^{2}$ with $X \sim \mathrm{~N}(0,1)$. In this case the true CEF is $m(x)=x+x^{2}$ and there is no error. Now consider the linear projection of $Y$ on $X$ and a constant, namely the model $Y=\beta X+\alpha+e$. Since $X \sim \mathrm{~N}(0,1)$ then $X$ and $X^{2}$ are uncorrelated and the linear projection takes the form $\mathscr{P}[Y \mid X]=X+1$. This is quite different from the true CEF $m(X)=$ $X+X^{2}$. The projection error equals $e=X^{2}-1$ which is a deterministic function of $X$ yet is uncorrelated with $X$. We see in this example that a projection error need not be a CEF error and a linear projection can be a poor approximation to the CEF.

**Note (addendum).** Mathematical completion: Using $\mathbb{E}[X] = \mathbb{E}[X^{3}] = 0$, $\mathbb{E}[X^{2}] = 1$, and $\mathbb{E}[X^{4}] = 3$ for $X \sim \mathrm{N}(0, 1)$ (`hansen_2022_probabilitystatistics :: Theorem 5.4`), $\operatorname{cov}(X, X^{2}) = \mathbb{E}[X^{3}] - \mathbb{E}[X]\mathbb{E}[X^{2}] = 0$, so `Theorem 2.10` gives $\beta = \operatorname{cov}(X, X + X^{2})/\operatorname{var}[X] = 1$, $\alpha = \mathbb{E}[X + X^{2}] - 1 \cdot 0 = 1$, and mean squared approximation error $d(\beta, \alpha) = \mathbb{E}[(X^{2} - 1)^{2}] = \mathbb{E}[X^{4} - 2X^{2} + 1] = 2 > 0 = \mathbb{E}[(Y - m(X))^{2}]$.

**Note.** Section 2.28 Limitations of the Best Linear Projection. Source passage: Ch_02/Ch_02.md, lines 1604-1604; manuscript p. 46-47.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (2.28 different regressor distributions)

**Depends on:** Definition 2.5, Definition (2.5 conditional expectation function)

**Statement.**
*[Figure 2.7: image not reproduced; see manuscript p. 47.]*
Figure 2.7: Conditional Expectation and Two Linear Projections

Another defect of linear projection is that it is sensitive to the marginal distribution of the regressors when the conditional mean is nonlinear. We illustrate the issue in Figure 2.7 for a constructed ${ }^{11}$ joint distribution of $Y$ and $X$. The thick line is the nonlinear CEF of $Y$ given $X$. The data are divided in two groups – Group 1 and Group 2 – which have different marginal distributions for the regressor $X$, and Group 1 has a lower mean value of $X$ than Group 2. The separate linear projections of $Y$ on $X$ for these two groups are displayed in the figure by the thin lines. These two projections are distinct approximations to the CEF. A defect with linear projection is that it leads to the incorrect conclusion that the effect of $X$ on $Y$ is different for individuals in the two groups. This conclusion is incorrect because in fact there is no difference in the conditional expectation function. The apparent difference is a by-product of linear approximations to a nonlinear expectation combined with different marginal distributions for the conditioning variables.

${ }^{11}$ The $X$ in Group 1 are N(2, 1), those in Group 2 are N(4, 1), and the conditional distribution of $Y$ given $X$ is $\mathrm{N}(m(X), 1)$ where $m(x)=2 x-x^{2} / 6$. The functions are plotted over $0 \leq x \leq 6$.

**Note (addendum).** Mathematical completion: Derive the exact closed-form linear projections for the two groups in Footnote 11 ($m(x) = 2x - x^{2}/6$, $Y \mid X \sim \mathrm{N}(m(X), 1)$): for $X \sim \mathrm{N}(\mu, \sigma^{2})$ with $\sigma^{2} = 1$, Stein's lemma (`hansen_2022_probabilitystatistics :: Theorem 15.4`, or direct normal moments $\mathbb{E}[X^{2}] = \mu^{2} + 1$ and $\operatorname{cov}(X, X^{2}) = \mathbb{E}[X^{3}] - \mu\mathbb{E}[X^{2}] = (\mu^{3} + 3\mu) - \mu(\mu^{2} + 1) = 2\mu$) together with `Result (2.25 equivalence of linear approximation and prediction)` and `Theorem 2.10` yields slope $\beta(\mu) = \frac{\operatorname{cov}(X, m(X))}{\operatorname{var}[X]} = \mathbb{E}[m^{\prime}(X)] = 2 - \frac{\mu}{3}$ and intercept $\alpha(\mu) = \mathbb{E}[m(X)] - \beta(\mu)\mu = \bigl(2\mu - \frac{\mu^{2} + 1}{6}\bigr) - \bigl(2\mu - \frac{\mu^{2}}{3}\bigr) = \frac{\mu^{2} - 1}{6}$. Evaluating at $\mu_{1} = 2$ (Group 1) gives $\mathscr{P}_{1}[Y \mid 1, X] = \frac{1}{2} + \frac{4}{3}X$, whereas evaluating at $\mu_{2} = 4$ (Group 2) gives $\mathscr{P}_{2}[Y \mid 1, X] = \frac{5}{2} + \frac{2}{3}X$—halving the linear projection slope from ${4}/3$ to ${2}/3$ purely from shifting $\mathbb{E}[X]$ under a common nonlinear CEF.

**Note.** Section 2.28 Limitations of the Best Linear Projection. Source passage: Ch_02/Ch_02.md, lines 1606-1609, 2176-2176; manuscript p. 47.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (2.29 individual returns to schooling)

**Depends on:** Definition (2.29 linear random coefficient model)

**Statement.**
For example, if $X$ is years of schooling and $Y$ is log wages, then $\eta$ is the individual-specific returns to schooling. If a person obtains an extra year of schooling, $\eta$ is the actual change in their wage. The random coefficient model allows the returns to schooling to vary in the population. Some individuals might have a high return to education (a high $\eta$ ) and others a low return, possibly 0, or even negative.

**Note.** Section 2.29 Random Coefficient Model. Source passage: Ch_02/Ch_02.md, lines 1615-1615; manuscript p. 48.

---

### Example (2.30 individual schooling effects)

**Depends on:** none

**Statement.**
Consider the effect of schooling on wages. The causal effect is the actual difference a person would receive in wages if we could change their level of education *holding all else constant*. This is specific to each individual as their employment outcomes in these two distinct situations are individual. The causal effect is unobserved because the most we can observe is their actual level of education and their actual wage, but not the counterfactual wage if their education had been different.

To be concrete suppose that there are two individuals, Jennifer and George, and both have the possibility of being high-school graduates or college graduates, and both would have received different wages given their choices. For example, suppose that Jennifer would have earned \$10 an hour as a high-school graduate and \$20 an hour as a college graduate while George would have earned \$8 as a high-school graduate and \$12 as a college graduate. In this example the causal effect of schooling is \$10 a hour for Jennifer and \$4 an hour for George. The causal effects are specific to the individual and neither causal effect is observed.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1652-1654; manuscript p. 49.

---

### Example (2.30 population average schooling effect)

**Depends on:** Definition 2.7, Example (2.30 individual schooling effects)

**Statement.**
The ACE is the population average of the causal effect. Extending our Jennifer \& George example, suppose that half of the population are like Jennifer and the other half are like George. Then the average causal effect of college on wages is $(10+4) / 2=\$ 7$ an hour.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1705-1705; manuscript p. 50.

---

### Example (2.30 selection by aptitude)

**Depends on:** Example (2.30 population average schooling effect), Result (2.30 random assignment and average causal effect)

**Statement.**
To illustrate, let's return to our example of Jennifer and George. Suppose that all high school students take an aptitude test. If a student gets a high (H) score they go to college with probability 3/4, and if a student gets a low (L) score they go to college with probability 1/4. Suppose further that Jennifer gets an aptitude score of H with probability 3/4, while George gets a score of H with probability 1/4. Given this situation, 62.5\% of Jennifer's will go to college ${ }^{12}$ while 37.5\% of George's will go to college ${ }^{13}$.

An econometrician who randomly samples 32 individuals and collects data on educational attainment and wages will find the wage distribution displayed in Table 2.3.

Table 2.3: Example Distribution

| &nbsp; | \$8 | \$10 | \$12 | \$20 | Mean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| High-School Graduate | 10 | 6 | 0 | 0 | \$8.75 |
| College Graduate | 0 | 0 | 6 | 10 | \$17.00 |
| Difference | &nbsp; | &nbsp; | &nbsp; | &nbsp; | \$8.25 |

Our econometrician finds that the average wage among high school graduates is \$8.75 while the average wage among college graduates is \$17.00. The difference of \$8.25 is the econometrician's regression coefficient for the effect of college on wages. But \$8.25 overstates the true ACE of \$7. The reason is that college attendence is determined by an aptitude test which is correlated with an individual's causal effect. Jennifer has both a high causal effect and is more likely to attend college, so the observed difference in wages overstates the causal effect of college.

To visualize Table 2.3 examine Figure 2.8. The four points are the four education/wage pairs from the table, with the size of the points calibrated to the wage distribution. The two lines are the econometrician's regression line and the average causal effect. The Jennifer's in the population correspond to the points above the two lines, the George's in the population correspond to the points below the two lines. Because most Jennifer's go to College, and most George's do not, the regression line is tilted away from the average causal effect towards the two large points.

*[Figure 2.8: image not reproduced; see manuscript p. 51.]*
Figure 2.8: Average Causal Effect vs Regression

Our first lesson from this analysis is that we need to be cautious about interpreting regression coefficients as causal effects. Unless the regressors (e.g. education attainment) can be interpreted as randomly assigned it is inappropriate to interpret the regression coefficients causally.

${ }^{12}$ $\mathbb{P}[\mathit{college}\mid\mathit{Jennifer}]=\mathbb{P}[\mathit{college}\mid H]\,\mathbb{P}[H\mid\mathit{Jennifer}]+\mathbb{P}[\mathit{college}\mid L]\,\mathbb{P}[L\mid\mathit{Jennifer}]=(3/4)^{2}+(1/4)^{2}$.

${ }^{13}$ $\mathbb{P}[\mathit{college}\mid\mathit{George}]=\mathbb{P}[\mathit{college}\mid H]\,\mathbb{P}[H\mid\mathit{George}]+\mathbb{P}[\mathit{college}\mid L]\,\mathbb{P}[L\mid\mathit{George}]=(3/4)(1/4)+(1/4)(3/4)$.

**Note (addendum).** Mathematical completion: Note first that Table 2.3 displays the *expected population frequencies* scaled to $N = 32$ ($32 \times \mathbb{P}[D = d, Y = y]$, since in an actual random sample of ${32}$ individuals the cell counts follow a $\mathrm{Multinomial}(32; \frac{10}{32}, \frac{6}{32}, \frac{6}{32}, \frac{10}{32})$ distribution around Table 2.3). Applying the exact selection-bias decomposition from `Result (2.30 random assignment and average causal effect)` to Table 2.3 ($\mathbb{P}[D = 1] = \frac{1}{2}$, $\mathbb{P}[J \mid D = 1] = \frac{10}{16}$, $\mathbb{P}[J \mid D = 0] = \frac{6}{16}$) decomposes the observed difference $\$17.00 - \$8.75 = \$8.25$ into $\mathrm{ATT} = \frac{10}{16}(10) + \frac{6}{16}(4) = \$7.75$ plus baseline selection bias $\mathbb{E}[Y(0) \mid D = 1] - \mathbb{E}[Y(0) \mid D = 0] = \bigl(\frac{10}{16}(10) + \frac{6}{16}(8)\bigr) - \bigl(\frac{6}{16}(10) + \frac{10}{16}(8)\bigr) = \$9.25 - \$8.75 = \$0.50$, while the remaining gap $\mathrm{ATT} - \mathrm{ACE} = (1 - \mathbb{P}[D = 1])(\mathrm{ATT} - \mathrm{ATU}) = \frac{1}{2}(7.75 - 6.25) = \$0.75$ arises from positive sorting on heterogeneous treatment gains ($\mathrm{ACE} + \$0.75 + \$0.50 = \$8.25$).

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1718-1720, 1687-1693, 1722-1729, 2178-2178, 2180-2180; manuscript p. 50-51.

---

### Example (2.30 conditioning on test scores)

**Depends on:** Example (2.30 selection by aptitude), Theorem 2.12

**Statement.**
Returning to our example, we require a variable $X$ which breaks the dependence between $D$ and $U$. In our example, this variable is the aptitude test score, because the decision to attend college was based on the test score. It follows that educational attainment and type are independent once we condition on the test score.

To see this, observe that if a student's test score is H the probability they go to college $(D=1)$ is 3/4 for both Jennifers and Georges. Similarly, if their test score is L the probability they go to college is 1/4 for both types. This means that college attendence is independent of type, conditional on the aptitude test score.

The conditional ACE depends on the test score. Among students who receive a high test score, 3/4 are Jennifers and 1/4 are Georges. Thus the conditional ACE for students with a score of H is $(3 / 4) \times 10+$ $(1 / 4) \times 4=\$ 8.50$. Among students who receive a low test score, 1/4 are Jennifers and 3/4 are Georges. Thus the ACE for students with a score of L is $(1 / 4) \times 10+(3 / 4) \times 4=\$ 5.50$. The unconditional ACE is the average, ACE $=(8.50+5.50) / 2=\$ 7$, because 50\% of students each receive scores of H and L.

Theorem 2.12 shows that the conditional ACE is revealed by a regression which includes test scores. To see this in the wage distribution, suppose that the econometrician collects data on the aptitude test score as well as education and wages. Given a random sample of 32 individuals we would expect to find the wage distribution in Table 2.4.

Define a dummy *highscore* to indicate students who received a high test score. The regression of wages on college attendance and test scores with their interaction is

$$
    \mathbb{E}[\mathit{wage} \mid \mathit{college}, \mathit{highscore}]=1.00 \mathit{highscore}+5.50 \mathit{college}+3.00 \mathit{highscore} \times \mathit{college}+8.50 . \tag{2.56}
$$

The coefficient on *college*, \$5.50, is the regression derivative of college attendance for those with low test scores, and the sum of this coefficient with the interaction coefficient \$3.00 equals \$8.50 which is the regression derivative for college attendance for those with high test scores. \$5.50 and \$8.50 equal the conditional causal effects as calculated above.

Table 2.4: Example Distribution 2
| &nbsp; | \$8 | \$10 | \$12 | \$20 | Mean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| High-School Graduate + High Test Score | 1 | 3 | 0 | 0 | \$9.50 |
| College Graduate + High Test Score | 0 | 0 | 3 | 9 | \$18.00 |
| High-School Graduate + Low Test Score | 9 | 3 | 0 | 0 | \$8.50 |
| College Graduate + Low Test Score | 0 | 0 | 3 | 1 | \$14.00 |


This shows that from the regression (2.56) an econometrician will find that the effect of college on wages is \$8.50 for those with high test scores and \$5.50 for those with low test scores with an average effect of \$7 (because 50\% of students receive high and low test scores). This is the true average causal effect of college on wages. Thus the regression coefficient on *college* in (2.56) can be interpreted causally, while a regression omitting the aptitude test score does not reveal the causal effect of education.

**Note (addendum).** Mathematical completion: Verify the posterior type shares via Bayes' rule (`hansen_2022_probabilitystatistics :: Theorem 1.7`): with $X = \mathit{highscore} \in \{0, 1\}$, $\mathbb{P}[X = 1] = \frac{1}{2}(\frac{3}{4}) + \frac{1}{2}(\frac{1}{4}) = \frac{1}{2}$, $\mathbb{P}[\mathit{Jennifer} \mid X = 1] = \frac{(1/2)(3/4)}{1/2} = \frac{3}{4}$, and $\mathbb{P}[\mathit{Jennifer} \mid X = 0] = \frac{(1/2)(1/4)}{1/2} = \frac{1}{4}$, with strict overlap $p(1) = \frac{3}{4} \in (0, 1)$ and $p(0) = \frac{1}{4} \in (0, 1)$. Notice that (2.56) is the *fully interacted* (saturated) CEF in $(\mathit{college}, \mathit{highscore})$, which always identifies $\mathrm{ACE}(0) = 5.50$, $\mathrm{ACE}(1) = 8.50$, and $\mathrm{ACE} = \mathbb{E}[5.50 + 3.00 X] = 7.00$; if one instead omitted the interaction $\mathit{highscore} \times \mathit{college}$ and projected $Y$ linearly onto $(1, \mathit{college}, \mathit{highscore})^{\prime}$, the variance-weighting formula under `Theorem 2.12` (Angrist (1998, Theorem 1)) would yield $\beta_{\mathit{college}} = \frac{\frac{1}{2}p(1)(1 - p(1))(8.50) + \frac{1}{2}p(0)(1 - p(0))(5.50)}{\frac{1}{2}p(1)(1 - p(1)) + \frac{1}{2}p(0)(1 - p(0))}$, which equals $\$7.00$ here *only* because $p(1)(1 - p(1)) = \frac{3}{16} = p(0)(1 - p(0))$ is symmetric around ${1}/2$.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1802-1827; manuscript p. 53-54.

**Note (references).** (1) Angrist, Joshua D. (1998): “Estimating the labor market impact of voluntary military service using Social Security data on military applicants,” *Econometrica*, 66, 249-288. · [DOI 10.2307/2998558](https://doi.org/10.2307/2998558) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (2.32 identification of the mean)

**Depends on:** Definition 2.10

**Statement.**
Take, for example, the expectation $\mu=\mathbb{E}[Y]$. It is uniquely determined if $\mathbb{E}\vert Y\vert<\infty$, so $\mu$ is identified for the set $\mathscr{F}=\{F: \mathbb{E}\vert Y\vert<\infty\}$.

**Note (addendum).** Mathematical completion: On $\mathscr{F} = \{F \text{ on } \mathbb{R} : \int_{\mathbb{R}} \vert y\vert\,dF(y) < \infty\}$ (where $Y$ itself is fully observed, so $M(F) = F$), Dynkin's $\pi$-$\lambda$ theorem ensures $F$ uniquely determines its Borel probability measure $\mu_{F}$, so $g(F) := \int_{\mathbb{R}} y\,d\mu_{F}(y) \in \mathbb{R}$ is a well-defined single-valued map on $\mathscr{F}$, whereas on the unrestricted set of all CDFs on $\mathbb{R}$, $\mathbb{E}[Y]$ fails to exist whenever $\int_{0}^{\infty} y\,dF(y) = \int_{-\infty}^{0} \vert y\vert\,dF(y) = +\infty$ (e.g., $Y \sim \mathrm{Cauchy}(0, 1)$).

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1862-1862; manuscript p. 55.

---

### Example (2.32 top-coded income)

**Depends on:** Definition 2.10

**Statement.**
As a case in point, consider the context of censoring. Let $Y$ be a random variable with distribution $F$. Instead of observing $Y$, we observe $Y^{*}$ defined by the censoring rule

$$
    Y^{*}=\left\{\begin{array}{lr}
    Y & \text { if } Y \leq \tau \cr
    \tau & \text { if } Y>\tau .
    \end{array}\right.
$$

That is, $Y^{*}$ is capped at the value $\tau$. A common example is income surveys, where income responses are "top-coded" meaning that incomes above the top code $\tau$ are recorded as the top code. The observed variable $Y^{*}$ has distribution

$$
    F^{*}(u)=\left\{\begin{array}{cc}
    F(u) & \text { for } u \leq \tau \cr
    1 & \text { for } u \geq \tau .
    \end{array}\right.
$$

We are interested in features of the distribution $F$ not the censored distribution $F^{*}$. For example, we are interested in the expected wage $\mu=\mathbb{E}[Y]$. The difficulty is that we cannot calculate $\mu$ from $F^{*}$ except in the trivial case where there is no censoring $\mathbb{P}[Y \geq \tau]=0$. Thus the expectation $\mu$ is not generically identified from the censored distribution.

**Note (printed slip).** The display for the censored distribution prints F*(u) = F(u) for u ≤ τ and F*(u) = 1 for u ≥ τ, so both branches cover u = τ. Because Y* never exceeds τ, F*(τ) = 1: read the first branch as u < τ.

**Note (addendum).** Mathematical completion (exact boundary condition $\mathbb{P}[Y > \tau] = 0$ and constructive proof of non-identification): Complementing the printed-slip note on $F^{*}(u) = F(u)\mathbb{1}\{u < \tau\} + \mathbb{1}\{u \ge \tau\}$ for $Y^{*} = \min(Y, \tau)$, refine the boundary condition printed as "$\mathbb{P}[Y \ge \tau] = 0$": if $\mathbb{P}[Y > \tau] = 0$ (i.e., $F(\tau) = 1$, even when $\mathbb{P}[Y = \tau] > 0$, such as $Y \equiv \tau$), then $Y^{*} = \min(Y, \tau) = Y$ $\mathbb{P}$-almost surely, so $F^{*} = F$ everywhere and $\mu = \mathbb{E}[Y^{*}]$ *is* identified (though observe from $F^{*}$ alone one knows only $\mathbb{P}[Y^{*} = \tau] = \mathbb{P}[Y \ge \tau]$, so *certifying* $\mathbb{P}[Y > \tau] = 0$ from $F^{*}$ alone without prior support knowledge indeed requires $\mathbb{P}[Y^{*} = \tau] = \mathbb{P}[Y \ge \tau] = 0$!). Constructive proof of non-identification whenever $p_{+} := \mathbb{P}[Y > \tau] = 1 - F(\tau) > 0$ (assuming $\mathbb{E}\vert Y\vert < \infty$): for every $c > \tau$, define $\tilde{F}_{c}(u) := F(u)\mathbb{1}\{u < \tau\} + F(\tau)\mathbb{1}\{\tau \le u < c\} + \mathbb{1}\{u \ge c\}$, placing the censored upper mass $p_{+}$ at $c$. Every $\tilde{F}_{c}$ belongs to $\{G : \int \vert y\vert\,dG(y) < \infty\}$ and generates the *identical* observable censored distribution $\tilde{F}_{c}^{*} = F^{*}$, yet $\mathbb{E}_{\tilde{F}_{c}}[Y] = \mathbb{E}[Y\mathbb{1}\{Y \le \tau\}] + p_{+}c$ spans the entire open half-line $(\mathbb{E}[Y^{*}], +\infty)$ as $c$ ranges over $(\tau, \infty)$ (Manski (2003, Chapter 1)).

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1870-1888; manuscript p. 55-56.

**Note (references).** (1) Manski, Charles F. (2003): *Partial Identification of Probability Distributions*, Springer. · [DOI 10.1007/b97478](https://doi.org/10.1007/b97478)

---

### Example (2.32 censored normal distribution)

**Depends on:** Example (2.32 top-coded income), Definition 2.10

**Statement.**
A typical solution to the identification problem is to assume a parametric distribution. For example, let $\mathscr{F}$ be the set of normal distributions $Y \sim \mathrm{~N}\left(\mu, \sigma^{2}\right)$. It is possible to show that the parameters ( $\mu, \sigma^{2}$ ) are identified for all $F \in \mathscr{F}$. That is, if we know that the uncensored distribution is normal we can uniquely determine the parameters from the censored distribution.

**Note (addendum).** Mathematical completion (omitted proof of parametric identification for censored normals): Let $\mathscr{S} = \{\mathrm{N}(\mu, \sigma^{2}) : \mu \in \mathbb{R},\, \sigma > 0\}$ with fixed finite top-coding threshold $\tau \in \mathbb{R}$. For every $u < \tau$, the observable censored CDF satisfies $F^{*}(u) = F(u) = \Phi\bigl(\frac{u - \mu}{\sigma}\bigr) \in (0, 1)$, where $\Phi : \mathbb{R} \to (0, 1)$ is the standard normal CDF; since $\Phi^{\prime}(z) = (2\pi)^{-1/2}e^{-z^{2}/2} > 0$ everywhere on $\mathbb{R}$, $\Phi$ is strictly increasing with smooth inverse $\Phi^{-1} : (0, 1) \to \mathbb{R}$. Choosing any two distinct points $u_{1} < u_{2} < \tau$ gives $\Phi^{-1}(F^{*}(u_{1})) = (u_{1} - \mu)/\sigma < (u_{2} - \mu)/\sigma = \Phi^{-1}(F^{*}(u_{2}))$, uniquely determining $\sigma = \frac{u_{2} - u_{1}}{\Phi^{-1}(F^{*}(u_{2})) - \Phi^{-1}(F^{*}(u_{1}))} > 0$, $\sigma^{2}$, and $\mu = u_{1} - \sigma\Phi^{-1}(F^{*}(u_{1}))$ as explicit functionals of $F^{*}$.

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1890-1890; manuscript p. 56.

---

### Example (2.32 quantiles under censoring)

**Depends on:** Example (2.32 top-coded income), Definition 2.10, Definition (2.2 quantiles and percentiles)

**Statement.**
A pessimistic conclusion might be that it is impossible to identify parameters of interest from censored data without parametric assumptions. Interestingly, this pessimism is unwarranted. It turns out that we can identify the quantiles $q_{\alpha}$ of $F$ for $\alpha \leq \mathbb{P}[Y \leq \tau]$. For example, if 20\% of the distribution is censored we can identify all quantiles for $\alpha \in(0,0.8)$.

**Note (addendum).** Mathematical completion (proof of quantile identification and atom/plateau boundary at $\tau$): Using the general quantile definition $q_{\alpha}(F) := \inf\{y \in \mathbb{R} : F(y) \ge \alpha\}$ (`Definition (2.2 quantiles and percentiles)`, Footnote 6) and $F^{*}(u) = F(u)\mathbb{1}\{u < \tau\} + \mathbb{1}\{u \ge \tau\}$, note first that $F^{*}$ nonparametrically identifies the strict uncensored share $\alpha_{-} := \lim_{u \uparrow \tau} F^{*}(u) = \mathbb{P}[Y < \tau]$ (whereas $\mathbb{P}[Y \le \tau] = F(\tau)$ differs from $\alpha_{-}$ if $F$ has a point mass at $\tau$). For every $\alpha \in (0, \alpha_{-})$, there exists $u_{0} < \tau$ with $F^{*}(u_{0}) = F(u_{0}) \ge \alpha$, so $\{y \in \mathbb{R} : F(y) \ge \alpha\}$ and $\{y \in \mathbb{R} : F^{*}(y) \ge \alpha\}$ share the same elements below $\tau$ and hence the exact same infimum $q_{\alpha}(F) = q_{\alpha}(F^{*}) \le u_{0} < \tau$! At $\alpha = \alpha_{-} > 0$, $\{y < \tau : F(y) < \alpha_{-}\} = \{y < \tau : F^{*}(y) < \alpha_{-}\}$ still yields $q_{\alpha_{-}}(F) = \sup\{y < \tau : F^{*}(y) < \alpha_{-}\} = q_{\alpha_{-}}(F^{*}) \le \tau$. However, if $F$ has a point mass at $\tau$ ($\alpha_{-} < F(\tau) < 1$), $F^{*}$ cannot distinguish $F(\tau) = 0.85$ (where $q_{0.82}(F) = \tau$) from $\tilde{F}(\tau) = \alpha_{-} = 0.80$ with mass shifted above $\tau$ (where $q_{0.82}(\tilde{F}) > \tau$): thus for arbitrary $F$, $q_{\alpha}(F)$ is nonparametrically identified for all $\alpha \in (0, \mathbb{P}[Y < \tau]]$, which coincides with $(0, \mathbb{P}[Y \le \tau]]$ whenever $\mathbb{P}[Y = \tau] = 0$ (continuous $F$ at $\tau$).

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1894-1894; manuscript p. 56.
