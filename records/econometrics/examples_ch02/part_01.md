[Econometrics: records](../README.md) / [`examples_ch02`](../examples_ch02.md) / part 1 of 2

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

In Figure 2.1(a) we display an estimate ${ }^{1}$ of the probability density function of U.S. wage rates in 2009. We see that the density is peaked around &#8203;\$15, and most of the probability mass appears to lie between &#8203;\$10 and &#8203;\$40. These are ranges for typical wage rates in the U.S. population.

${ }^{1}$ The distribution and density are estimated nonparametrically from the sample of 50,742 full-time non-military wage-earners reported in the March 2009 Current Population Survey. The wage rate is constructed as annual individual wage and salary earnings divided by hours worked.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 31-36, 2156-2156; manuscript p. 13.

---

### Example (2.2 mean and log wages)

**Depends on:** Definition (2.2 expectation)

**Statement.**
The expectation is a convenient measure of central tendency because it is a linear operator and arises naturally in many economic models. A disadvantage of the expectation is that it is not robust ${ }^{3}$ especially in the presence of substantial skewness or thick tails, both which are features of the wage distribution as can be seen in Figure 2.1(a). Another way of viewing this is that $64 {\char"25}$ of workers earn less than the mean wage of &#8203;\$23.90, suggesting that it is incorrect to describe the mean &#8203;\$23.90 as a "typical" wage rate.

In this context it is useful to transform the data by taking the natural logarithm ${ }^{4}$. Figure 2.1(b) shows the density of log hourly wages $\log(\mathit{wage})$ for the same population. The density of log wages is less skewed and fat-tailed than the density of the level of wages, so its mean

$$
    𝔼[\log (\mathit{wage})]=2.95
$$

is a better (more robust) measure ${ }^{5}$ of central tendency of the distribution. For this reason, wage regressions typically use log wages as a dependent variable rather than the level of wages.

${ }^{3}$ The expectation is sensitive to pertubations in the tails of the distribution.

${ }^{4}$ Throughout the text, we will use $\log (y)$ or $\log y$ to denote the natural logarithm of $y$.

${ }^{5}$ More precisely, the geometric mean $\exp (𝔼[\log W])={\char"24} 19.11$ is a robust measure of central tendency.

**Note (addendum).** Mathematical completion: In Footnote 5, $\exp(2.95) = 19.10595\ldots \approx {\char"24}19.11$, and the strict inequality $\exp(𝔼[\log(\mathit{wage})]) = {\char"24}19.11 \lt {\char"24}23.90 = 𝔼[\mathit{wage}]$ is a necessary consequence of `Result (Jensen's Inequality B.27)` applied to strictly convex $g(u) = e^{u}$ for any non-degenerate positive random variable $\mathit{wage} \gt 0$ with $𝔼[\mathit{wage}] \lt \infty$ and $𝔼\vert\log(\mathit{wage})\vert \lt \infty$. Moreover, logarithmic transformation exponentially compresses upper tails: if $\mathit{wage} \gt 0$ satisfies $𝔼[\mathit{wage}^{\delta}] \lt \infty$ and $𝔼[\mathit{wage}^{-\delta}] \lt \infty$ for any ${\delta \gt 0}$ (even with infinite variance $𝔼[\mathit{wage}^{2}] = \infty$, as in Pareto tails with index $\alpha \in (0, 2]$), then $𝔼[\vert\log(\mathit{wage})\vert^{r}] \lt \infty$ for every $r \in (0, \infty)$.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 60-68, 2160-2164; manuscript p. 13-14.

---

### Example (2.3 mean wages by gender)

**Depends on:** Definition (2.2 expectation)

**Statement.**
We saw in Figure 2.1(b) the density of log wages. Is this distribution the same for all workers, or does the wage distribution vary across subpopulations? To answer this question, we can compare wage distributions for different groups – for example, men and women. To investigate, we plot in Figure 2.2(a) the densities of log wages for U.S. men and women. We can see that the two wage densities take similar shapes but the density for men is somewhat shifted to the right.

The values 3.05 and 2.81 are the mean log wages in the subpopulations of men and women workers. They are called the **conditional expectation** (or **conditional mean**) of log wages given gender. We can write their specific values as

$$
    \begin{gathered}
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]=3.05 \cr
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}]=2.81 .
    \end{gathered}
$$

We call these expectations "conditional" as they are conditioning on a fixed value of the variable *gender*. While you might not think of a person's gender as a random variable, it is random from the viewpoint of econometric analysis. If you randomly select an individual, the gender of the individual is unknown and thus random. (In the population of U.S. workers, the probability that a worker is a woman happens to be 43\%.) In observational data, it is most appropriate to view all measurements as random variables, and the means of subpopulations are then conditional means.

It is important to mention at this point that we in no way attribute causality or interpretation to the difference in the conditional expectation of log wages between men and women. There are multiple potential explanations.

As the two densities in Figure 2.2(a) appear similar, a hasty inference might be that there is not a meaningful difference between the wage distributions of men and women. Before jumping to this conclusion let us examine the differences in the distributions more carefully. As we mentioned above, the primary difference between the two densities appears to be their means. This difference equals


$$
    \begin{aligned}
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]-𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}] & =3.05-2.81 \cr
    & =0.24 . \qquad (2.1)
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
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{white}]=3.07
$$

and

$$
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman},\mathit{race}=\mathit{Black}]=2.73 .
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
    & 𝔼[\log Y \mid \mathit{group}=1]=\mu _ {1} \cr
    & 𝔼[\log Y \mid \mathit{group}=2]=\mu _ {2}
    \end{aligned}
$$

and considerable attention is given to the difference $\mu _ {1}-\mu _ {2}$. For example, in the previous section we compared the average log wages for men and women and found that the difference is 0.24. In that section we stated that this difference is often interpreted as the average percentage difference. This is not quite right, but is not quite wrong either. What the above calculation shows is that this difference is approximately the percentage difference in the geometric mean. So $\mu _ {1}-\mu _ {2}$ is an average percentage difference, where "average" refers to geometric rather than arithmetic mean.

To compare different measures of percentage difference see Table 2.2. In the first two columns we report average wages for men and women in the CPS population using four "averages": arithmetic mean, median, geometric mean, and mean log. For both groups the arithmetic mean is higher than the median and geometric mean, and the latter two are similar to one another. This is a common feature of skewed distributions such as the wage distribution. The third column reports the percentage difference between the first two columns (using men's wages as the base). For example, the first entry of 34\% states that the mean wage for men is $34 {\char"25}$ higher than the mean wage for women. The next entries show that the median and geometric mean for men is 26\% higher than those for women. The final entry in this column is 100 times the simple difference between the mean log wage, which is $24 {\char"25}$. As shown above, the difference in the mean of the log transformation is approximately the percentage difference in the geometric mean, and this approximation is excellent for differences under 10\%.

Table 2.2: Average Wages and Percentage Differences
| &nbsp; | men | women | \% Difference |
| :--- | :--- | :--- | :--- |
| Arithmetic Mean | &#8203;\$26.80 | &#8203;\$20.00 | 34\% |
| Median | &#8203;\$21.14 | &#8203;\$16.83 | 26\% |
| Geometric Mean | &#8203;\$21.03 | &#8203;\$16.64 | 26\% |
| Mean log Wage | 3.05 | 2.81 | 24\% |

**Note (printed slip).** The text says the third column of Table 2.2 is computed “using men's wages as the base”. The entries use women's wages as the base: (26.80 − 20.00)/20.00 = 34%, as the next sentence says (“34% higher than the mean wage for women”). With men's wages as the base the first entry would be 25%.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note that Table 2.2 uses women's wages as the base ($(26.80 - 20.00)/20.00 = 34.0{\char"25}$, $(21.14 - 16.83)/16.83 \approx 25.61{\char"25}$, $(21.03 - 16.64)/16.64 \approx 26.38{\char"25}$), note two exact mathematical relationships across the rows: (1) $\theta _ {\text{men}} = {\char"24}21.03 \lt {\char"24}26.80$ and $\theta _ {\text{women}} = {\char"24}16.64 \lt {\char"24}20.00$ reflect strict Jensen's inequality $\exp(𝔼[\log Y \mid G]) \lt 𝔼[Y \mid G]$ (`Result (Jensen's Inequality B.27)`); and (2) from the reported geometric means, the unrounded log-mean difference is $\log(21.03) - \log(16.64) \approx 3.04595 - 2.81181 = 0.23414$ (rounded to ${3.05} - 2.81 = 0.24$ in row 4), whose exact exponentiated gap $100(\exp(0.23414) - 1) \approx 26.38{\char"25}$ exceeds the linear log difference $23.41{\char"25}$ by the second-order convexity remainder $100(e^{\Delta} - 1 - \Delta) \approx 2.97$ percentage points (`Result (2.4 percentage differences and logarithms)`).

**Note.** Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 194-205, 213-219; manuscript p. 17-18.

---

### Example (2.5 education and wages)

**Depends on:** Example (2.3 gender and race gaps)

**Statement.**
An important determinant of wages is education. In many empirical studies economists measure educational attainment by the number of years ${ }^{7}$ of schooling. We will write this variable as *education*.

The conditional expectation of $\log(\mathit{wage})$ given *gender*, *race*, and *education* is a single number for each category. For example

$$
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{white}, \mathit{education}=12]=2.84 .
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
    & 𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}] ℙ[\mathit{gender}=\mathit{man}] \cr
    & +𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}] ℙ[\mathit{gender}=\mathit{woman}] \cr
    & =𝔼[\log (\mathit{wage})] .
    \end{aligned}
$$

Or numerically,

$$
    3.05 \times 0.57+2.81 \times 0.43=2.95 \text {. }
$$

**Note (addendum).** Mathematical completion: The identity relies on $\lbrace\mathit{gender} = \mathit{man}\rbrace$ and $\lbrace\mathit{gender} = \mathit{woman}\rbrace$ forming a measurable binary partition of the worker population (${0.57} + 0.43 = 1.00$), and the numerical display rounds $3.05 \times 0.57 + 2.81 \times 0.43 = 1.7385 + 1.2083 = 2.9468$ to two decimal places (${2.95}$).

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 324-338; manuscript p. 21.

---

### Example (2.7 race weighted average)

**Depends on:** Theorem 2.2, Example (2.3 gender and race gaps)

**Statement.**
As an example

$$
    \begin{aligned}
    & 𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{white}] ℙ[\mathit{race}=\mathit{white} \mid \mathit{gender}=\mathit{man}] \cr
    & +𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{Black}] ℙ[\mathit{race}=\mathit{Black} \mid \mathit{gender}=\mathit{man}] \cr
    & +𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{other}] ℙ[\mathit{race}=\mathit{other} \mid \mathit{gender}=\mathit{man}] \cr
    & =𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]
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
As a simple example of a case where $X$ and $e$ are mean independent yet dependent let $e=X u$ where $X$ and $u$ are independent $\mathrm{N}(0,1)$. Then conditional on $X$ the error $e$ has the distribution $\mathrm{N}\left(0, X^{2}\right)$. Thus $𝔼[e \mid X]=0$ and $e$ is mean independent of $X$, yet $e$ is not fully independent of $X$. Mean independence does not imply full independence.

**Note (addendum).** Mathematical completion: Rigorous verification of all three properties for independent $X, u \sim \mathrm{N}(0, 1)$ and $e = X u$: (1) conditional on $X = x$, $xu \sim \mathrm{N}(0, x^{2})$ for $x \ne 0$ (`hansen_2022_probabilitystatistics :: Theorem 5.1`) and equals the degenerate point mass $\delta _ {0} = \mathrm{N}(0, 0)$ at $x = 0$; (2) by `hansen_2022_probabilitystatistics :: Theorem 4.5`, $𝔼\vert e\vert = 𝔼\vert X\vert\thinspace 𝔼\vert u\vert = 2/\pi \lt \infty$, so `Theorem 2.3` and `Davidson (1994, Corollary 10.23)` give $𝔼[e \mid X] = X𝔼[u \mid X] = X𝔼[u] = 0$ $ℙ$-a.s.; and (3) $e$ and $X$ fail statistical independence because $\mathop{\mathrm{cov}}\nolimits(X^{2}, e^{2}) = 𝔼[X^{4}u^{2}] - 𝔼[X^{2}]𝔼[X^{2}u^{2}] = 3 \cdot 1 - 1 \cdot 1 = 2 \ne 0$ (`hansen_2022_probabilitystatistics :: Theorem 5.4`), contradicting `hansen_2022_probabilitystatistics :: Theorem 4.7` and `hansen_2022_probabilitystatistics :: Theorem 4.8`.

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
For example, suppose we have two scalar variables $X _ {1}$ and $X _ {2}$. The CEF could take the quadratic form

$$
    m\left(x _ {1}, x _ {2}\right)=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}+x _ {1}^{2} \beta _ {3}+x _ {2}^{2} \beta _ {4}+x _ {1} x _ {2} \beta _ {5}+\beta _ {6} . \qquad (2.14)
$$

This equation is quadratic in the regressors $\left(x _ {1}, x _ {2}\right)$ yet linear in the coefficients $\beta=\left(\beta _ {1}, \ldots, \beta _ {6}\right)^{\prime}$. We still call (2.14) a linear CEF because it is a linear function of the coefficients. At the same time, it has nonlinear effects because it is nonlinear in the underlying variables $x _ {1}$ and $x _ {2}$. The key is to understand that (2.14) is quadratic in the variables $\left(x _ {1}, x _ {2}\right)$ yet linear in the coefficients $\beta$.

To simplify the expression we define the transformations $x _ {3}=x _ {1}^{2}, x _ {4}=x _ {2}^{2}, x _ {5}=x _ {1} x _ {2}$, and $x _ {6}=1$, and redefine the regressor vector as $x=\left(x _ {1}, \ldots, x _ {6}\right)^{\prime}$. With this redefinition, $m\left(x _ {1}, x _ {2}\right)=x^{\prime} \beta$ which is linear in $\beta$. For most econometric purposes (estimation and inference on $\beta$ ) the linearity in $\beta$ is all that is important.

An exception is in the analysis of regression derivatives. In nonlinear equations such as (2.14) the regression derivative should be defined with respect to the original variables not with respect to the transformed variables. Thus

$$
    \begin{aligned}
    & \frac{\partial}{\partial x _ {1}} m\left(x _ {1}, x _ {2}\right)=\beta _ {1}+2 x _ {1} \beta _ {3}+x _ {2} \beta _ {5} \cr
    & \frac{\partial}{\partial x _ {2}} m\left(x _ {1}, x _ {2}\right)=\beta _ {2}+2 x _ {2} \beta _ {4}+x _ {1} \beta _ {5} .
    \end{aligned}
$$

We see that in the model (2.14), the regression derivatives are not a simple coefficient, but are functions of several coefficients plus the levels of $\left(x _ {1}, x _ {2}\right)$. Consequently it is difficult to interpret the coefficients individually. It is more useful to interpret them as a group.

**Note (addendum).** Mathematical completion: Expressing (2.14) as $m(x _ {1}, x _ {2}) = x^{\prime}\beta$ on the lifted vector $x = (x _ {1}, x _ {2}, x _ {1}^{2}, x _ {2}^{2}, x _ {1}x _ {2}, 1)^{\prime} \in ℝ^{6}$ requires fourth moments $𝔼[X _ {1}^{4}] \lt \infty$ and $𝔼[X _ {2}^{4}] \lt \infty$ for $𝔼\Vert x\Vert^{2} \lt \infty$ in `Assumption 2.1` (since $x _ {1}^{2}x _ {2}^{2} \le \frac{1}{2}(x _ {1}^{4} + x _ {2}^{4}){}$), and $𝔼[xx^{\prime}] \gt 0$ requires the joint support of $(X _ {1}, X _ {2})$ in $ℝ^{2}$ not to lie $ℙ$-almost surely on any algebraic conic $c _ {1}x _ {1} + c _ {2}x _ {2} + c _ {3}x _ {1}^{2} + c _ {4}x _ {2}^{2} + c _ {5}x _ {1}x _ {2} + c _ {6} = 0$ with $(c _ {1}, \ldots, c _ {6}) \ne 0$ (for example, if $X _ {1} \in \lbrace0, 1\rbrace$ is binary, $X _ {1}^{2} - X _ {1} = 0$ makes $𝔼[xx^{\prime}]$ singular).

**Note.** Section 2.16 Linear CEF with Nonlinear Effects. Source passage: Ch_02/Ch_02.md, lines 772-791; manuscript p. 31.

---

### Example (2.17 recoding a gender indicator)

**Depends on:** Definition (2.17 dummy variable), Definition (2.15 linear CEF model)

**Statement.**
Consider the simple case of a single binary regressor. In this case the conditional expectation can only take two distinct values. For example,

$$
    𝔼[Y \mid \mathit{gender}]=\left\lbrace\begin{array}{ccc}
    \mu _ {0} & \text { if } & \mathit{gender}=\mathit{man} \cr
    \mu _ {1} & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right.
$$

To facilitate a mathematical treatment we record dummy variables with the values ${\lbrace0,1\rbrace}$. For example

$$
    X _ {1}=\left\lbrace\begin{array}{ccc}
    0 & \text { if } & \mathit{gender}=\mathit{man} \cr
    1 & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right. \qquad (2.15)
$$

Given this notation we write the conditional expectation as a linear function of the dummy variable $X _ {1}$. Thus $𝔼\left[Y \mid X _ {1}\right]=\beta _ {1} X _ {1}+\beta _ {2}$ where $\beta _ {1}=\mu _ {1}-\mu _ {0}$ and $\beta _ {2}=\mu _ {0}$. In this simple regression equation the intercept $\beta _ {2}$ is equal to the conditional expectation of $Y$ for the $X _ {1}=0$ subpopulation (men) and the slope $\beta _ {1}$ is equal to the difference in the conditional expectations between the two subpopulations.

Alternatively, we could have defined $X _ {1}$ as

$$
    X _ {1}=\left\lbrace\begin{array}{ccc}
    1 & \text { if } & \mathit{gender}=\mathit{man} \cr
    0 & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right. \qquad (2.16)
$$

In this case, the regression intercept is the expectation for women (rather than for men) and the regression slope has switched signs. The two regressions are equivalent but the interpretation of the coefficients has changed. Therefore it is always important to understand the precise definitions of the variables, and illuminating labels are helpful. For example, labelling $X _ {1}$ as "gender" does not help distinguish between definitions (2.15) and (2.16). Instead, it is better to label $X _ {1}$ as "women" or "female" if definition (2.15) is used, or as "men" or "male" if (2.16) is used.

**Note (addendum).** Mathematical completion: Writing $X _ {1} = \mathbb{1}\lbrace\mathit{gender} = \mathit{woman}\rbrace$ in (2.15) and $\tilde{X} _ {1} = 1 - X _ {1} = \mathbb{1}\lbrace\mathit{gender} = \mathit{man}\rbrace$ in (2.16), the augmented regressor vectors are related by the nonsingular involutory transformation $\binom{\tilde{X} _ {1}}{1} = \bigl[\substack{-1\cr 0}\mkern4mu \substack{1\cr 1}\bigr]\binom{X _ {1}}{1}$, transforming $(\beta _ {1}, \beta _ {2})^{\prime} = (\mu _ {1} - \mu _ {0}, \mu _ {0})^{\prime}$ into $(\tilde{\beta} _ {1}, \tilde{\beta} _ {2})^{\prime} = \bigl[\substack{-1\cr 1}\mkern4mu \substack{0\cr 1}\bigr] (\beta _ {1}, \beta _ {2})^{\prime} = (\mu _ {0} - \mu _ {1}, \mu _ {1})^{\prime}$; both design matrices have determinant $\det 𝔼[XX^{\prime}] = \mathop{\mathrm{var}}\nolimits[X _ {1}] = p(1 - p)$ ($p := ℙ[X _ {1} = 1]$) and satisfy `Assumption 2.1` part 3 if and only if $0 \lt p \lt 1$ (and $𝔼\vert Y\vert \lt \infty$ defines $\mu _ {0}, \mu _ {1}$).

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 801-830; manuscript p. 31-32.

---

### Example (2.17 gender and marital status)

**Depends on:** Definition (2.17 dummy variable), Example (2.17 recoding a gender indicator), Definition (2.15 linear CEF model)

**Statement.**
Now suppose we have two dummy variables $X _ {1}$ and $X _ {2}$. For example, $X _ {2}=1$ if the person is married, else $X _ {2}=0$. The conditional expectation given $X _ {1}$ and $X _ {2}$ takes at most four possible values:

$$
    𝔼\left[Y \mid X _ {1}, X _ {2}\right]=\left\lbrace\begin{array}{lll}
    \mu _ {00} & \text { if } & X _ {1}=0 \text { and } X _ {2}=0 \quad \text { (unmarried men) } \cr
    \mu _ {01} & \text { if } & X _ {1}=0 \text { and } X _ {2}=1 \quad \text { (married men) } \cr
    \mu _ {10} & \text { if } & X _ {1}=1 \text { and } X _ {2}=0 \quad \text { (unmarried women) } \cr
    \mu _ {11} & \text { if } & X _ {1}=1 \text { and } X _ {2}=1 \quad \text { (married women). }
    \end{array}\right.
$$

In this case we can write the conditional mean as a linear function of $X, X _ {2}$ and their product $X _ {1} X _ {2}$ :

$$
    𝔼\left[Y \mid X _ {1}, X _ {2}\right]=\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+\beta _ {3} X _ {1} X _ {2}+\beta _ {4}
$$

where $\beta _ {1}=\mu _ {10}-\mu _ {00}, \beta _ {2}=\mu _ {01}-\mu _ {00}, \beta _ {3}=\mu _ {11}-\mu _ {10}-\mu _ {01}+\mu _ {00}$, and $\beta _ {4}=\mu _ {00}$.

We can view the coefficient $\beta _ {1}$ as the effect of gender on expected log wages for unmarried wage earners, the coefficient $\beta _ {2}$ as the effect of marriage on expected log wages for men wage earners, and the coefficient $\beta _ {3}$ as the difference between the effects of marriage on expected log wages among women and among men. Alternatively, it can also be interpreted as the difference between the effects of gender on expected log wages among married and non-married wage earners. Both interpretations are equally valid. We often describe $\beta _ {3}$ as measuring the **interaction** between the two dummy variables, or the **interaction effect**, and describe $\beta _ {3}=0$ as the case when the interaction effect is zero.

In this setting we can see that the CEF is linear in the three variables $\left(X _ {1}, X _ {2}, X _ {1} X _ {2}\right)$. To put the model in the framework of Section 2.15 we define the regressor $X _ {3}=X _ {1} X _ {2}$ and the regressor vector as

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    X _ {3} \cr
    1
    \end{array}\right) .
$$

So while we started with two dummy variables, the number of regressors (including the intercept) is four.

**Note (printed slip).** The sentence after the four-case display prints “a linear function of X, X₂ and their product X₁X₂”. Read X₁, X₂ and their product X₁X₂.

**Note (addendum).** Mathematical completion: Evaluating $\beta _ {4} + \beta _ {1}x _ {1} + \beta _ {2}x _ {2} + \beta _ {3}x _ {1}x _ {2}$ at the four points $(0, 0), (1, 0), (0, 1), (1, 1)$ gives $(\mu _ {00}, \mu _ {10}, \mu _ {01}, \mu _ {11})^{\prime} = 𝑳(\beta _ {4}, \beta _ {1}, \beta _ {2}, \beta _ {3})^{\prime}$ with unit lower-triangular matrix $𝑳$ ($\det 𝑳 = 1$), whose exact inverse yields $\beta _ {4} = \mu _ {00}$, $\beta _ {1} = \mu _ {10} - \mu _ {00}$, $\beta _ {2} = \mu _ {01} - \mu _ {00}$, and the difference-in-differences interaction $\beta _ {3} = (\mu _ {11} - \mu _ {01}) - (\mu _ {10} - \mu _ {00}) = (\mu _ {11} - \mu _ {10}) - (\mu _ {01} - \mu _ {00})$; moreover, $𝔼[XX^{\prime}] \gt 0$ holds (uniquely identifying $\beta _ {1}, \ldots, \beta _ {4}$ under $𝔼\vert Y\vert \lt \infty$) if and only if all four cells have strictly positive probability $ℙ[X _ {1} = j, X _ {2} = \ell] \gt 0$ for $(j, \ell) \in \lbrace0, 1\rbrace^{2}$.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 832-864; manuscript p. 32.

---

### Example (2.17 three race categories)

**Depends on:** Definition (2.17 dummy variable), Definition (2.15 linear CEF model)

**Statement.**
We started this section by saying that the conditional expectation is linear whenever all regressors take only a finite number of possible values. How can we see this? Take a **categorical** variable, such as *race*. For example, we earlier divided *race* into three categories. We can record categorical variables using numbers to indicate each category, for example

$$
    X _ {3}=\left\lbrace\begin{array}{lll}
    1 & \text { if } & \mathit{white} \cr
    2 & \text { if } & \mathit{Black} \cr
    3 & \text { if } & \mathit{other.}
    \end{array}\right.
$$

When doing so, the values of $X _ {3}$ have no meaning in terms of magnitude, they simply indicate the relevant category.

When the regressor is categorical the conditional expectation of $Y$ given $X _ {3}$ takes a distinct value for each possibility:

$$
    𝔼\left[Y \mid X _ {3}\right]=\left\lbrace\begin{array}{lll}
    \mu _ {1} & \text { if } & X _ {3}=1 \cr
    \mu _ {2} & \text { if } & X _ {3}=2 \cr
    \mu _ {3} & \text { if } & X _ {3}=3 .
    \end{array}\right.
$$

This is not a linear function of $X _ {3}$ itself, but it can be made a linear function by constructing dummy variables for two of the three categories. For example

$$
    \begin{aligned}
    & X _ {4}=\left\lbrace\begin{array}{llc}
    1 & \text { if } & \mathit{Black} \cr
    0 & \text { if } & \mathit{not\nobreakspace Black}
    \end{array}\right. \cr
    & X _ {5}=\left\lbrace\begin{array}{llc}
    1 & \text { if } & \mathit{other} \cr
    0 & \text { if } & \mathit{not\nobreakspace other} .
    \end{array}\right.
    \end{aligned}
$$

In this case, the categorical variable $X _ {3}$ is equivalent to the pair of dummy variables $\left(X _ {4}, X _ {5}\right)$. The explicit relationship is

$$
    X _ {3}=\left\lbrace\begin{array}{lll}
    1 & \text { if } & X _ {4}=0 \text { and } X _ {5}=0 \cr
    2 & \text { if } & X _ {4}=1 \text { and } X _ {5}=0 \cr
    3 & \text { if } & X _ {4}=0 \text { and } X _ {5}=1 .
    \end{array}\right.
$$

Given these transformations, we can write the conditional expectation of $Y$ as a linear function of $X _ {4}$ and $X _ {5}$

$$
    𝔼\left[Y \mid X _ {3}\right]=𝔼\left[Y \mid X _ {4}, X _ {5}\right]=\beta _ {1} X _ {4}+\beta _ {2} X _ {5}+\beta _ {3} .
$$

We can write the CEF as either $𝔼\left[Y \mid X _ {3}\right]$ or $𝔼\left[Y \mid X _ {4}, X _ {5}\right]$ (they are equivalent), but it is only linear as a function of $X _ {4}$ and $X _ {5}$.

This setting is similar to the case of two dummy variables, with the difference that we have not included the interaction term $X _ {4} X _ {5}$. This is because the event $\left\lbrace X _ {4}=1\right.$ and $\left.X _ {5}=1\right\rbrace$ is empty by construction, so $X _ {4} X _ {5}=0$ by definition.

**Note (addendum).** Mathematical completion: Because $\Phi(x _ {3}) := (\mathbb{1}\lbrace x _ {3} = 2\rbrace, \mathbb{1}\lbrace x _ {3} = 3\rbrace)$ maps ${\lbrace1, 2, 3\rbrace}$ bijectively onto $\lbrace(0, 0), (1, 0), (0, 1)\rbrace$ with Borel inverse $x _ {3} = 1 + x _ {4} + 2x _ {5}$, the generated $\text{sub-}\sigma$-algebras coincide ($\sigma(X _ {3}) = \sigma(X _ {4}, X _ {5})$ by Davidson (1994, Theorem 10.4)), proving $𝔼[Y \mid X _ {3}] = 𝔼[Y \mid X _ {4}, X _ {5}]$ $ℙ$-almost surely whenever $𝔼\vert Y\vert \lt \infty$, with $\beta _ {3} = \mu _ {1}$, $\beta _ {1} = \mu _ {2} - \mu _ {1}$, and $\beta _ {2} = \mu _ {3} - \mu _ {1}$. Note also the *dummy-variable trap*: including a third category indicator $X _ {6} := \mathbb{1}\lbrace X _ {3} = 1\rbrace$ alongside $(X _ {4}, X _ {5}, 1)^{\prime}$ violates `Assumption 2.1` part 3 because $X _ {4} + X _ {5} + X _ {6} - 1 = 0$ identically, whereas $(X _ {4}, X _ {5}, 1)^{\prime}$ has positive definite design matrix if and only if $ℙ[X _ {3} = j] \gt 0$ for all $j \in \lbrace1, 2, 3\rbrace$.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 882-937; manuscript p. 33.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

[Next part](part_02.md)
