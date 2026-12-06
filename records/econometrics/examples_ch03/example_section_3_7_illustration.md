[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (Section 3.7 Illustration)

**Depends on:** Theorem 3.1

**Statement.**
We illustrate the least squares estimator in practice with the data set used to calculate the estimates reported in Chapter 2. This is the March 2009 Current Population Survey, which has extensive information on the U.S. population. This data set is described in more detail in Section 3.22. For this illustration we use the sub-sample of married (spouse present) Black female wage earners with 12 years potential work experience. This sub-sample has 20 observations ${ }^{2}$.

In Table 3.1 we display the observations for reference. Each row is an individual observation which are the data for an individual person. The columns correspond to the variables (measurements) for the individuals. The second column is the reported *wage* (total annual earnings divided by hours worked). The third column is the natural logarithm of the wage. The fourth column is years of *education*. The fifth and six columns are further transformations, specifically the square of *education* and the product of *education* and log(*wage*). The bottom row are the sums of the elements in that column.

Table 3.1: Observations From CPS Data Set
| Observation | wage | log(wage) | education | education ${ }^{2}$ | education $\times \log$ (wage) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | 37.93 | 3.64 | 18 | 324 | 65.44 |
| 2 | 40.87 | 3.71 | 18 | 324 | 66.79 |
| 3 | 14.18 | 2.65 | 13 | 169 | 34.48 |
| 4 | 16.83 | 2.82 | 16 | 256 | 45.17 |
| 5 | 33.17 | 3.50 | 16 | 256 | 56.03 |
| 6 | 29.81 | 3.39 | 18 | 324 | 61.11 |
| 7 | 54.62 | 4.00 | 16 | 256 | 64.00 |
| 8 | 43.08 | 3.76 | 18 | 324 | 67.73 |
| 9 | 14.42 | 2.67 | 12 | 144 | 32.03 |
| 10 | 14.90 | 2.70 | 16 | 256 | 43.23 |
| 11 | 21.63 | 3.07 | 18 | 324 | 55.44 |
| 12 | 11.09 | 2.41 | 16 | 256 | 38.50 |
| 13 | 10.00 | 2.30 | 13 | 169 | 29.93 |
| 14 | 31.73 | 3.46 | 14 | 196 | 48.40 |
| 15 | 11.06 | 2.40 | 12 | 144 | 28.84 |
| 16 | 18.75 | 2.93 | 16 | 256 | 46.90 |
| 17 | 27.35 | 3.31 | 14 | 196 | 46.32 |
| 18 | 24.04 | 3.18 | 16 | 256 | 50.76 |
| 19 | 36.06 | 3.59 | 18 | 324 | 64.53 |
| 20 | 23.08 | 3.14 | 16 | 256 | 50.22 |
| Sum | 515 | 62.64 | 314 | 5010 | 995.86 |

Putting the variables into the standard regression notation, let $Y _ {i}$ be $\log$ (*wage*) and $X _ {i}$ be years of *education* and an intercept. Then from the column sums in Table 3.1 we have

$$
    \sum _ {i=1}^{n} X _ {i} Y _ {i}=\binom{995.86}{62.64}
$$

and

$$
    \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}=\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right) .
$$

Taking the inverse we obtain

$$
    \left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}=\left(\begin{array}{cc}
    0.0125 & -0.196 \cr
    -0.196 & 3.124
    \end{array}\right) .
$$

Thus by matrix multiplication

$$
    \widehat{\beta}=\left(\begin{array}{cc}
    0.0125 & -0.196 \cr
    -0.196 & 3.124
    \end{array}\right)\binom{995.86}{62.64}=\binom{0.155}{0.698} .
$$

In practice the regression estimates $\widehat{\beta}$ are computed by computer software without the user taking the explicit steps listed above. However, it is useful to understand that the least squares estimator can be calculated by simple algebraic operations. If your data is in a spreadsheet similar to Table 3.1, then the listed transformations (logarithm, squares, cross-products, column sums) can be computed by spreadsheet operations. $\widehat{\beta}$ could then be calculated by matrix inversion and multiplication. Once again, this is rarely done by applied economists because computer software is available to ease the process.

We often write the estimated equation using the format

$$
    \widehat{\log (\textit{wage})}=0.155 \textit{education}+0.698 . \qquad (3.12)
$$

An interpretation of the estimated equation is that each year of education is associated with a 16\% increase in mean wages.

Another use of the estimated equation (3.12) is for prediction. Suppose one individual has 12 years of education and a second has 16. Using (3.12) we find that the first's expected log wage is

$$
    \widehat{\log (\textit{wage})}=0.155 \times 12+0.698=2.56
$$

and for the second

$$
    \widehat{\log (\textit{wage})}=0.155 \times 16+0.698=3.18 .
$$

Equation (3.12) is called a **bivariate regression** as there are two variables. It is also called a **simple regression** as there is a single regressor. A **multiple regression** has two or more regressors and allows a more detailed investigation. Let's take an example similar to (3.12) but include all levels of experience. This time we use the sub-sample of single (never married) Asian men which has 268 observations. Including as regressors years of potential work experience (*experience*) and its square (*experience* ${ }^{2}$ /100) (we divide by 100 to simplify reporting) we obtain the estimates

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \qquad (3.13)
$$

These estimates suggest a 14\% increase in mean wages per year of education holding experience constant.

${ }^{2}$ This sample was selected specifically so that it has a small number of observations, facilitating exposition.

**Note (printed slip).** The matrix product displayed for the estimate of β cannot be reproduced from the rounded numbers as printed: multiplying the printed inverse by the printed vector gives about (0.171, 0.499), not the printed (0.155, 0.698). The inverse is shown to too few digits for a product that nearly cancels. Solving the two normal equations with the printed sums gives about (0.155, 0.702), in line with the printed result.

**Note (addendum).** Mathematical completion: Numerically, $\det\bigl(\substack{5010\cr 314}\mkern4mu \substack{314\cr 20}\bigr) = 5010(20) - 314^{2} = 1604 \gt 0$, so the exact inverse is $\frac{1}{1604}\bigl(\substack{20\cr -314}\mkern4mu \substack{-314\cr 5010}\bigr) \approx \bigl(\substack{0.01246883\cr -0.19576060}\mkern4mu \substack{-0.19576060\cr 3.12344140}\bigr)$, and using unrounded logarithms from the 20 wages in Table 3.1 ($\sum _ {i=1}^{20} X _ {i}Y _ {i} \approx (995.8540, 62.6381)^{\prime}$) yields $\widehat{\beta} \approx (0.15505, 0.69762)^{\prime}$, rounding to $(0.155, 0.698)^{\prime}$ (see printed-slip note; also $0.155 \times 12 + 0.698 = 2.558 \approx 2.56$ and $0.155 \times 16 + 0.698 = 3.178 \approx 3.18$). Regarding the verbal interpretation ("16% [or 14%] increase in mean wages"): in $\widehat{\log(\textit{wage})} = \widehat{\beta} _ {1}\textit{education} + \dots$, a one-year increase in education shifts fitted log wages by $\widehat{\beta} _ {1} = 0.155$, which exponentiates to a multiplicative factor $\exp(0.155) - 1 \approx 0.1677$ ($16.8{\char"25}$, approximated via $\exp(\delta) - 1 \approx \delta$ as $15.5{\char"25}$; in (3.13), $\exp(0.143) - 1 \approx 15.4{\char"25}$ vs $14.3{\char"25}$); furthermore, by strict convexity of $\exp$ (`hansen_2022_probabilitystatistics :: Theorem A.7`, `Result (Jensen's Inequality B.2)`), $𝔼[\textit{wage} \mid X] = \exp(X^{\prime}\beta)𝔼[\exp(e) \mid X]$ scales by $\exp(\beta _ {1})$ per year of education only if $𝔼[\exp(e) \mid X]$ does not depend on *education*.

**Note.** Section 3.7 Illustration. Source passage: Ch_03/Ch_03.md, lines 254-344, 1613-1613; manuscript p. 68-70.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
