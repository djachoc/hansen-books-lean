<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch03.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 14 entries (14 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (3.2 wage equation data)

**Depends on:** none

**Statement.**
For example, supposing we are interested in estimating a wage equation, we would use a dataset with observations on wages (or weekly earnings), education, experience (or age), and demographic characteristics (gender, race, location). One possible dataset is the Current Population Survey (CPS), a survey of U.S. households which includes questions on employment, income, education, and demographic characteristics.

**Note.** Section 3.2 Samples. Source passage: Ch_03/Ch_03.md, lines 18-18; manuscript p. 61.

---

### Example (3.3 variance from sample moments)

**Depends on:** Definition (3.3 moment estimator), Definition (3.3 plug-in estimator)

**Statement.**
For example, if $h(y)=\left(y, y^{2}\right)^{\prime}$ then $\widehat{\mu} _ {1}=n^{-1} \sum _ {i=1}^{n} Y _ {i}$ and $\widehat{\mu} _ {2}=$ $n^{-1} \sum _ {i=1}^{n} Y _ {i}^{2}$.

Now suppose that we are interested in a nonlinear function of a set of moments.
For example, consider the variance of $Y$

$$
    \sigma^{2}=\mathop{\mathrm{var}}\nolimits[Y]=𝔼\left[Y^{2}\right]-(𝔼[Y])^{2} .
$$

Take the example of the variance $\sigma^{2}=\mathop{\mathrm{var}}\nolimits[Y]$. Its moment estimator is

$$
    \widehat{\sigma}^{2}=\widehat{\mu} _ {2}-\widehat{\mu} _ {1}^{2}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}\right)^{2} .
$$

This is not the only possible estimator for $\sigma^{2}$ (there is also the well-known bias-corrected estimator) but $\widehat{\sigma}^{2}$ is a straightforward and simple choice.

**Note (addendum).** Mathematical completion: For any $n \ge 1$ and $Y _ {1}, \dots, Y _ {n} \in ℝ$, expanding $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} = \sum _ {i=1}^{n} Y _ {i}^{2} - 2\bar{Y}\sum _ {i=1}^{n} Y _ {i} + n\bar{Y}^{2} = \sum _ {i=1}^{n} Y _ {i}^{2} - n\bar{Y}^{2}$ yields $\widehat{\sigma}^{2} = \widehat{\mu} _ {2} - \widehat{\mu} _ {1}^{2} = n^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \ge 0$ (with $\widehat{\sigma}^{2} = 0 \iff Y _ {1} = \dots = Y _ {n}$), while under i.i.d. draws from $F$ with $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$, $𝔼[\widehat{\sigma}^{2}] = \frac{n-1}{n}\sigma^{2}$ (`hansen_2022_probabilitystatistics :: Theorem 6.3`), motivating the unbiased divisor $n - 1$ for $n \ge 2$.

**Note.** Section 3.3 Moment Estimators. Source passage: Ch_03/Ch_03.md, lines 77-77, 79-84, 90-96; manuscript p. 63.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (3.5 simulated one-regressor fit)

**Depends on:** Definition 3.1, Definition (3.4 sum of squared errors), Result (3.5 scalar least squares coefficient)

**Statement.**
For simplicity, we start by considering the case $k=1$ so that there is a scalar regressor $X$ and a scalar coefficient $\beta$. To illustrate, Figure 3.1(a) displays a scatter plot ${ }^{1}$ of 20 pairs $\left(Y _ {i}, X _ {i}\right)$.

The sum of squared errors $\mathop{\mathrm{SSE}}\nolimits(\beta)$ is a function of $\beta$. Given $\beta$ we calculate the "error" $Y _ {i}-X _ {i} \beta$ by taking the vertical distance between $Y _ {i}$ and $X _ {i} \beta$. This can be seen in Figure 3.1(a) by the vertical lines which connect the observations to the straight line. These vertical lines are the errors $Y _ {i}-X _ {i} \beta$. The sum of squared errors is the sum of the 20 squared lengths.

This is a quadratic function of $\beta$. The sum of squared error function is displayed in Figure 3.1(b) over the range [2,4]. The coefficient $\beta$ ranges along the $x$-axis. The sum of squared errors $\mathop{\mathrm{SSE}}\nolimits(\beta)$ as a function of $\beta$ is displayed on the $y$-axis.

For example, the minimizer of the sum of squared error function displayed in Figure 3.1(b) is $\widehat{\beta}=3.07$, and is marked on the x-axis.

*[Figure 3.1: image not reproduced; see manuscript p. 65.]*
(a) Deviation from Fitted Line    (b) Sum of Squared Error Function
Figure 3.1: Regression With One Regressor

${ }^{1}$ The observations were generated by simulation as $X \sim U[0,1]$ and $Y \sim \mathrm{\nobreakspace N}[3 X, 1]$.

**Note.** The scalar coefficient result in Section 3.5 gives the quadratic expansion and minimizer (3.7) used for this fit. Section 3.5 Solving for Least Squares with One Regressor. Source passage: Ch_03/Ch_03.md, lines 126-128, 136-136, 145-145, 156-158, 1611-1611; manuscript p. 64-65.

---

### Example (3.6 regression plane and SSE contours)

**Depends on:** Definition 3.1, Definition (3.4 sum of squared errors)

**Statement.**
To illustrate, Figure 3.2 displays a scatter plot of 100 triples $\left(Y _ {i}, X _ {1 i}, X _ {2 i}\right)$. The regression function $x^{\prime} \beta=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}$ is a 2-dimensional surface and is shown as the plane in Figure 3.2.

The sum of squared errors $\mathop{\mathrm{SSE}}\nolimits(\beta)$ is a function of the vector $\beta$. For any $\beta$ the error $Y _ {i}-X _ {i}^{\prime} \beta$ is the vertical distance between $Y _ {i}$ and $X _ {i}^{\prime} \beta$. This can be seen in Figure 3.2 by the vertical lines which connect the observations to the plane. As in the single regressor case these vertical lines are the errors $e _ {i}=Y _ {i}-$ $X _ {i}^{\prime} \beta$. The sum of squared errors is the sum of the 100 squared lengths.

As in the single regressor case this is a quadratic function in $\beta$. The difference is that in the multiple regressor case this is a vector-valued quadratic function. To visualize the sum of squared errors function Figure 3.3(a) displays $\mathrm{SSE}(\beta)$. Another way to visualize a 3-dimensional surface is by a contour plot. A contour plot of the same $\mathop{\mathrm{SSE}}\nolimits(\beta)$ function is shown in Figure 3.3(b). The contour lines are points in the $\left(\beta _ {1}, \beta _ {2}\right)$ space where $\mathop{\mathrm{SSE}}\nolimits(\beta)$ takes the same value. The contour lines are elliptical because $\mathop{\mathrm{SSE}}\nolimits(\beta)$ is quadratic.

*[Figure 3.2: image not reproduced; see manuscript p. 66.]*
Figure 3.2: Regression with Two Variables

*[Figure 3.3: image not reproduced; see manuscript p. 67.]*
(a) Sum of Squared Error Function    (b) SSE Contour
Figure 3.3: SSE with Two Regressors

Returning to the example sum of squared errors function $\mathop{\mathrm{SSE}}\nolimits(\beta)$ displayed in Figure 3.3, the least squares estimator $\widehat{\beta}$ is the the pair $\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ which minimize this function; visually it is the low spot in the 3-dimensional graph, and is marked in Figure 3.3(b) as the center point of the contour plots.

**Note (printed slip).** Section 3.6 says that with several regressors the sum of squared errors “is a vector-valued quadratic function”. SSE(β) is a scalar; read: a quadratic function of the vector β.

**Note (addendum).** Mathematical completion: By the Pythagorean quadratic identity $\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}) + (\beta - \widehat{\beta})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta})$ (`Theorem 3.1`), when $k = 2$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = 2$ so $𝑿^{\prime}𝑿 = 𝑯\mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \lambda _ {2})𝑯^{\prime} \gt 0$ ($\lambda _ {1}, \lambda _ {2} \gt 0$, $𝑯^{\prime}𝑯 = 𝑰 _ {2}$; item 4 of `Theorem A.4`), setting rotated coordinates $z := 𝑯^{\prime}(\beta - \widehat{\beta})$ rewrites each contour $\lbrace\beta \in ℝ^{2} : \mathop{\mathrm{SSE}}\nolimits(\beta) = c\rbrace$ as $\lambda _ {1}z _ {1}^{2} + \lambda _ {2}z _ {2}^{2} = c - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$, which is empty for $c \lt \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$, the singleton $\lbrace\widehat{\beta}\rbrace$ at $c = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$, and a non-degenerate ellipse with semi-axes $\sqrt{(c - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}))/\lambda _ {j}}$ for every $c \gt \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$ (degenerating into parallel lines if $\mathop{\mathrm{rank}}\nolimits(𝑿) = 1$).

**Note.** Section 3.6 Solving for Least Squares with Multiple Regressors. Source passage: Ch_03/Ch_03.md, lines 166-168, 176-179, 203-205, 215-215; manuscript p. 65-67.

---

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

---

### Example (3.11 projection on a constant)

**Depends on:** Definition (3.11 projection and hat matrix), Definition (3.3 sample mean)

**Statement.**
A special example of a projection matrix occurs when $𝑿=𝟏 _ {n}$ is an $n$-vector of ones. Then

$$
    𝑷=𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime}=\frac{1}{n} 𝟏 _ {n} 𝟏 _ {n}^{\prime} .
$$

Note that in this case

$$
    𝑷 𝒀=𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime} 𝒀=𝟏 _ {n} \bar{Y}
$$

creates an $n$-vector whose elements are the sample mean $\bar{Y}$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ so $𝟏 _ {n}^{\prime}𝟏 _ {n} = \sum _ {i=1}^{n} 1 = n \gt 0$ is invertible with $(𝟏 _ {n}^{\prime}𝟏 _ {n})^{-1} = n^{-1}$. Every entry of $𝑷 = n^{-1}𝟏 _ {n}𝟏 _ {n}^{\prime}$ equals ${1}/n$, giving complete-balance leverage $h _ {11} = \dots = h _ {nn} = 1/n$, $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits(𝑷) = 1$, and $(𝑷𝒀) _ {i} = \sum _ {j=1}^{n} n^{-1}Y _ {j} = \bar{Y}$ for $1 \le i \le n$.

**Note.** Section 3.11 Projection Matrix. Source passage: Ch_03/Ch_03.md, lines 559-571; manuscript p. 73.

---

### Example (3.12 demeaning by an annihilator)

**Depends on:** Definition (3.12 annihilator matrix), Example (3.11 projection on a constant), Definition (3.3 sample mean)

**Statement.**
As discussed in the previous section, a special example of a projection matrix occurs when $𝑿=𝟏 _ {n}$ is an $n$-vector of ones, so that $𝑷=𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime}$. The associated annihilator matrix is

$$
    𝑴=𝑰 _ {n}-𝑷=𝑰 _ {n}-𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime} .
$$

While $𝑷$ creates a vector of sample means, $𝑴$ creates demeaned values:

$$
    𝑴 𝒀=𝒀-𝟏 _ {n} \bar{Y} .
$$

For simplicity we will often write the right-hand-side as $𝒀-\bar{Y}$. The $i^{t h}$ element is $Y _ {i}-\bar{Y}$, the **demeaned** value of $Y _ {i}$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$; the centering matrix $𝑴 = 𝑰 _ {n} - n^{-1}𝟏 _ {n}𝟏 _ {n}^{\prime}$ is symmetric and idempotent with $\mathop{\mathrm{rank}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑴) = n - 1$ ($𝑴 = 𝟎$ at $n = 1$), $𝑴𝟏 _ {n} = 𝟎 _ {n}$, and for any $𝒀, 𝒁 \in ℝ^{n}$, $𝒀^{\prime}𝑴𝒁 = (𝑴𝒀)^{\prime}(𝑴𝒁) = \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})(Z _ {i} - \bar{Z})$.

**Note.** Section 3.12 Annihilator Matrix. Source passage: Ch_03/Ch_03.md, lines 651-663; manuscript p. 75.

---

### Example (3.15 projection onto a plane)

**Depends on:** Definition (3.15 column space and fitted projection), Definition (3.8 fitted value and residual)

**Statement.**
To visualize examine Figure 3.4. This displays the case $n=3$ and $k=2$. Displayed are three vectors $𝒀, 𝑿 _ {1}$, and $𝑿 _ {2}$, which are each elements of $ℝ^{3}$. The plane created by $𝑿 _ {1}$ and $𝑿 _ {2}$ is the range space $ℛ(𝑿)$. Regression fitted values are linear combinations of $𝑿 _ {1}$ and $𝑿 _ {2}$ and so lie on this plane. The fitted value $\widehat{𝒀}$ is the vector on this plane closest to $𝒀$. The residual $\widehat{𝒆}=𝒀-\widehat{𝒀}$ is the difference between the two. The angle between the vectors $\widehat{𝒀}$ and $\widehat{𝒆}$ is 90°, and therefore they are orthogonal as shown.

*[Figure 3.4: image not reproduced; see manuscript p. 77.]*
Figure 3.4: Projection of $𝒀$ onto $𝑿 _ {1}$ and $𝑿 _ {2}$

**Note.** Section 3.15 Projections. Source passage: Ch_03/Ch_03.md, lines 779-782; manuscript p. 77.

---

### Example (3.18 demeaning by residual regression)

**Depends on:** Theorem 3.5, Definition (3.3 sample mean)

**Statement.**
A common application of the FWL theorem is the demeaning formula for regression obtained in (3.18). Partition $𝑿=\left[𝑿 _ {1} 𝑿 _ {2}\right]$ where $𝑿 _ {1}=𝟏 _ {n}$ is a vector of ones and $𝑿 _ {2}$ is a matrix of observed regressors. In this case $𝑴 _ {1}=𝑰 _ {n}-𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime}$. Observe that $\widetilde{𝑿} _ {2}=𝑴 _ {1} 𝑿 _ {2}=𝑿 _ {2}-\overline{𝑿} _ {2}$ and $𝑴 _ {1} 𝒀=𝒀-\overline{𝒀}$ are the "demeaned" variables. The FWL theorem says that $\widehat{\beta} _ {2}$ is the OLS estimate from a regression of $Y _ {i}-\bar{Y}$ on $X _ {2 i}-\bar{X} _ {2}$ :

$$
    \widehat{\beta} _ {2}=\left(\sum _ {i=1}^{n}\left(X _ {2 i}-\bar{X} _ {2}\right)\left(X _ {2 i}-\bar{X} _ {2}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(X _ {2 i}-\bar{X} _ {2}\right)\left(Y _ {i}-\bar{Y}\right)\right) .
$$

This is (3.18).

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {i=1}^{n} X _ {i}\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-\bar{Y}\right)\right) \cr
    & =\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(Y _ {i}-\bar{Y}\right)\right) . \qquad (3.18)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In matrix notation, $\overline{𝑿} _ {2}$ and $\overline{𝒀}$ denote the rank-one mean matrices $𝟏 _ {n}\bar{X} _ {2}^{\prime} \in ℝ^{n \times k _ {2}}$ ($\bar{X} _ {2} := n^{-1}𝑿 _ {2}^{\prime}𝟏 _ {n}$) and $𝟏 _ {n}\bar{Y} \in ℝ^{n}$, respectively, and invertibility in the displayed formula requires $n \ge k _ {2} + 1$ and $\sum _ {i=1}^{n}(X _ {2i} - \bar{X} _ {2})(X _ {2i} - \bar{X} _ {2})^{\prime} \gt 0$ (`Result (3.9 least squares with demeaned regressors)`). By `Theorem 3.5`, this demeaned regression without an intercept also returns the exact full-regression residual vector $\widehat{𝒆}$, although $k _ {1} = 1$ intercept degree of freedom was absorbed in demeaning (so homoskedastic variance estimation divides $\widehat{𝒆}^{\prime}\widehat{𝒆}$ by $n - k _ {2} - 1$, not $n - k _ {2}$).

**Note.** Section 3.18 Residual Regression. Source passage: Ch_03/Ch_03.md, lines 1004-1010; manuscript p. 81.

---

### Example (3.19 leverage in wage regressions)

**Depends on:** Example (Section 3.7 Illustration), Definition (3.19 maximum leverage)

**Statement.**
The maximal leverage value (3.41) will change depending on the choice of regressors. For example, consider equation (3.13), the wage regression for single Asian men which has $n=268$ observations. This regression has $\bar{h}=0.33$. If the squared experience regressor is omitted the leverage drops to $\bar{h}=0.10$. If a cubic in experience is added it increases to $\bar{h}=0.76$. And if a fourth and fifth power are added it increases to $\bar{h}=0.99$.

**Referenced equations:**

$$
    \bar{h}=\max _ {1 \leq i \leq n} h _ {i i} . \qquad (3.41)
$$

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \qquad (3.13)
$$

**Note (addendum).** Mathematical completion: The monotonic increase of $\bar{h}$ (${0.10 \to 0.33 \to 0.76 \to 0.99}$) as polynomial powers are added is an instance of **pointwise leverage monotonicity** in nested full-rank designs: for $𝑿 = [𝑿 _ {1}\mkern5mu 𝑿 _ {2}]$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k _ {1} + k _ {2}$ and $\widetilde{𝑿} _ {2} := 𝑴 _ {1}𝑿 _ {2}$, orthogonality $𝑿 _ {1}^{\prime}\widetilde{𝑿} _ {2} = 𝟎$ yields $𝑷 _ {[𝑿 _ {1},𝑿 _ {2}]} = 𝑷 _ {1} + \widetilde{𝑿} _ {2}(\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})^{-1}\widetilde{𝑿} _ {2}^{\prime}$ (Magnus and Neudecker (2019, Theorem 2.8)), whose $(i, i)$ entry satisfies $h _ {ii}([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = h _ {ii}(𝑿 _ {1}) + \widetilde{X} _ {2i}^{\prime}(\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})^{-1}\widetilde{X} _ {2i} \ge h _ {ii}(𝑿 _ {1})$ for **every** $i = 1, \dots, n$, and hence $\bar{h}([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) \ge \bar{h}(𝑿 _ {1})$.

**Note.** Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1059-1059; manuscript p. 82.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Example (3.21 influential simulated observation)

**Depends on:** Definition (3.21 influential observation), Definition 3.1

**Statement.**
For illustration consider Figure 3.5 which shows a scatter plot of realizations $\left(Y _ {i}, X _ {i}\right)$. The 25 observations shown with the open circles are generated by $X _ {i} \sim U[1,10]$ and $Y _ {i} \sim \mathrm{\nobreakspace N}\left(X _ {i}, 4\right)$. The $26^{t h}$ observation shown with the filled circle is $X _ {26}=9, Y _ {26}=0$. (Imagine that $Y _ {26}=0$ was incorrectly recorded due to a mistaken key entry.) The figure shows both the least squares fitted line from the full sample and that obtained after deletion of the $26^{t h}$ observation from the sample. In this example we can see how the $26^{t h}$ observation (the "outlier") greatly tilts the least squares fitted line towards the $26{ }^{t h}$ observation. In fact, the slope coefficient decreases from 0.97 (which is close to the true value of 1.00) to 0.56, which is substantially reduced. Neither $Y _ {26}$ nor $X _ {26}$ are unusual values relative to their marginal distributions so this outlier would not have been detected from examination of the marginal distributions of the data. The change in the slope coefficient of -0.41 is meaningful and should raise concern to an applied economist.

*[Figure 3.5: image not reproduced; see manuscript p. 85.]*
Figure 3.5: Impact of an Influential Observation on the Least-Squares Estimator

**Note (addendum).** Mathematical completion: By `Theorem 3.4` and (3.48) applied to simple regression with an intercept, adding observation $i$ shifts the slope coefficient by $\widehat{\beta} _ {1} - \widehat{\beta} _ {(-i),1} = \frac{(X _ {i} - \bar{X})\widetilde{e} _ {i}}{\sum _ {j=1}^{n}(X _ {j} - \bar{X})^{2}} = \frac{(X _ {i} - \bar{X})\widehat{e} _ {i}}{(1 - h _ {ii})\sum _ {j=1}^{n}(X _ {j} - \bar{X})^{2}}$; for $i = 26$, $X _ {26} = 9 \gt \bar{X}$ and $\widetilde{e} _ {26} = 0 - \widetilde{Y} _ {26} \lt 0$ have opposite signs, algebraically forcing the negative tilt $\widehat{\beta} _ {1} - \widehat{\beta} _ {(-26),1} \approx 0.56 - 0.97 = -0.41 \lt 0$.

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1178-1178, 1188-1189; manuscript p. 84-85.

---

### Example (3.21 influential wage observation)

**Depends on:** Example (Section 3.7 Illustration), Definition (3.21 maximum prediction change), Definition (3.19 leverage value)

**Statement.**
For an empirical illustration consider the log wage regression (3.13) for single Asian men. This regression, which has 268 observations, has $\text{Influence}=0.29$. This means that the most influential observation, when deleted, changes the predicted (fitted) value of the dependent variable $\log$ (*wage*) by 0.29, or equivalently the average wage by 29\%. This is a meaningful change and suggests further investigation. We examine the influential observation, and find that its leverage $h _ {i i}$ is 0.33. It is a moderately large leverage value, meaning that the regressor $X _ {i}$ is somewhat unusual. Examining further, we find that this individual is 65 years old with 8 years education, so that his potential work experience is 51 years. This is the highest experience in the subsample – the next highest is 41 years. The large leverage is due to his unusual characteristics (very low education and very high experience) within this sample. Essentially, regression (3.13) is attempting to estimate the conditional mean at $\textit{experience}=51$ with only one observation. It is not surprising that this observation determines the fit and is thus influential. A reasonable conclusion is the regression function can only be estimated over a smaller range of *experience*. We restrict the sample to individuals with less than 45 years experience, re-estimate, and obtain the following estimates.

$$
    \widehat{\log (\textit{wage})}=0.144 \textit{education}+0.043 \textit{experience}-0.095 \textit{experience}^{2} / 100+0.531 . \qquad (3.49)
$$

For this regression, we calculate that $\text{Influence}=0.11$, which is greatly reduced relative to the regression (3.13). Comparing (3.49) with (3.13), the slope coefficient for education is essentially unchanged, but the coefficients on experience and its square have slightly increased.

By eliminating the influential observation equation (3.49) can be viewed as a more robust estimate of the conditional mean for most levels of *experience*. Whether to report (3.13) or (3.49) in an application is largely a matter of judgment.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \qquad (3.13)
$$

**Note (addendum).** Mathematical completion: A shift of $\vert\widehat{Y} _ {i} - \widetilde{Y} _ {i}\vert = 0.29$ in fitted $\log(\textit{wage})$ corresponds to a first-order log-point approximation of $29{\char"25}$ (exact multiplicative factor $\exp(0.29) - 1 \approx +33.6{\char"25}$ or $\exp(-0.29) - 1 \approx -25.2{\char"25}$ on $\exp(\widehat{Y} _ {i}){}$), and combining $\vert h _ {ii}\widetilde{e} _ {i}\vert = 0.29$ with $h _ {i i} = 0.33$ at the $\textit{experience} = 51$ observation implies a leave-one-out prediction error magnitude $\vert\widetilde{e} _ {i}\vert \approx 0.29/0.33 \approx 0.88$ and full-sample residual magnitude $\vert\widehat{e} _ {i}\vert = (1 - h _ {ii})\vert\widetilde{e} _ {i}\vert \approx 0.59$ (`Theorem 3.7`).

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1214-1222; manuscript p. 86.

---

### Example (3.24 powers of work experience)

**Depends on:** Definition (3.24 reciprocal condition number), Example (Section 3.7 Illustration), Procedure (3.24 regressor orthogonalization)

**Statement.**
To illustrate, consider a wage regression using the sample from (3.13) on powers of experience $X$ from 1 through $k$ (e.g. $X, X^{2}, X^{3}, \ldots, X^{k}$ ). We calculated the reciprocal condition number $C$ for each $k$, and found that $C$ is decreasing as $k$ increases, indicating increasing ill-conditioning. Indeed, for $k=5$, we find $C=\text{6e-17}$, which is lower than double precision accuracy. This means that a regression on $\left(X, X^{2}, X^{3}, X^{4}, X^{5}\right)$ is ill-conditioned. The regressor matrix, however, is not singular. The low value of $C$ is not due to algebraic singularity but rather is due to a lack of balance and high collinearity.

Ill-conditioned regressors have the potential problem that the numerical results (the reported coefficient estimates) will be inaccurate. It may not be a concern in most applications as this only occurs in extreme cases. Nevertheless, we should try and avoid ill-conditioned regressions whenever possible.

There are strategies which can reduce or even eliminate ill-conditioning. Often it is sufficient to rescale the regressors. A simple rescaling which often works for non-negative regressors is to divide each by its sample mean, thus replace $X _ {j i}$ with $X _ {j i} / \bar{X} _ {j}$. In the above example with the powers of experience, this means replacing $X _ {i}^{2}$ with $X _ {i}^{2} /\left(n^{-1} \sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right)$, etc. Doing so dramatically reduces the ill-conditioning. With this scaling, regressions for $k \leq 11$ satisfy $C \geq \text{1e-15}$. Another rescaling specific to a regression with powers is to first rescale the regressor to lie in [-1,1] before taking powers. With this scaling, regressions for $k \leq 16$ satisfy $C \geq \text{1e-15}$. A simpler scaling option is to rescale the regressor to lie in [0,1] before taking powers. With this scaling, regressions for $k \leq 9$ satisfy $C \geq \text{1e-15}$. This is often sufficient for applications.

If we apply this method to the above example, we obtain a condition number close to 1 for $k \leq 20$.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \qquad (3.13)
$$

**Note (addendum).** Mathematical completion: Algebraic non-singularity of $𝑿 = [X _ {i}, X _ {i}^{2}, \dots, X _ {i}^{k}] _ {i=1}^{n} \in ℝ^{n \times k}$ follows from the Vandermonde determinant (Horn and Johnson (2012, Section 0.9.11)): if the sample contains at least $k$ distinct nonzero values $x _ {i _ {1}}, \dots, x _ {i _ {k}}$ of experience (which holds in the $n = 268$ CPS subsample for $k = 5$), the corresponding $k \times k$ submatrix has determinant $(\prod _ {m=1}^{k} x _ {i _ {m}})\prod _ {1 \le r \lt s \le k}(x _ {i _ {s}} - x _ {i _ {r}}) \ne 0$, so $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $𝑿^{\prime}𝑿 \gt 0$ in exact real arithmetic (and with an intercept $[1, X _ {i}, \dots, X _ {i}^{k}]$, nonsingularity holds iff at least $k + 1$ distinct values occur). In IEEE-754 double precision, unscaled raw powers up to $X _ {i}^{5}$ produce diagonal entries in $𝑿^{\prime}𝑿$ spanning $\sim 51^{10} \approx 1.2 \times 10^{17}$ so $C = \lambda _ {\min}/\lambda _ {\max} \approx 6 \times 10^{-17} \lt 2^{-52}$; rescaling onto $[-1, 1]$ removes scale imbalance (extending $C \ge 10^{-15}$ to $k \le 16$, before monomial collinearity akin to the Hilbert matrix $\int _ {-1}^{1} x^{r+s}\thinspace dx$ dominates), while sequential orthogonalization constructs discrete orthogonal polynomials and yields $C$ "close to 1" (rather than exact ${1}$) due to accumulated floating-point roundoff in classical sequential residualization up to $k = 20$.

**Note.** The final calculation applies the sequential orthogonalization procedure in the same section. Section 3.24 Collinearity Errors. Source passage: Ch_03/Ch_03.md, lines 1288-1292, 1295-1295; manuscript p. 89.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (Section 3.25 Programming)

**Depends on:** Example (Section 3.7 Illustration), Example (3.21 influential wage observation), Definition (3.19 leverage value), Procedure (3.23 numerical least squares computation)

**Statement.**
Most packages allow both interactive programming (where you enter commands one-by-one) and batch programming (where you run a pre-written sequence of commands from a file). Interactive programming can be useful for exploratory analysis but eventually all work should be executed in batch mode. This is the best way to control and document your work.

Batch programs are text files where each line executes a single command. For Stata, this file needs to have the filename extension ".do", and for MATLAB ".m". For R there is no specific naming requirements, though it is typical to use the extension ".r". When writing batch files it is useful to include comments for documentation and readability. To execute a program file you type a command within the program.

Stata: `do chapter3` executes the file `chapter3.do`.

MATLAB: `run chapter3` executes the file `chapter3.m`.

R: ``source(`chapter3.r')`` executes the file `chapter3.r`.

There are similarities and differences between the commands used in these packages. For example:

1. Different symbols are used to create comments. `*` in Stata, `#` in R, and `%` in MATLAB.
2. MATLAB uses the symbol `;` to separate lines. Stata and R use a hard return.
3. Stata uses `ln()` to compute natural logarithms. R and MATLAB use `log()`.
4. The symbol `=` is used to define a variable. R prefers `<-`. Double equality `==` is used to test equality.

We now illustrate programming files for Stata, R, and MATLAB, which execute a portion of the empirical illustrations from Sections 3.7 and 3.21. For the R and MATLAB code we illustrate using explicit matrix operations. Alternatively, R and MATLAB have built-in functions which implement least squares regression without the need for explicit matrix operations. In R the standard function is `lm`. In MATLAB the standard function is `regress`. The advantage of using explicit matrix operations as shown below is that you know exactly what computations are done and it is easier to go "out of the box" to execute new procedures. The advantage of using built-in functions is that coding is simplified and you are much less likely to make a coding error.

**Stata do File**

```stata
*    Clear memory and load the data
clear
use cps09mar.dta
*    Generate transformations
gen wage = ln(earnings/(hours*week))
gen experience = age - education - 6
gen exp2 = (experience^2)/100
*    Create indicator for subsamples
gen mbf = (race == 2) & (marital <= 2) & (female == 1)
gen mbf12 = (mbf == 1) & (experience == 12)
gen sam = (race == 4) & (marital == 7) & (female == 0)
*    Regressions
reg wage education if mbf12 == 1
reg wage education experience exp2 if sam == 1
*    Leverage and influence
predict leverage, hat
predict e, residual
gen d=e*leverage/(1-leverage)
summarize d if sam ==1
```

**R Program File**

```r
#    Load the data and create subsamples
dat <- read.table("cps09mar.txt")
experience <- dat[,1]-dat[,4]-6
mbf <- (dat[,11]==2)&(dat[,12]<=2)&(dat[,2]==1)&(experience==12)
sam <- (dat[,11]==4)&(dat[,12]==7)&(dat[,2]==0)
dat1 <- dat[mbf,]
dat2 <- dat[sam,]
#    First regression
y <- as.matrix(log(dat1[,5]/(dat1[,6]*dat1[,7])))
x <- cbind(dat1[,4],matrix(1,nrow(dat1),1))
xx <- t(x)%*%x
xy <- t(x)%*%y
beta <- solve(xx,xy)
print(beta)
#    Second regression
y <- as.matrix(log(dat2[,5]/(dat2[,6]*dat2[,7])))
experience <- dat2[,1]-dat2[,4]-6
exp2 <- (experience^2)/100
x <- cbind(dat2[,4],experience,exp2,matrix(1,nrow(dat2),1))
xx <- t(x)%*%x
xy <- t(x)%*%y
beta <- solve(xx,xy)
print(beta)
#    Create leverage and influence
e <- y-x%*%beta
xxi <- solve(xx)
leverage <- rowSums(x*(x%*%xxi))
r <- e/(1-leverage)
d <- leverage*e/(1-leverage)
print(max(abs(d)))
```

**MATLAB Program File**

```matlab
% Load the data and create subsamples
dat = load cps09mar.txt;
# An alternative to load the data from an excel file is
# dat = xlsread(’cps09mar.xlsx’);
experience = dat(:,1)-dat(:,4)-6;
mbf = (dat(:,11)==2)&(dat(:,12)<=2)&(dat(:,2)==1)&(experience==12);
sam = (dat(:,11)==4)&(dat(:,12)==7)&(dat(:,2)==0);
dat1 = dat(mbf,:);
dat2 = dat(sam,:);
%    First regression
y = log(dat1(:,5)./(dat1(:,6).*dat1(:,7)));
x = [dat1(:,4),ones(length(dat1),1)];
xx = x’*x
xy = x’*y
beta = xx\xy;
display(beta);
%    Second regression
y = log(dat2(:,5)./(dat2(:,6).*dat2(:,7)));
experience = dat2(:,1)-dat2(:,4)-6;
exp2 = (experience.^2)/100;
x = [dat2(:,4),experience,exp2,ones(length(dat2),1)];
xx = x’*x
xy = x’*y
beta = xx\xy;display(beta);
%    Create leverage and influence
e = y-x*beta;
xxi = inv(xx)
leverage = sum((x.*(x*xxi))’)’;
d = leverage.*e./(1-leverage);
influence = max(abs(d));
display(influence);
```

**Note (printed slip).** Section 3.25 prints the R call as source(`chapter3.r'), with a backquote before the file name and an apostrophe after it. R needs a matching pair of quote marks: source('chapter3.r').

**Note (printed slip).** The MATLAB listing prints the line “dat = load cps09mar.txt;”. MATLAB's command form of load cannot be assigned to a variable, so the line is an error as printed. Read the function form: dat = load('cps09mar.txt') followed by the semicolon.

**Note (printed slip).** Two lines of the MATLAB listing begin with #, which is the R comment character. MATLAB comments begin with %, as the list at the start of Section 3.25 says, so both lines are errors as printed. Read % in place of #.

**Note (printed slip).** The MATLAB listing prints the typographic right quote (’) where MATLAB needs the straight apostrophe ('): as the transpose in xx = x’*x, xy = x’*y and the leverage line, and around the file name in the commented xlsread line. Pasted as printed these lines fail; type the straight apostrophe.

**Note (addendum).** Mathematical completion: In the R and MATLAB listings, `rowSums(x*(x%*%xxi))` and `sum((x.*(x*xxi))')'` evaluate $h _ {ii} = \sum _ {j=1}^{k} X _ {ij}(𝑿(𝑿^{\prime}𝑿)^{-1}) _ {ij} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i}$ in $O(n k^{2})$ operations and $O(n k)$ memory without materializing the $n \times n$ matrix $𝑷$, and `d = leverage*e/(1-leverage)` computes $\widehat{Y} _ {i} - \widetilde{Y} _ {i} = h _ {ii}\widetilde{e} _ {i} = \frac{h _ {ii}}{1 - h _ {ii}}\widehat{e} _ {i}$ (`Theorem 3.7` and `Result (3.21 case deletion and fitted values)`), assuming $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $\max _ {i} h _ {ii} \lt 1$ on `dat2` (note also that in Stata, `predict leverage, hat` and `predict e, residual` populate all observations in memory using out-of-sample projections where `sam == 0`, so the `if sam == 1` filter on `summarize d if sam == 1` is essential to restrict $\max _ {i}\vert d _ {i}\vert$ to the estimation subsample).

**Note.** The listings reproduce the manuscript, including the MATLAB typography and syntax recorded in the printed-slip notes. Section 3.25 Programming. Source passage: Ch_03/Ch_03.md, lines 1301-1413; manuscript p. 90-93.
