[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.12 Example 3 & 4 continued)

**Depends on:** Example (4.7 Examples 3 and 4 continued), Definition 4.13

**Statement.**
**Example 3 \& 4**: (continued). Correlations of wages, experience, and experience are presented in the following chart known as a correlation matrix.

Correlation Matrix

| &nbsp; | Wage | Experience | Education |
| :--- | :--- | :--- | :--- |
| Wage | 1 | 0.06 | 0.40 |
| Experience | 0.06 | 1 | -0.17 |
| Education | 0.40 | -0.17 | 1 |


This shows that education and wages are highly correlated, wages and experiences mildly correlated, and education and experience negatively correlated. The last feature is likely due to the fact that the variation in experience at a point in time is mostly due to differences across cohorts (people of different ages). This negative correlation is because education levels are different across cohorts – later generations have higher average education levels.

**Note (printed slip).** The opening sentence lists experience twice. The correlation matrix labels the third variable Education.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note, any valid ${3 \times 3}$ correlation matrix $𝑹$ of non-degenerate random variables must be symmetric positive semidefinite with unit diagonal (`Theorem 4.21`; Horn and Johnson (2012, Theorem 7.2.5) Sylvester's criterion): here the leading principal minors of $𝑹$ are ${1 \gt 0}$, $1 - 0.06^{2} = 0.9964 \gt 0$, and $\det 𝑹 = 1 - (0.06^{2} + 0.40^{2} + (-0.17)^{2}) + 2(0.06)(0.40)(-0.17) = 0.79934 \gt 0$, confirming $𝑹$ is strictly positive definite.

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 717-728; manuscript p. 93.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
