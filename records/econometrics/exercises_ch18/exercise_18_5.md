[Econometrics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.5

**Depends on:** Definition (18.2 difference and difference-in-difference estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.5 An economist is interested in the impact of Wisconsin's 2011"Act 10" legislation on wages. (For background, Act 10 reduced the power of labor unions.) She computes the following statistics ${ }^{5}$ for average wage rates in Wisconsin and the neighboring state of Minnesota for the decades before and after Act 10 was enacted.

| &nbsp; | Years | Average Wage |
| :--- | :--- | :--- |
| Wisconsin | 2001-2010 | 15.23 |
| Wisconsin | 2010-2020 | 16.72 |
| Minnesota | 2001-2010 | 16.42 |
| Minnesota | 2010-2020 | 18.10 |

(a) Based on this information, what is her point estimate of the impact of Act 10 on average wages?
(b) The numbers in the above table were calculated as county-level averages. (The economist was given the average wage in each county. She calculated the average for the state by taking the average across the counties.) Now suppose that she estimates the following linear regression, treating individual counties as observations.

$$
    \text { wage }=\alpha+\beta \text { Act10 }+\gamma \text { Wisconsin }+\delta \text { Post2010 }+e
$$

The three regressors are dummy variables for "Act 10 in effect in the state", "county is in Wisconsin", and "time period is 2011-2020."
What value of $\widehat{\beta}$ does she find?
(c) What value of $\widehat{\gamma}$ does she find?

**Note (printed slip).** In the wage table, the post-enactment rows for Wisconsin and Minnesota print '2010-2020' in the Years column, overlapping '2001-2010'; read '2011-2020' as stated in part (b).

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (b)–(c), assume the county-level regression sample is *balanced* across the two decades with $C _ {\mathrm{WI}} \ge 1$ Wisconsin counties and $C _ {\mathrm{MN}} \ge 1$ Minnesota counties—each county contributing one unweighted decadal-average observation (or an equal number of unweighted observations) in 2001–2010 ($\text{Post2010} = 0$) and in 2011–2020 ($\text{Post2010} = 1$), with $\text{Act10} = \text{Wisconsin} \cdot \text{Post2010}$ and unweighted OLS—so the regression's four state-by-period cell means coincide with the unweighted across-county averages reported in the table.

**Note.** Footnote 5 notes that the wage numbers in the table are fictitious. Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 370-387; manuscript p. 667-668.
