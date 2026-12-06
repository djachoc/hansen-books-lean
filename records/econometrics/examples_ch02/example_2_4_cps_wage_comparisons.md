[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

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
