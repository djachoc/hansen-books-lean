[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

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
