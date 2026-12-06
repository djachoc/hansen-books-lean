[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.9 marital status restrictions)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.9 F version of Wald statistic), Theorem 9.2, Example (Section 4.19 Empirical Example)

**Statement.**
As a second example from the same regression, take the hypothesis that married status has no effect on mean wages for women. This is the joint restriction that the coefficients on "Married Female" and "Formerly Married Female" are zero. The Wald statistic for this hypothesis is $W=6.4(F=3.2)$ with a p-value of 0.04. Such a p-value is typically called "marginally significant" in the sense that it is slightly smaller than 0.05.

**Note (addendum).** Mathematical completion: Using the exact $\chi _ {2}^{2} = \mathop{\mathrm{Exponential}}\nolimits(1/2)$ survival function $1 - G _ {2}(w) = e^{-w/2}$ (`hansen_2022_probabilitystatistics :: Result (3.16 exponential special case of chi-square)`), $W = 6.4$ ($F = W/2 = 3.2$) has asymptotic p-value $p = e^{-3.2} \approx 0.04076 \simeq 0.04 \lt 0.05$ (just above the $5{\char"25}$ critical value $-2\log(0.05) \approx 5.9915$).

**Note.** The joint restriction uses the same wage regression, Table 4.2 (Section 4.19). Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 293-293; manuscript p. 231.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
