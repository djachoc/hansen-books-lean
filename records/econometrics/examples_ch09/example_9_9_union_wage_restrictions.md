[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.9 union wage restrictions)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.9 F version of Wald statistic), Theorem 9.2, Example (Section 4.19 Empirical Example)

**Statement.**
To illustrate, consider the empirical results presented in Table 4.1. The hypothesis "Union membership does not affect wages" is the joint restriction that both coefficients on "Male Union Member" and "Female Union Member" are zero. We calculate the Wald statistic for this joint hypothesis and find $W=23$ (or $F=12.5$ ) with a p-value of $p=0.000$. Thus we reject the null hypothesis in favor of the alternative that at least one of the coefficients is non-zero. This does not mean that both coefficients are non-zero, just that one of the two is non-zero. Therefore examining both the joint Wald statistic and the individual t-statistics is useful for interpretation.

**Note (printed slip).** The text reports W = 23 (or F = 12.5) for a hypothesis of two restrictions; since F = W/q with q = 2, W = 23 corresponds to F = 11.5 (and F = 12.5 to W = 25).

**Note (printed slip).** The text cites Table 4.1 for these results; the wage regression is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion: Writing $ℍ _ {0} : \beta _ {\mathrm{MU}} = 0 \wedge \beta _ {\mathrm{FU}} = 0$ via the $k \times 2$ selector matrix $𝑹 = [e _ {\mathrm{MU}}, e _ {\mathrm{FU}}]$ ($\mathop{\mathrm{rank}}\nolimits(𝑹) = 2$), De Morgan's law gives $ℍ _ {1} : \beta _ {\mathrm{MU}} \neq 0 \vee \beta _ {\mathrm{FU}} \neq 0$. Since $\chi _ {2}^{2} \sim \mathop{\mathrm{Exponential}}\nolimits(1/2)$ (`hansen_2022_probabilitystatistics :: Result (3.16 exponential special case of chi-square)`), $1 - G _ {2}(w) = e^{-w/2}$ for $w \ge 0$, so $W = 23$ yields $p = e^{-11.5} \approx 1.01 \times 10^{-5}$ (and $W = 25$ corresponding to $F = 12.5$ yields $p = e^{-12.5} \approx 3.73 \times 10^{-6}$).

**Note.** The coefficients come from the wage regression of Table 4.2 (Section 4.19). Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 291-291; manuscript p. 231.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
