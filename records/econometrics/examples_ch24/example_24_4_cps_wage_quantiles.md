[Econometrics: records](../README.md) / [`examples_ch24`](README.md)

### Example (24.4 CPS wage quantiles)

**Depends on:** Definition 24.1, Definition (24.4 quantile and quantile operator)

**Statement.**
As an example, take the distribution of wages from the CPS dataset. The median wage is &#8203;\$21.14. This tells us the "typical" wage rate but not the range of typical values. The 0.2 quantile is &#8203;\$11.65 and the 0.8 quantile is &#8203;\$31.25. This shows us that 20\% of wage earners had wages of &#8203;\$11.65 or below and 20\% had wages of &#8203;\$31.25 and above.

We are also interested in the quantiles of conditional distributions. Continuing the above example, consider the distribution of wages among men and women. The 0.2, 0.5, and 0.8 quantiles are displayed in Table 24.1. We see that the differences between men's and women's wages are increasing by quantile.

Table 24.1: Quantiles of Wage Distribution
| &nbsp; | $q _ {.2}$ | $q _ {.5}$ | $q _ {.8}$ |
| :--- | :--- | :--- | :--- |
| All | &#8203;\$11.65 | &#8203;\$19.23 | &#8203;\$31.25 |
| Men | &#8203;\$12.82 | &#8203;\$21.14 | &#8203;\$35.90 |
| Women | &#8203;\$10.58 | &#8203;\$16.83 | &#8203;\$26.44 |

**Note (printed slip).** The opening paragraph prints "The median wage is &#8203;\$21.14" for the overall CPS wage distribution alongside the 0.2 and 0.8 quantiles (&#8203;\$11.65 and &#8203;\$31.25); in Table 24.1 (and Section 24.2), &#8203;\$19.23 is the overall median wage while &#8203;\$21.14 is the median wage for men.

**Note (addendum).** Mathematical completion: In Table 24.1, the male–female wage gap increases strictly across ${\tau \in \lbrace0.2, 0.5, 0.8\rbrace}$ both in levels (${\char"24}12.82 - {\char"24}10.58 = {\char"24}2.24$, ${\char"24}21.14 - {\char"24}16.83 = {\char"24}4.31$, ${\char"24}35.90 - {\char"24}26.44 = {\char"24}9.46$; note Section 24.2 reports ${\char"24}21.15$ vs Table 24.1's ${\char"24}21.14$ for men's median due to rounding) and in proportional log terms ($\log(12.82/10.58) \approx 0.192 \lt \log(21.14/16.83) \approx 0.228 \lt \log(35.90/26.44) \approx 0.306$). Because empirical CPS hourly wages exhibit rounding/heaping ties, the sample quantiles $\widehat{q} _ {\tau}$ rigorously satisfy the weak inequalities $n^{-1}\sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} \le \widehat{q} _ {0.2}\rbrace \ge 0.20$ and $n^{-1}\sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} \ge \widehat{q} _ {0.8}\rbrace \ge 0.20$ (`hansen_2022_probabilitystatistics :: Theorem 11.6`), with exact $20{\char"25}$ shares holding only up to $O(n^{-1})$ discretization and tie mass.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 149-158; manuscript p. 792-793.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
