[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.14 statistical significance)

**Depends on:** Definition 13.8

**Statement.**
When $\theta$ represents an important magnitude or effect it is often of interest to test the hypothesis of no effect, thus $ℍ _ {0}: \theta=0$. If the test rejects the null hypothesis it is common to describe the finding as "the effect is statistically significant". Often asterisks are appended indicating the degree of rejection. It is common to see * for a rejection at the 10\% significance level, ** for a rejection at the 5\% level, and *** for a rejection at the 1\% level.

**Note (addendum).** Mathematical completion: Formally, for a two-sided $t$-test of $ℍ _ {0} : \theta = 0$ rejecting when $\vert\widehat{\theta}\vert/s(\widehat{\theta}) \gt c _ {1-\alpha/2}$ ($s(\widehat{\theta}) \gt 0$), rejection at significance level $\alpha$ holds if and only if $0 \notin C _ {1-\alpha} := [\widehat{\theta} - c _ {1-\alpha/2}s(\widehat{\theta}),\thinspace \widehat{\theta} + c _ {1-\alpha/2}s(\widehat{\theta})]$ (`Theorem 14.1`, `Theorem 14.2`, `hansen_2022_econometrics :: Definition (9.6 statistical significance)`, `hansen_2022_econometrics :: Definition (9.19 test statistic inversion)`), explaining mathematically why reporting $C _ {1-\alpha}$ strictly dominates binary significance asterisks by preserving all rejection decisions at level $\alpha$ while simultaneously displaying effect magnitude and estimation precision.

**Note.** Section 13.14 Statistical Significance. Source passage: Ch_13/Ch_13.md, lines 579-579; manuscript p. 289.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
