[Probability and Statistics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.8

**Depends on:** Definition (13.15 p-value), Definition 13.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.8** You teach a section of undergraduate statistics for economists with 100 students. You give the students an assignment: They are to find a creative variable (for example snowfall in Wisconsin), calculate the correlation of their selected variable with stock price returns, and test the hypothesis that the correlation is zero. Assuming that each of the 100 students selects a variable which is truly unrelated to stock price returns, how many of the 100 students do you expect to obtain a p-value which is significant at the 5\% level? Consequently, how should we interpret their results?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume each student $j \in \lbrace1, \dots, 100\rbrace$ observes an i.i.d. paired sample $\lbrace(Y _ {t}, X _ {j,t})\rbrace _ {t=1}^{n}$ ($n \ge 3$) in which stock returns $Y _ {t}$ and variable $X _ {j,t}$ have finite positive variances and are statistically independent (not merely uncorrelated, since without independence or conditional homoskedasticity and finite fourth moments the usual correlation $t$-statistic need not have null variance ${1}$), and assume each student's two-sided test has exact Type I error probability ${0.05}$ under the null (or treat the large-sample ${0.05}$ approximation as exact; for the formal multiple-testing framework see `hansen_2022_econometrics :: Definition (9.20 multiple testing)` and `hansen_2022_econometrics :: Result (9.20 Bonferroni correction)`). Note also that if all ${100}$ students use the same stock-return series $\lbrace Y _ {t}\rbrace$, their ${100}$ test indicators need not be mutually independent across $j$, although expected counts depend only on marginal rejection probabilities.

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 808-808; manuscript p. 294.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
