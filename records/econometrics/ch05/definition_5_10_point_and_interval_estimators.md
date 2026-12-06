[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.10 point and interval estimators)

**Depends on:** none

**Statement.**
The OLS estimator $\widehat{\beta}$ is a **point estimator** for a coefficient $\beta$. A broader concept is a **set** or **interval estimator** which takes the form $\widehat{C}=[\widehat{L}, \widehat{U}]$. The goal of an interval estimator $\widehat{C}$ is to contain the true value, e.g. $\beta \in \widehat{C}$, with high probability.

The interval estimator $\widehat{C}$ is a function of the data and hence is random.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 14.1`), an interval estimator for a scalar parameter $\beta _ {j} \in ℝ$ is a pair of Borel-measurable statistics $\widehat{L}, \widehat{U} : (ℝ \times ℝ^{k})^{n} \to [-\infty, +\infty]$ satisfying $\widehat{L} \le \widehat{U}$ almost surely, defining the random closed interval $\widehat{C}(\omega) = [\widehat{L}(\omega), \widehat{U}(\omega)]$ so that for every fixed deterministic $\beta _ {j} \in ℝ$, the coverage event $\lbrace\omega \in \Omega : \beta _ {j} \in \widehat{C}(\omega)\rbrace = \lbrace\widehat{L} \le \beta _ {j}\rbrace \cap \lbrace\beta _ {j} \le \widehat{U}\rbrace$ is $ℱ$-measurable.

**Note.** Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 429-431; manuscript p. 147.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
