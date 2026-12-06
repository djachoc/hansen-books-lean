[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.7 marriage wage p-values)

**Depends on:** Example (9.7 marriage wage t-statistics), Definition (9.7 asymptotic p-value)

**Statement.**
Returning to our empirical example, for the test that the coefficient on "Married Male" is zero the p-value is 0.000. This means that it would be nearly impossible to observe a t-statistic as large as 22 when the true value of the coefficient is zero. When presented with such evidence we can say that we "strongly reject" the null hypothesis, that the test is "highly significant", or that "the test rejects at any conventional critical value". In contrast, the p-value for the coefficient on "Married Female" is 0.094. In this context it is typical to say that the test is "close to significant", meaning that the p-value is larger than 0.05, but not too much larger.

**Note (addendum).** Mathematical completion: For $\vert T\vert = 22$, the Gaussian Mills-ratio upper bound $2(1 - \Phi(t)) \le \sqrt{2/\pi}\thinspace t^{-1}e^{-t^{2}/2}$ (`Result (Gaussian Tail Inequality (Chernoff Bound) B.39)`, `hansen_2022_probabilitystatistics :: Exercise 5.10`) yields $p = 2(1 - \Phi(22)) \approx 2.95 \times 10^{-107}$ (and even at the rounded quotient ${21.1}$, $2(1 - \Phi(21.1)) \approx 8.0 \times 10^{-99}$), justifying $p = 0.000$ to three decimal places, while $2(1 - \Phi(1.6747)) = 0.0940$.

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 210-210; manuscript p. 228.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
