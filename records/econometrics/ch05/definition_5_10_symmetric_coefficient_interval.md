[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.10 symmetric coefficient interval)

**Depends on:** Definition (5.10 confidence interval and coverage probability), Definition (5.9 t-ratio)

**Statement.**
Instead, a good choice for a confidence interval for the regression coefficient $\beta$ is obtained by adding and subtracting from the estimator $\widehat{\beta}$ a fixed multiple of its standard error:

$$
    \widehat{C}=[\widehat{\beta}-c \times s(\widehat{\beta}), \quad \widehat{\beta}+c \times s(\widehat{\beta})] \qquad (5.8)
$$

where $c\gt0$ is a pre-specified constant. This confidence interval is symmetric about the point estimator $\widehat{\beta}$ and its length is proportional to the standard error $s(\widehat{\beta})$.

Equivalently, $\widehat{C}$ is the set of parameter values for $\beta$ such that the t-statistic $T(\beta)$ is smaller (in absolute value) than $c$, that is

$$
    \widehat{C}=\lbrace\beta:\vert T(\beta)\vert \leq c\rbrace=\left\lbrace\beta:-c \leq \frac{\widehat{\beta}-\beta}{s(\widehat{\beta})} \leq c\right\rbrace .
$$

**Note (addendum).** Mathematical completion: Exact samplewise equality between the interval $[\widehat{\beta} - c\thinspace s(\widehat{\beta}),\thinspace \widehat{\beta} + c\thinspace s(\widehat{\beta})]$ in (5.8) and the inverted test set $\lbrace\beta \in ℝ : \vert T(\beta)\vert \le c\rbrace$ (`hansen_2022_probabilitystatistics :: Definition (14.8 test inversion)`) requires strict positivity $s(\widehat{\beta}) \gt 0$ (as well as $c \ge 0$, here $c \gt 0$): when $s(\widehat{\beta}) \gt 0$, multiplying $-c \le (\widehat{\beta} - \beta)/s(\widehat{\beta}) \le c$ by $s(\widehat{\beta})$ and negating yields $\widehat{\beta} - c\thinspace s(\widehat{\beta}) \le \beta \le \widehat{\beta} + c\thinspace s(\widehat{\beta})$ identically, establishing exact duality with the two-sided $t$-test (`Theorem 5.12`), whereas on the zero-probability set $\lbrace s(\widehat{\beta}) = 0\rbrace$, (5.8) collapses to $\lbrace\widehat{\beta}\rbrace$ while $T(\beta)$ divides by zero.

**Note.** Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 448-460; manuscript p. 148.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
