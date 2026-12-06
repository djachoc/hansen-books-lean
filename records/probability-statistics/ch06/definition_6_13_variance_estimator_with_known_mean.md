[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.13 variance estimator with known mean)

**Depends on:** Definition 6.7, Definition (6.9 population mean and variance)

**Statement.**
Define

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2},
$$

the estimator we would use if $\mu$ were known.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$. Note that $\widetilde{\sigma}^{2} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2}$ is a bona fide statistic (`Definition 6.5`) only in models where $\mu \in ℝ$ is a known constant; when $\mu = 𝔼 _ {F}[X]$ is unknown, $\widetilde{\sigma}^{2}$ is an unobservable auxiliary random variable (the intercept-only counterpart of the infeasible error-variance average in `hansen_2022_econometrics :: Result (3.13 feasible and infeasible error variance comparison)`).

**Note.** Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 463-469; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
