[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition 4.2

**Depends on:** none

**Statement.**
**Definition 4.2** A **standard error** $s(\widehat{\beta})$ for a real-valued estimator $\widehat{\beta}$ is an estimator of the standard deviation of the distribution of $\widehat{\beta}$.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 6.11`), for a real-valued estimator $\widehat{\beta}$ with finite (conditional or unconditional) variance $V _ {\widehat{\beta}} \ge 0$, a standard error $s(\widehat{\beta}) = \widehat{V} _ {\widehat{\beta}}^{1/2} \in [0, \infty)$ requires a nonnegative variance estimator $\widehat{V} _ {\widehat{\beta}} \ge 0$ almost surely. By Jensen's inequality (`hansen_2022_probabilitystatistics :: Result (6.14 bias of the standard error)`), because $u \mapsto u^{1/2}$ is strictly concave on $(0, \infty)$, even an exactly conditionally unbiased variance estimator $𝔼[\widehat{V} _ {\widehat{\beta}} \mid 𝑿] = V _ {\widehat{\beta}}$ (such as $\widehat{𝑽} _ {\widehat{\beta}}^{0}$ or $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}}$ under homoskedasticity) yields a downward-biased standard error $𝔼[s(\widehat{\beta}) \mid 𝑿] \lt V _ {\widehat{\beta}}^{1/2}$ whenever $\widehat{V} _ {\widehat{\beta}}$ is nondegenerate conditional on $𝑿$.

**Note.** Section 4.15 Standard Errors. Source passage: Ch_04/Ch_04.md, lines 973-973; manuscript p. 116.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
