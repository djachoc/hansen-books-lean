[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.13 bias-corrected variance estimator)

**Depends on:** Definition (6.7 plug-in variance and standard deviation)

**Statement.**
We define

$$
    s^{2}=\frac{n}{n-1} \widehat{\sigma}^{2}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2} .
$$

It is common to call $s^{2}$ the **bias-corrected variance estimator**.

**Note (addendum).** Mathematical completion: Well-definedness of $s^{2} = \frac{1}{n - 1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ requires $n \ge 2$ (companion `hansen_2022_econometrics :: Definition (4.11 bias-corrected error variance estimator)`, where $k$ regressors require $n \gt k$); at $n = 1$, both numerator and denominator vanish (${0}/0$). Fundamentally, when $n = 1$ no unbiased estimator $g(X _ {1})$ of $\sigma^{2}$ exists over $\lbrace F : 𝔼 _ {F}[X^{2}] \lt \infty\rbrace$, because testing point-mass laws $F = \delta _ {\mu}$ forces $g(\mu) = \sigma^{2}(\delta _ {\mu}) = 0$ for every $\mu \in ℝ$, hence $𝔼 _ {F}[g(X _ {1})] = 0 \ne \sigma^{2}(F)$ whenever $\sigma^{2}(F) \gt 0$ (reflecting Lee (1990, Theorem 1.1.1): $\sigma^{2}(F) = \iint \frac{1}{2}(x _ {1} - x _ {2})^{2}\thinspace dF(x _ {1})\thinspace dF(x _ {2})$ has degree ${2 \gt 1}$).

**Note.** Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 501-505, 508-508; manuscript p. 139-140.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lee, A. J. (1990): *U-Statistics: Theory and Practice*, Marcel Dekker. · [ISBN 0-8247-8253-4](https://openlibrary.org/isbn/0824782534)
