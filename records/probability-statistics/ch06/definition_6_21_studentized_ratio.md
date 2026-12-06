[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.21 studentized ratio)

**Depends on:** Definition 6.7, Definition (6.13 bias-corrected variance estimator), Definition (6.9 population mean and variance)

**Statement.**
An important statistic is the **studentized ratio** or $t$ ratio

$$
    T=\frac{\sqrt{n}\left(\bar{X} _ {n}-\mu\right)}{s} .
$$

Sometime authors describe this as a **t-statistic**. Others use the term **z-statistic**.

**Note (addendum).** Mathematical completion: Well-definedness of $T = \sqrt{n}(\bar{X} _ {n} - \mu)/s$ requires $n \ge 2$ (so $s = \sqrt{s^{2}}$ is defined) and $s \gt 0$ (not all $X _ {i}$ equal; companion `hansen_2022_econometrics :: Definition (5.9 t-ratio)` and `hansen_2022_econometrics :: Definition (5.9 studentization)`). When $n \ge 2$ and $F$ is continuous, $ℙ(s = 0) = ℙ(X _ {1} = \dots = X _ {n}) = 0$ so $T$ is well-defined almost surely; for discrete distributions (e.g., $\mathrm{Bernoulli}(p)$ with $p \in (0, 1)$, where $ℙ(s = 0) = p^{n} + (1 - p)^{n} \gt 0$), $s = 0$ occurs with positive probability in every finite sample.

**Note.** Section 6.21 Studentized Ratio. Source passage: Ch_06/Ch_06.md, lines 818-824; manuscript p. 145.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
