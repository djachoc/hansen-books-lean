[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.11 variance estimator from standardized residuals)

**Depends on:** Definition (4.10 standardized residuals)

**Statement.**
Interestingly, this is not the only method to construct an unbiased estimator for $\sigma^{2}$. An estimator constructed with the standardized residuals $\bar{e} _ {i}$ from (4.28) is

$$
    \bar{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \bar{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i}^{2} .
$$

**Referenced equations:**

$$
    \bar{e} _ {i}=\left(1-h _ {i i}\right)^{-1 / 2} \widehat{e} _ {i}, \qquad (4.28)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\bar{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}\widehat{e} _ {i}^{2} \ge 0$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ so $(1 - h _ {ii})^{-1} \in [1, \infty)$ is finite for every observation $i = 1, \dots, n$.

**Note.** Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 708-712; manuscript p. 111.
