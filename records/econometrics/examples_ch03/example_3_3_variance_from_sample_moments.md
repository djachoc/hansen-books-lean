[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.3 variance from sample moments)

**Depends on:** Definition (3.3 moment estimator), Definition (3.3 plug-in estimator)

**Statement.**
For example, if $h(y)=\left(y, y^{2}\right)^{\prime}$ then $\widehat{\mu} _ {1}=n^{-1} \sum _ {i=1}^{n} Y _ {i}$ and $\widehat{\mu} _ {2}=$ $n^{-1} \sum _ {i=1}^{n} Y _ {i}^{2}$.

Now suppose that we are interested in a nonlinear function of a set of moments.
For example, consider the variance of $Y$

$$
    \sigma^{2}=\mathop{\mathrm{var}}\nolimits[Y]=𝔼\left[Y^{2}\right]-(𝔼[Y])^{2} .
$$

Take the example of the variance $\sigma^{2}=\mathop{\mathrm{var}}\nolimits[Y]$. Its moment estimator is

$$
    \widehat{\sigma}^{2}=\widehat{\mu} _ {2}-\widehat{\mu} _ {1}^{2}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}\right)^{2} .
$$

This is not the only possible estimator for $\sigma^{2}$ (there is also the well-known bias-corrected estimator) but $\widehat{\sigma}^{2}$ is a straightforward and simple choice.

**Note (addendum).** Mathematical completion: For any $n \ge 1$ and $Y _ {1}, \dots, Y _ {n} \in ℝ$, expanding $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} = \sum _ {i=1}^{n} Y _ {i}^{2} - 2\bar{Y}\sum _ {i=1}^{n} Y _ {i} + n\bar{Y}^{2} = \sum _ {i=1}^{n} Y _ {i}^{2} - n\bar{Y}^{2}$ yields $\widehat{\sigma}^{2} = \widehat{\mu} _ {2} - \widehat{\mu} _ {1}^{2} = n^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \ge 0$ (with $\widehat{\sigma}^{2} = 0 \iff Y _ {1} = \dots = Y _ {n}$), while under i.i.d. draws from $F$ with $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$, $𝔼[\widehat{\sigma}^{2}] = \frac{n-1}{n}\sigma^{2}$ (`hansen_2022_probabilitystatistics :: Theorem 6.3`), motivating the unbiased divisor $n - 1$ for $n \ge 2$.

**Note.** Section 3.3 Moment Estimators. Source passage: Ch_03/Ch_03.md, lines 77-77, 79-84, 90-96; manuscript p. 63.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
