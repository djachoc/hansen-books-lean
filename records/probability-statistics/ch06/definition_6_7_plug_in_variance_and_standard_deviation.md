[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.7 plug-in variance and standard deviation)

**Depends on:** Definition (6.7 plug-in estimator)

**Statement.**
For example, the plug-in estimator for $\sigma^{2}$ is

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i}\right)^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2} .
$$

The plug-in estimator of the standard deviation $\sigma$ is the square root of the sample variance.

$$
    \widehat{\sigma}=\sqrt{\widehat{\sigma}^{2}} .
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$. For any real numbers $X _ {1}, \dots, X _ {n} \in ℝ$, expanding $(X _ {i} - \bar{X} _ {n})^{2} = X _ {i}^{2} - 2\bar{X} _ {n}X _ {i} + \bar{X} _ {n}^{2}$ and averaging over $i = 1, \dots, n$ yields $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2} - 2\bar{X} _ {n}(\frac{1}{n}\sum _ {i=1}^{n}X _ {i}) + \bar{X} _ {n}^{2} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2} - \bar{X} _ {n}^{2}$, proving equivalence of the two displayed formulas for $\widehat{\sigma}^{2}$ and simultaneously establishing $\widehat{\sigma}^{2} \ge 0$ everywhere so $\widehat{\sigma} = \sqrt{\widehat{\sigma}^{2}} \in [0, \infty)$ is always real and well-defined (note $\widehat{\sigma}^{2}$ also equals the Gaussian MLE of $\sigma^{2}$ in `Example (10.10 joint normal information)` and companion `hansen_2022_econometrics :: Definition (3.13 moment estimator of error variance)` and `hansen_2022_econometrics :: Result (5.5 normal regression maximum likelihood estimates)`).

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 213-223; manuscript p. 134.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
