[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.19 robust normal variance)

**Depends on:** Example (10.8 normal variance information), Definition (10.19 robust covariance and standard errors)

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$. We found earlier that the MLE for $\widehat{\sigma}^{2}$ is $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} X _ {i}^{2}, \frac{d}{d \sigma^{2}} \log f\left(x \mid \sigma^{2}\right)=$ $\left(x^{2}-\sigma^{2}\right) / 2 \sigma^{4}$, and $\frac{d^{2}}{d\left(\sigma^{2}\right)^{2}} \log f\left(x \mid \sigma^{2}\right)=\left(\sigma^{2}-2 x^{2}\right) / 2 \sigma^{6}$. Hence

$$
    \widehat{ℋ}=\frac{1}{n} \sum _ {i=1}^{n} \frac{-\widehat{\sigma}^{2}+2 X _ {i}^{2}}{2 \widehat{\sigma}^{6}}=\frac{1}{2 \widehat{\sigma}^{4}}
$$

and

$$
    \widehat{ℐ}=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{X _ {i}^{2}-\widehat{\sigma}^{2}}{2 \widehat{\sigma}^{4}}\right)^{2}=\frac{\widehat{v}^{2}}{4 \widehat{\sigma}^{8}}
$$

where

$$
    \widehat{v}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}^{2}-\widehat{\sigma}^{2}\right)^{2}=\widehat{\mathop{\mathrm{var}}\nolimits\left[X _ {i}^{2}\right]} .
$$

It follows that the Hessian variance estimator is $\widehat{V} _ {1}=\widehat{ℋ}^{-1}=2 \widehat{\sigma}^{4}$, the outer product estimator is $\widehat{V} _ {2}=$ $\widehat{ℐ}^{-1}=4 \widehat{\sigma}^{8} / \widehat{v}^{2}$, and the robust variance estimator is $\widehat{V}=\widehat{ℋ}^{-2} \widehat{ℐ}=\widehat{v}^{2}$.

The lesson is that the classical Hessian estimator $2 \widehat{\sigma}^{4}$ uses the assumption that $𝔼\left[X^{4}\right]=3 \sigma^{4}$. The robust estimator does not use this assumption and uses the direct estimator of the variance of $X^{2}$.

**Note (printed slip).** In 'the MLE for σ̂² is σ̂² = ...', read 'the MLE for σ² is σ̂² = ...'.

**Note (addendum).** Mathematical completion: Forming $\widehat{ℋ}, \widehat{ℐ}$, and $\widehat{V} _ {1}$ requires $\widehat{\sigma}^{2} \gt 0$, and forming $\widehat{V} _ {2} = 4\widehat{\sigma}^{8}/\widehat{v}^{2}$ additionally requires $\widehat{v}^{2} \gt 0$ (hence $n \ge 2$ with $X _ {i}^{2}$ not all identical), whereas $\widehat{V} = \widehat{v}^{2}$ is well-defined for all $n \ge 1$. Under any true distribution with $\sigma _ {0}^{2} := 𝔼[X^{2}] \gt 0$ and $𝔼[X^{4}] \lt \infty$ (not necessarily zero-mean or normal), $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n} X _ {i}^{2}$ has pseudo-true parameter $\sigma _ {0}^{2}$, sandwich asymptotic variance $V = (2\sigma _ {0}^{4})^{2}(\mathop{\mathrm{var}}\nolimits[X^{2}]/(4\sigma _ {0}^{8})) = \mathop{\mathrm{var}}\nolimits[X^{2}]$ (which collapses to $2\sigma _ {0}^{4}$ iff $𝔼[X^{4}] = 3\sigma _ {0}^{4}$, i.e., zero excess fourth-moment kurtosis relative to $\mathrm{N}(0, \sigma _ {0}^{2})$, cf. `hansen_2022_econometrics :: Definition (11.9 Gaussian maximum likelihood estimator)`), and $\widehat{V} = \widehat{v}^{2} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[X^{2}]$ by `Theorem 7.4` and `Theorem 7.7`.

**Note.** Section 10.19 Variance Estimation under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1088-1108; manuscript p. 216-217.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
