[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.10 joint normal information)

**Depends on:** Theorem 10.5, Definition 10.8, Definition 10.9

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ with unknown $\mu$ and $\sigma^{2}$. We need to calculate the information matrix for the parameter vector $\theta=\left(\mu, \sigma^{2}\right)$. The log density is

$$
    \log f\left(x \mid \mu, \sigma^{2}\right)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log \sigma^{2}-\frac{(x-\mu)^{2}}{2 \sigma^{2}} .
$$

The first derivatives are

$$
    \begin{aligned}
    \frac{\partial}{\partial \mu} \log f\left(x \mid \mu, \sigma^{2}\right) & =\frac{x-\mu}{\sigma^{2}} \cr
    \frac{\partial}{\partial \sigma^{2}} \log f\left(x \mid \mu, \sigma^{2}\right) & =-\frac{1}{2 \sigma^{2}}+\frac{(x-\mu)^{2}}{2 \sigma^{4}} .
    \end{aligned}
$$

The second derivatives are

$$
    \begin{aligned}
    \frac{\partial^{2}}{\partial \mu^{2}} \log f\left(x \mid \mu, \sigma^{2}\right) & =-\frac{1}{\sigma^{2}} \cr
    \frac{\partial}{\partial\left(\sigma^{2}\right)^{2}} \log f\left(x \mid \mu, \sigma^{2}\right) & =\frac{1}{2 \sigma^{4}}-\frac{(x-\mu)^{2}}{\sigma^{6}} \cr
    \frac{\partial^{2}}{\partial \mu \partial \sigma^{2}} \log f\left(x \mid \mu, \sigma^{2}\right) & =-\frac{x-\mu}{2 \sigma^{4}} .
    \end{aligned}
$$

The expected Fisher information is

$$
    ℐ _ {\theta}=𝔼\left[\begin{array}{cc}
    \frac{1}{\sigma^{2}} & \frac{X-\mu}{2 \sigma^{4}} \cr
    \frac{X-\mu}{2 \sigma^{4}} & \frac{(X-\mu)^{2}}{\sigma^{6}}-\frac{1}{2 \sigma^{4}}
    \end{array}\right]=\left(\begin{array}{cc}
    \frac{1}{\sigma^{2}} & 0 \cr
    0 & \frac{1}{2 \sigma^{4}}
    \end{array}\right) .
$$

The lower bound is

$$
    \mathop{\mathrm{CRLB}}\nolimits=\left(n ℐ _ {\theta}\right)^{-1}=\left(\begin{array}{cc}
    \sigma^{2} / n & 0 \cr
    0 & 2 \sigma^{4} / n
    \end{array}\right) .
$$

Two things are interesting about this result. First, the information matrix is diagonal. This means that the information for $\mu$ and $\sigma^{2}$ are unrelated. Second, the diagonal terms are identical to the CRLB from the simpler cases where $\sigma^{2}$ or $\mu$ is known.

Consider estimation of $\mu$. The CRLB is $\sigma^{2} / n$ which equals the variance of the sample mean. Thus the sample mean is Cramér-Rao efficient.

Now consider estimation of $\sigma^{2}$. The CRLB is $2 \sigma^{4} / n$. The moment estimator $\widehat{\sigma}^{2}$ (which equals the MLE) is biased. The unbiased estimator is $s^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)^{2}$. In the normal sampling model this has the exact distribution $\sigma^{2} \chi _ {n-1}^{2} /(n-1)$ which has variance

$$
    \mathop{\mathrm{var}}\nolimits\left[s^{2}\right]=\mathop{\mathrm{var}}\nolimits\left[\frac{\sigma^{2} \chi _ {n-1}^{2}}{n-1}\right]=\frac{2 \sigma^{4}}{n-1}\gt\frac{2 \sigma^{4}}{n} .
$$

Thus the unbiased estimator is not Cramér-Rao efficient.

**Note (printed slip).** The second variance derivative is printed with ∂ in the numerator where the order requires ∂².

**Note (printed slip).** The mixed second derivative is printed as −(x − μ)/(2σ⁴); differentiating (x − μ)/σ² with respect to σ² gives −(x − μ)/σ⁴.

**Note (printed slip).** In the matrix for I_θ, both off-diagonal entries inside E[·] are printed as (X − μ)/(2σ⁴); read (X − μ)/σ⁴ (their expectation remains 0).

**Note (addendum).** Mathematical completion: Assumes $\sigma^{2} \gt 0$ and $n \ge 2$ (for $s^{2} = (n-1)^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ to be defined without division by zero, using $(n-1)s^{2}/\sigma^{2} \sim \chi _ {n-1}^{2}$ from `Theorem 6.6` and $\mathop{\mathrm{var}}\nolimits[\chi _ {n-1}^{2}] = 2(n-1){}$); compare Bickel, Klaassen, Ritov, and Wellner (1993, Example 2.4.1) and `hansen_2022_econometrics :: Result (5.14 normal regression information matrix)`. Moreover, not only does $s^{2}$ fail to attain $2\sigma^{4}/n$, *no* unbiased estimator $\widetilde{\sigma}^{2}$ of $\sigma^{2}$ can attain $2\sigma^{4}/n$ when $\mu$ is unknown (nor in linear regression, cf. `hansen_2022_econometrics :: Result (5.14 inefficiency of the unbiased variance estimator)`): by `Definition 10.9` and `Theorem 10.6`, attaining $\mathop{\mathrm{var}}\nolimits[\widetilde{\sigma}^{2}] = 2\sigma^{4}/n$ would require $\widetilde{\sigma}^{2} - \sigma^{2} = (n/(2\sigma^{4}))^{-1}[S _ {n}(\mu, \sigma^{2})] _ {2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} - \sigma^{2}$ almost surely, which depends on the unknown nuisance parameter $\mu$ and therefore cannot equal any $\mu$-free statistic ($s^{2}$ is in fact the unique minimum-variance unbiased estimator of $\sigma^{2}$ by the Lehmann–Scheffé theorem, whereas the biased MLE $\widehat{\sigma}^{2} = \frac{n-1}{n}s^{2}$ has strictly smaller MSE $\frac{2n-1}{n^{2}}\sigma^{4} \lt \frac{2}{n-1}\sigma^{4}$ for all $n \ge 2$).

**Note.** Section 6.20 gives the distribution of the sample variance under normal sampling. Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 686-742; manuscript p. 207-208.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
