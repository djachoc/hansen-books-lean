[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.6 normal mean)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example**: Normal distribution with known variance. The density of $X$ is

$$
    f(x \mid \mu)=\frac{1}{\left(2 \pi \sigma _ {0}^{2}\right)^{1 / 2}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma _ {0}^{2}}\right) .
$$

The log density is

$$
    \log f(x \mid \mu)=-\frac{1}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma _ {0}^{2}} .
$$

The log likelihood is

$$
    \ell _ {n}(\mu)=-\frac{n}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{1}{2 \sigma _ {0}^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2} .
$$

The F.O.C. for $\widehat{\mu}$ is

$$
    \frac{\partial}{\partial \mu} \ell _ {n}(\widehat{\mu})=\frac{1}{\sigma _ {0}^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\widehat{\mu}\right)=0 .
$$

The solution is

$$
    \widehat{\mu}=\bar{X} _ {n} .
$$

The S.O.C. is

$$
    \frac{\partial^{2}}{\partial \mu^{2}} \ell _ {n}(\widehat{\mu})=-\frac{n}{\sigma _ {0}^{2}}\lt0
$$

as required. The log-likelihood is displayed in Figure 10.2 for $\bar{X} _ {n}=1$. The maximizer is marked as the MLE.

**Note (addendum).** Mathematical completion: Assumes $n \ge 1$ and known $\sigma _ {0}^{2} \gt 0$. Because $\frac{d^{2}}{d\mu^{2}}\ell _ {n}(\mu) = -n/\sigma _ {0}^{2} \lt 0$ is constant and strictly negative on $\Theta = ℝ$ (equivalently, completing the square gives $\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} = \sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} + n(\bar{X} _ {n} - \mu)^{2}$), $\ell _ {n}$ is strictly globally concave and coercive ($\lim _ {\vert\mu\vert\to\infty}\ell _ {n}(\mu) = -\infty$), so $\widehat{\mu} = \bar{X} _ {n}$ is the unique global maximizer for every sample realization; compare `hansen_2022_econometrics :: Result (5.5 normal regression maximum likelihood estimates)`.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 255-291; manuscript p. 198.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
