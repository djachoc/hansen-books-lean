[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.9 normal likelihood in mean and precision)

**Depends on:** Definition (16.9 normal precision)

**Regime.** Random sample from the normal model parameterized by mean and precision. No additional moment condition.

**Delivers.** Likelihood factorization in the sample mean and sample variance.

**Statement.**
The likelihood written as a function of $\mu$ and $\nu$ is

$$
    \begin{aligned}
    L(X \mid \mu, \nu) & =\frac{\nu^{n / 2}}{(2 \pi)^{n / 2}} \exp \left(-\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}}{2 / \nu}\right) \cr
    & =\frac{\nu^{n / 2}}{(2 \pi)^{n / 2}} \exp \left(-\nu \frac{n \widehat{\sigma} _ {\mathrm{mle}}^{2}}{2}\right) \exp \left(-n \nu \frac{\left(\bar{X} _ {n}-\mu\right)^{2}}{2}\right) .
    \end{aligned} \qquad (16.2)
$$

where $\widehat{\sigma} _ {\text {mle }}^{2}=n^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (16.2)): Let $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) be conditionally independent draws from $\mathrm{N}(\mu, \nu^{-1})$ with $\mu \in ℝ$ and ${\nu \gt 0}$, and set $\bar{X} _ {n} = n^{-1}\sum _ {i=1}^{n} X _ {i}$ and $\widehat{\sigma} _ {\mathrm{mle}}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \ge 0$. Multiplying the univariate normal densities $f(x _ {i} \mid \mu, \nu) = (\nu/(2\pi))^{1/2}\exp(-\frac{1}{2}\nu(x _ {i} - \mu)^{2})$ over $i = 1, \dots, n$ (`Theorem A.7`) yields the first line of (16.2). Adding and subtracting $\bar{X} _ {n}$ inside each square gives the orthogonal decomposition $\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} = \sum _ {i=1}^{n}[(X _ {i} - \bar{X} _ {n}) + (\bar{X} _ {n} - \mu)]^{2} = \sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} + 2(\bar{X} _ {n} - \mu)\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n}) + \sum _ {i=1}^{n}(\bar{X} _ {n} - \mu)^{2}$; since $\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n}) = n\bar{X} _ {n} - n\bar{X} _ {n} = 0$, the cross term vanishes identically, leaving $\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} = n\widehat{\sigma} _ {\mathrm{mle}}^{2} + n(\bar{X} _ {n} - \mu)^{2}$. Multiplying by $-\nu/2$ and applying $\exp(a + b) = \exp(a)\exp(b)$ (`Theorem A.7`) establishes the second line of (16.2), demonstrating by Neyman's factorization criterion that $(\bar{X} _ {n}, \widehat{\sigma} _ {\mathrm{mle}}^{2})$ is a two-dimensional sufficient statistic for $(\mu, \nu)$.

**Note.** The sample mean is denoted by X-bar with subscript n. The variance estimate uses divisor n. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 331-340; manuscript p. 324.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L165-L215)
