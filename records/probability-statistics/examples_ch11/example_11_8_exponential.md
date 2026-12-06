[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.8 exponential)

**Depends on:** Procedure (11.7 parametric method of moments), Result (11.2 multivariate sample mean inference)

**Statement.**
**Example**: Exponential. The density is $f(x \mid \lambda)=\frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right)$. In this model $\lambda=𝔼[X]$. The expected value $𝔼[X]$ is estimated by the sample mean $\bar{X} _ {n}$. The unknown $\lambda$ is then estimated by matching the moment equation, e.g.

$$
    \widehat{\lambda}=\bar{X} _ {n} .
$$

In this case we have the simple solution $\widehat{\lambda}=\bar{X} _ {n}$.

In this example we have the immediate answer for the asymptotic distribution

$$
    \sqrt{n}(\widehat{\lambda}-\lambda) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \sigma _ {X}^{2}\right) .
$$

Given the exponential assumption, we can write the variance as $\sigma _ {X}^{2}=\lambda^{2}$ if desired. Estimators for the asymptotic variance include $\widehat{\sigma} _ {X}^{2}$ and $\widehat{\lambda}^{2}=\bar{X} _ {n}^{2}$ (the second is valid due to the parametric assumption).

**Note (addendum).** Mathematical completion: The exponential density (`Definition (3.9 exponential distribution)`) requires support $x \gt 0$ (or $x \ge 0$) and parameter ${\lambda \gt 0}$. For any i.i.d. distribution with $𝔼[X^{2}] \lt \infty$, $\widehat{\lambda} = \bar{X} _ {n}$ estimates $𝔼[X]$ with $\sqrt{n}(\bar{X} _ {n} - 𝔼[X]) \xrightarrow{d} \mathrm{N}(0, \mathop{\mathrm{var}}\nolimits[X])$ and $\widehat{\sigma} _ {X}^{2} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[X]$ remains consistent even under distributional misspecification (cf. Theorem 10.16), whereas $\widehat{\lambda}^{2} = \bar{X} _ {n}^{2} \xrightarrow{p} (𝔼[X])^{2}$ by Theorem 7.4 and Theorem 7.7 is consistent for $\sigma _ {X}^{2}$ if and only if $\mathop{\mathrm{var}}\nolimits[X] = (𝔼[X])^{2}$ (as holds under $X \sim \mathop{\mathrm{Exponential}}\nolimits(\lambda)$, where $\widehat{\lambda} = \bar{X} _ {n}$ also coincides with the exact MLE and attains the Cramér-Rao bound $\lambda^{2}$).

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 534-548; manuscript p. 234.
