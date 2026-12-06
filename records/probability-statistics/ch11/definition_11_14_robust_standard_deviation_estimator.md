[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.14 robust standard deviation estimator)

**Depends on:** Definition (11.14 interquartile range)

**Statement.**
In general $R$ is proportional to $\sigma$ though the proportionality factor depends on the distribution. When $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ it turns out that $R \simeq 1.35 \sigma$. Hence $\sigma \simeq R / 1.35$. It follws that an estimator of $\sigma$ (valid under normality) is $\widehat{R} / 1.35$. While the estimator is not consistent for $\sigma$ under non-normality the deviation is small for a range of distributions. A further adjustment is to set

$$
    \widetilde{\sigma}=\min (s, \widehat{R} / 1.35) .
$$

By taking the smaller of the conventional estimator and the interquartile estimator, $\widetilde{\sigma}$ is protected against being "too large".

The robust estimator $\widetilde{\sigma}$ is not commonly used in econometrics as a direct estimator of the standard deviation, but is commonly used a robust estimator for bandwidth selection. (See Section 17.9.)

**Note (addendum).** Mathematical completion: Proportionality of $R$ to $\sigma$ holds within a continuous location-scale family $X = \mu + \sigma Z$ (${\sigma \gt 0}$, $\mathop{\mathrm{var}}\nolimits[Z] = 1$), where `Result (11.13 quantile equivariance)` gives $R = \sigma(q _ {Z}(0.75) - q _ {Z}(0.25))$ (outside location-scale families, $R$ can be finite when $\sigma = \infty$, as for Cauchy, or $R = 0$ while ${\sigma \gt 0}$, as when $ℙ[X = 0] = 0.8$ and $ℙ[X = 10] = 0.2$). Under $X \sim \mathrm{N}(\mu, \sigma^{2})$ (${\sigma \gt 0}$), $R = 2\Phi^{-1}(0.75)\sigma$ where $c _ {0} := 2\Phi^{-1}(0.75) \approx 1.34898 \simeq 1.35$ (cf. van der Vaart (1998, Example 21.11)); for i.i.d. observations with $𝔼[X^{2}] \lt \infty$ and unique quartiles ($n \ge 2$), Theorem 7.7 yields $\widetilde{\sigma} = \min(s, \widehat{R}/1.35) \xrightarrow{p} \min(\sigma, R/1.35)$ (and $\min(s, \widehat{R}/c _ {0}) \xrightarrow{p} \sigma$ under normality; used directly in `Definition (17.9 sample reference bandwidth rules)`).

**Note.** At the start of Section 11.14, s denotes the conventional sample standard deviation. Section 11.14 Robust Variance Estimation. Source passage: Ch_11/Ch_11.md, lines 1008-1016; manuscript p. 244.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
