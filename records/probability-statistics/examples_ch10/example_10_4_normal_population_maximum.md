[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.4 normal population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: Normal distribution with known variance. The density of $X$ is

$$
    f(x \mid \mu)=\frac{1}{\left(2 \pi \sigma _ {0}^{2}\right)^{1 / 2}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma _ {0}^{2}}\right) .
$$

The log density is

$$
    \log f(x \mid \mu)=-\frac{1}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma _ {0}^{2}} .
$$

Thus

$$
    \ell(\mu)=-\frac{1}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{𝔼\left[(X-\mu)^{2}\right]}{2 \sigma _ {0}^{2}}=-\frac{1}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{\left(\mu _ {0}-\mu\right)^{2}}{2 \sigma _ {0}^{2}}-\frac{1}{2 \sigma _ {0}^{2}} .
$$

As this is a quadratic in $\mu$ we can see by inspection that it is maximized at $\mu=\mu _ {0}$.

**Note (printed slip).** In the display for ℓ(μ), the final term is printed as −1/(2σ₀²); since E[(X − μ)²] = (μ₀ − μ)² + σ₀², read −1/2.

**Note (addendum).** Mathematical completion: Assumes $\sigma _ {0}^{2} \gt 0$ and uses the orthogonal second-moment decomposition $𝔼[(X - \mu)^{2}] = 𝔼[((X - \mu _ {0}) + (\mu _ {0} - \mu))^{2}] = \mathop{\mathrm{var}}\nolimits[X] + (\mu _ {0} - \mu)^{2} = \sigma _ {0}^{2} + (\mu _ {0} - \mu)^{2}$ (`Theorem 2.5`). Since $-(\mu - \mu _ {0})^{2}/(2\sigma _ {0}^{2}) \le 0$ with equality if and only if $\mu = \mu _ {0}$, $\mu _ {0} = 𝔼[X]$ uniquely maximizes $\ell(\mu)$ over $ℝ$ for *every* distribution with finite variance $\sigma _ {0}^{2} \lt \infty$, whether normal or not (Gourieroux, Monfort, and Trognon (1984, Theorem 1)).

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 206-224; manuscript p. 197.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)
