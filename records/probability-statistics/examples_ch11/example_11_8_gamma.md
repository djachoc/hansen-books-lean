[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.8 gamma)

**Depends on:** Procedure (11.7 parametric method of moments), Result (11.7 parametric moment estimator limit)

**Statement.**
**Example**: Gamma $(\alpha, \beta)$. The first two central moments are

$$
    \begin{aligned}
    𝔼[X] & =\frac{\alpha}{\beta} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{\alpha}{\beta^{2}} .
    \end{aligned}
$$

Solving for the parameters in terms of the moments we find

$$
    \begin{aligned}
    \alpha & =\frac{(𝔼[X])^{2}}{\mathop{\mathrm{var}}\nolimits[X]} \cr
    \beta & =\frac{𝔼[X]}{\mathop{\mathrm{var}}\nolimits[X]} .
    \end{aligned}
$$

The method-of-moments estimators are

$$
    \begin{aligned}
    & \widehat{\alpha}=\frac{\bar{X} _ {n}^{2}}{\widehat{\sigma}^{2}} \cr
    & \widehat{\beta}=\frac{\bar{X} _ {n}}{\widehat{\sigma}^{2}} .
    \end{aligned}
$$

To illustrate, consider estimation of the parameters using the wage observations. We have $\bar{X} _ {n}=31.9$ and $\widehat{\sigma}^{2}=834$. This implies $\widehat{\alpha}=1.2$ and $\widehat{\beta}=0.04$.

Now consider the asymptotic variance. Take $\widehat{\alpha}$. It can be written as

$$
    \begin{aligned}
    \widehat{\alpha} & =h\left(\widehat{\mu} _ {1}, \widehat{\mu} _ {2}\right)=\frac{\widehat{\mu} _ {1}^{2}}{\widehat{\mu} _ {2}-\widehat{\mu} _ {1}^{2}} \cr
    \widehat{\mu} _ {1} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i} \cr
    \widehat{\mu} _ {2} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2} .
    \end{aligned}
$$

The asymptotic variance is

$$
    V _ {\alpha}=𝑯^{\prime} 𝑽 𝑯
$$

where

$$
    𝑽=\left(\begin{array}{cc}
    \mathop{\mathrm{var}}\nolimits[X] & \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) \cr
    \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) & \mathop{\mathrm{var}}\nolimits\left[X^{2}\right]
    \end{array}\right)
$$

and $𝑯$ is the vector of derivatives of $h\left(\mu _ {1}, \mu _ {2}\right)$. To calculate it:

$$
    𝑯\left(\mu _ {1}, \mu _ {2}\right)=\binom{\frac{\partial}{\partial \mu _ {1}} \frac{\mu _ {1}^{2}}{\mu _ {2}-\mu _ {1}^{2}}}{\frac{\partial}{\partial \mu _ {2}} \frac{\mu _ {1}^{2}}{\mu _ {2}-\mu _ {1}^{2}}}=\binom{\frac{2 \mu _ {1} \mu _ {2}}{\left(\mu _ {2}-\mu _ {1}^{2}\right)^{2}}}{\frac{-2 \mu _ {1}^{2}}{\left(\mu _ {2}-\mu _ {1}^{2}\right)^{2}}}=\binom{\frac{2 𝔼[X]\left(\mathop{\mathrm{var}}\nolimits[X]+(𝔼[X])^{2}\right)}{\mathop{\mathrm{var}}\nolimits[X]^{2}}}{\frac{-2(𝔼[X])^{2}}{\mathop{\mathrm{var}}\nolimits[X]^{2}}}=\binom{2 \beta(1+\alpha)}{-2 \beta^{2}} .
$$

**Note (printed slip).** The opening sentence prints “The first two central moments are” before displaying 𝔼[X] = α/β and var[X] = α/β²; 𝔼[X] is the mean (first raw moment) and var[X] is the second central moment.

**Note (printed slip).** In the second row of H(μ₁, μ₂), differentiating μ₁²/(μ₂ − μ₁²) with respect to μ₂ is printed as −2μ₁²/(μ₂ − μ₁²)² = −2(𝔼[X])²/var[X]² = −2β²; omit the spurious factor of 2 throughout to read −μ₁²/(μ₂ − μ₁²)² = −(𝔼[X])²/var[X]² = −β².

**Note (addendum).** Mathematical completion: Requires support $x \gt 0$ and parameters ${\alpha \gt 0, \beta \gt 0}$ (`Definition (3.17 gamma distribution)`), with $\widehat{\sigma}^{2} \gt 0$ in finite samples (which holds with probability ${1}$ for $n \ge 2$ under any continuous distribution) and $𝔼[X^{4}] \lt \infty$ for semiparametric validity of `Result (11.7 parametric moment estimator limit)`. Completing the omitted evaluation under $X \sim \mathop{\mathrm{Gamma}}\nolimits(\alpha, \beta)$, raw moments $𝔼[X^{k}] = \beta^{-k}\prod _ {j=0}^{k-1}(\alpha + j)$ (`Result (3.17 gamma moments)`) give $\mathop{\mathrm{var}}\nolimits[X] = \alpha / \beta^{2}$, $\mathop{\mathrm{cov}}\nolimits(X, X^{2}) = 2\alpha(\alpha + 1) / \beta^{3}$, and $\mathop{\mathrm{var}}\nolimits[X^{2}] = 2\alpha(\alpha + 1)(2\alpha + 3) / \beta^{4}$; substituting the corrected derivative $𝑯 = (2\beta(1 + \alpha), -\beta^{2})^{\prime}$ yields the scale-free closed form $V _ {\alpha} = 𝑯^{\prime}𝑽𝑯 = 4\alpha(\alpha + 1)^{2} - 8\alpha(\alpha + 1)^{2} + 2\alpha(\alpha + 1)(2\alpha + 3) = 2\alpha(\alpha + 1)$ (and analogously $V _ {\beta} = \beta^{2}(2\alpha + 3) / \alpha$ for $\widehat{\beta} = \widehat{\mu} _ {1}/(\widehat{\mu} _ {2} - \widehat{\mu} _ {1}^{2})$, strictly exceeding the Gamma MLE Cramér-Rao bound of Newey and McFadden (1994, Theorem 5.1) because $\log X$ is omitted from $(X, X^{2}){}$).

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 552-610; manuscript p. 234-235.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
