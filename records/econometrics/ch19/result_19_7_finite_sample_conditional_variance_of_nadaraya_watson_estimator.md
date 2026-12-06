[Econometrics: records](../README.md) / [`ch19`](README.md)

### Result (19.7 finite-sample conditional variance of Nadaraya-Watson estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.3 Nadaraya-Watson estimator)

**Regime.** i.i.d. observations with conditional error variance sigma^2(X_i) = E[e_i^2 &#124; X_i]; inherited: Definition (19.1 nonparametric regression model)

**Delivers.** exact finite-sample conditional variance var[m_nw(x) &#124; X] of the Nadaraya-Watson estimator

**Statement.**
Since the denominator is a function only of $X _ {i}$ and the numerator is linear in $e _ {i}$ we can calculate that the finite sample variance of $\widehat{m} _ {\mathrm{nw}}(x)$ is

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} \sigma^{2}\left(X _ {i}\right)}{\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\right)^{2}} . \qquad (19.4)
$$

**Referenced equations:**

$$
    𝔼\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) 𝔼\left[Y _ {i} \mid X _ {i}\right]}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)}=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) m\left(X _ {i}\right)}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} . \qquad (19.3)
$$

**Proof.**
From (19.3) we deduce that

$$
    \widehat{m} _ {\mathrm{nw}}(x)-𝔼\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) e _ {i}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} .
$$

**Note (addendum).** Mathematical completion: Formula (19.4) holds on the $\sigma(𝑿)$-measurable event $\lbrace D _ {n}(x) \gt 0\rbrace$ where $D _ {n}(x) := \sum _ {i=1}^{n} K((X _ {i} - x)/h)$ and requires mutual independence of the pairs $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ together with $𝔼[e _ {i} \mid X _ {i}] = 0$ and $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i}) \lt \infty$ a.s. Specifically, mutual independence of $((e _ {i}, X _ {i})) _ {i=1}^{n}$ implies that $(e _ {1}, \dots, e _ {n})$ are conditionally independent given the full regressor vector $𝑿 = (X _ {1}, \dots, X _ {n})^{\prime}$, with $𝔼[e _ {i} \mid 𝑿] = 𝔼[e _ {i} \mid X _ {i}] = 0$ a.s., $𝔼[e _ {i}^{2} \mid 𝑿] = 𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i})$ a.s., and $𝔼[e _ {i}e _ {j} \mid 𝑿] = 𝔼[e _ {i} \mid 𝑿]𝔼[e _ {j} \mid 𝑿] = 0$ a.s. for $i \ne j$ (if observations are clustered as in Section 19.20, $𝔼[e _ {i}e _ {j} \mid 𝑿] \ne 0$ adds off-diagonal covariance terms to the numerator of (19.4)). Pulling out the $\sigma(𝑿)$-measurable weights $w _ {n i}(x) = K((X _ {i} - x)/h)/D _ {n}(x)$ on $\lbrace D _ {n}(x) \gt 0\rbrace$ gives $\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿] = 𝔼\bigl[\bigl(\sum _ {i=1}^{n} w _ {ni}(x)e _ {i}\bigr)^{2} \mid 𝑿\bigr] = \sum _ {i=1}^{n} w _ {ni}(x)^{2}𝔼[e _ {i}^{2} \mid 𝑿] + \sum _ {i \ne j} w _ {ni}(x)w _ {nj}(x)𝔼[e _ {i}e _ {j} \mid 𝑿] = \frac{\sum _ {i=1}^{n} K((X _ {i} - x)/h)^{2}\sigma^{2}(X _ {i})}{D _ {n}(x)^{2}}$.

**Note.** Derived immediately before the statement by subtracting the conditional expectation (19.3) from $\widehat{m} _ {\mathrm{nw}}(x)$. Section 19.7 Asymptotic Variance. Source passage: Ch_19/Ch_19.md, lines 256-260; proof lines 250-254; manuscript p. 679.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/ConditionalVariance.lean#L242-L289)
