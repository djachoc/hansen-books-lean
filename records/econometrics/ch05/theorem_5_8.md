[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.8

**Depends on:** Definition (5.9 t-ratio), Theorem 5.3, Result (5.6 conditional distribution of an OLS coefficient), Theorem 5.7

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Classical homoskedastic standard error and positive residual degrees of freedom.

**Delivers.** Exact Student t law with n − k degrees of freedom.

**Statement.**
**Theorem 5.8** In the normal regression model, $T \sim t _ {n-k}$.

**Proof.**
With algebraic re-scaling we can write the t-statistic as the ratio of the standardized statistic and the square root of the scaled variance estimator. Since the distributions of these two components are normal and chi-square, respectively, and independent, we deduce that the t-statistic has the distribution

$$
    \begin{aligned}
    T & =\frac{\widehat{\beta} _ {j}-\beta _ {j}}{\sqrt{\sigma^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}}} / \sqrt{\frac{(n-k) s^{2}}{\sigma^{2}} /(n-k)} \cr
    & \sim \frac{\mathrm{N}(0,1)}{\sqrt{\chi _ {n-k}^{2} /(n-k)}} \cr
    & \sim t _ {n-k}
    \end{aligned}
$$

a student $t$ distribution with $n-k$ degrees of freedom.

**Note (addendum).** Mathematical completion: Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \gt k \ge 1$, $\sigma^{2} \gt 0$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, and the classical homoskedastic standard error $s(\widehat{\beta} _ {j}) = \sqrt{s^{2}[(𝑿'𝑿)^{-1}] _ {jj}}$ (if $n \le k$, $s^{2}$ is undefined; if $\sigma^{2} = 0$, $T = 0/0$; if a robust $\mathrm{HC}$ standard error is used, e.g. for $n = 3, k = 1$ with uneven design $X = (1, 1, 10)'$, the denominator is a non-chi-square weighted sum of dependent squared residuals and $T \not\sim t _ {n-k}$). Conditional on $𝑿$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $Z _ {j} := (\widehat{\beta} _ {j} - \beta _ {j})/\sqrt{\sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj}} \mid 𝑿 \sim \mathrm{N}(0, 1)$ (`Result (5.6 conditional distribution of an OLS coefficient)`), $Q := (n - k)s^{2}/\sigma^{2} \mid 𝑿 \sim \chi _ {n-k}^{2}$ with $ℙ(Q \gt 0 \mid 𝑿) = 1$ (`Theorem 5.7`), and $Z _ {j} \perp Q \mid 𝑿$ because $Z _ {j}$ and $Q$ are measurable functions of $\widehat{\beta}$ and $\widehat{𝒆}$ (`Theorem 5.6`); hence item 7 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.20`) gives $T = Z _ {j}/\sqrt{Q/(n - k)} \mid 𝑿 \sim t _ {n-k}$. Remarkably, $T \sim t _ {n-k}$ also holds **unconditionally** (and $T \perp 𝑿$) for arbitrary stochastic $𝑿$ satisfying $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$: although $\widehat{\beta} _ {j} - \beta _ {j} = \sigma\sqrt{[(𝑿'𝑿)^{-1}] _ {jj}}\thinspace Z _ {j}$ is unconditionally a scale mixture of normals, non-normal unless $[(𝑿'𝑿)^{-1}] _ {j j}$ is almost surely constant (`Theorem 5.4`, `Theorem 5.5`), studentizing divides out the random conditional scale $\sqrt{[(𝑿'𝑿)^{-1}] _ {jj}}$ so $ℙ(T \le u \mid 𝑿) = F _ {t _ {n-k}}(u)$ does not depend on $𝑿$, and integrating over $𝑿$ via the law of iterated expectations gives $ℙ(T \le u) = 𝔼[ℙ(T \le u \mid 𝑿)] = F _ {t _ {n-k}}(u)$ for all $u \in ℝ$.

**Note.** The ratio calculation immediately before the discussion of pivotality uses independent normal and chi-square quantities. The paragraph after the box restricts the exact result to the classical standard error. Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 423-423; proof lines 407-417; manuscript p. 147.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L884-L968). Also: [`theorem_5_8`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L679-L882)
