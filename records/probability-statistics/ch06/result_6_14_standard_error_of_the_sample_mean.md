[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.14 standard error of the sample mean)

**Depends on:** Theorem 6.3, Theorem 6.9, Definition 6.11, Definition (6.13 bias-corrected variance estimator)

**Regime.** i.i.d. observations with finite variance, using the bias-corrected sample variance.

**Delivers.** Estimated standard error of the mean and an unbiased estimator of its sampling variance.

**Statement.**
The standard error for $\bar{X} _ {n}$ is the square root of this estimator, or

$$
    s\left(\bar{X} _ {n}\right)=\frac{s}{\sqrt{n}} .
$$

**Proof.**
For the estimator $\bar{X} _ {n}$ of the population expectation $\mu$ the exact variance is $\sigma^{2} / n$. If we use the unbiased estimator $s^{2}$ for $\sigma^{2}$ then an unbiased estimator of $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]$ is $s^{2} / n$.

**Note (addendum).** Mathematical completion: Requires $n \ge 2$ (so $s^{2}$ and $s = \sqrt{s^{2}} \ge 0$ are well-defined) and i.i.d. observations with $𝔼[X^{2}] \lt \infty$, under which Theorem 6.3, Theorem 6.4, and Theorem 6.9 give $𝔼[s^{2}/n] = \frac{1}{n}𝔼[s^{2}] = \frac{\sigma^{2}}{n} = \mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}]$ (companion `hansen_2022_econometrics :: Result (4.15 coefficient standard errors)`). Notably, for every sample $(X _ {1}, \dots, X _ {n}) \in ℝ^{n}$ ($n \ge 2$), the leave-one-out means $\bar{X} _ {(-i)} = \frac{1}{n - 1}(n\bar{X} _ {n} - X _ {i})$ satisfy $\bar{X} _ {(-i)} - \bar{X} _ {n} = -\frac{1}{n - 1}(X _ {i} - \bar{X} _ {n})$, so Tukey's $\text{delete-}{1}$ jackknife variance estimator $\widehat{V}^{\mathrm{jack}}(\bar{X} _ {n}) = \frac{n - 1}{n}\sum _ {i=1}^{n}(\bar{X} _ {(-i)} - \bar{X} _ {n})^{2}$ equals $\frac{s^{2}}{n}$ identically (`hansen_2022_econometrics :: Definition (10.3 jackknife variance estimator)` and `hansen_2022_econometrics :: Result (10.3 jackknife variance of the mean)`; for general nonlinear symmetric statistics, Efron and Stein (1981, Theorem 1) and Efron and Stein (1981, Theorem 2) prove finite-sample upward-bias conservativeness of the $\text{delete-}{1}$ sum of squares).

**Note.** The same paragraph substitutes the unbiased variance estimator into the sampling variance and takes the square root. Section 6.14 Standard Error. Source passage: Ch_06/Ch_06.md, lines 535-539; proof lines 534-534; manuscript p. 140.

**Note (references).** (1) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L193-L208)
