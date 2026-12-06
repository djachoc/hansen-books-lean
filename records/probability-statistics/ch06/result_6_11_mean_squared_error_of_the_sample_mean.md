[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.11 mean squared error of the sample mean)

**Depends on:** Theorem 6.5, Theorem 6.1, Theorem 6.3

**Regime.** i.i.d. observations with finite variance.

**Delivers.** Exact mean squared error of the sample mean.

**Statement.**
Since $\bar{X} _ {n}$ is unbiased this means

$$
    \mathop{\mathrm{mse}}\nolimits\left[\bar{X} _ {n}\right]=\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\frac{\sigma^{2}}{n} .
$$

**Proof.**
When an estimator is unbiased its MSE equals its variance.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and i.i.d. (or pairwise uncorrelated equal-mean, equal-variance) observations with $𝔼[X^{2}] \lt \infty$, which ensures $𝔼\vert X\vert \lt \infty$, $\mathop{\mathrm{bias}}\nolimits[\bar{X} _ {n}] = 0$ by Theorem 6.1, $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = \sigma^{2}/n \lt \infty$ by Theorem 6.3, and hence $\mathop{\mathrm{mse}}\nolimits[\bar{X} _ {n}] = \sigma^{2}/n$ by Theorem 6.5 (companion `hansen_2022_econometrics :: Result (4.3 sample mean variance)`).

**Note.** The immediately preceding sentence specializes the decomposition to an unbiased estimator. Section 6.11 Mean Squared Error. Source passage: Ch_06/Ch_06.md, lines 407-411; proof lines 406-406; manuscript p. 138.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L198-L212). Also: [`result_6_11_mean_squared_error_sample_mean_uncorrelated`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L831-L845)
