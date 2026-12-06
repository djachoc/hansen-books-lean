[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.13 unbiased variance estimator with known mean)

**Depends on:** Definition (6.13 variance estimator with known mean), Theorem 6.1

**Regime.** i.i.d. observations with known mean and finite variance.

**Delivers.** Unbiasedness of the average squared deviation from the population mean.

**Statement.**
Thus $\widetilde{\sigma}^{2}$ is unbiased for $\sigma^{2}$.

**Proof.**
This is a sample average of the i.i.d. variables $\left(X _ {i}-\mu\right)^{2}$. Hence it has expectation

$$
    𝔼\left[\widetilde{\sigma}^{2}\right]=𝔼\left[\left(X _ {i}-\mu\right)^{2}\right]=\sigma^{2} .
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and identically distributed observations with $𝔼[X^{2}] \lt \infty$, which ensures $\mu = 𝔼[X] \in ℝ$ is finite and $(X _ {i} - \mu)^{2} \in L^{1}(ℙ)$ with $𝔼[(X _ {i} - \mu)^{2}] = \sigma^{2} \lt \infty$; by `Result (6.2 transformations of an i.i.d. sample)` and Theorem 6.1 (or finite-sum linearity in Bass (2024, Theorem 7.4) without needing mutual independence), $𝔼[\widetilde{\sigma}^{2}] = \sigma^{2}$ (moreover, under $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \sigma^{2})$ with *known* $\mu$, $\widetilde{\sigma}^{2}$ attains the Cramér-Rao lower bound $2\sigma^{4}/n$ of Theorem 10.6 and `hansen_2022_econometrics :: Result (5.14 Cramér-Rao lower bound)`).

**Note.** The text identifies an i.i.d. average and computes its expectation. Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 476-476; proof lines 470-474; manuscript p. 139.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L72-L93)
