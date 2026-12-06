[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.1

**Depends on:** Definition 6.2, Definition 6.7, Definition 6.9

**Regime.** i.i.d. observations with finite first absolute moment.

**Delivers.** Unbiasedness of the sample mean.

**Statement.**
**Theorem 6.1** $\bar{X} _ {n}$ is unbiased for $\mu=𝔼[X]$ if $𝔼\vert X\vert\lt\infty$.

**Proof.**
Returning to the sample mean, let's calculate its expectation.

$$
    𝔼\left[\bar{X} _ {n}\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[X _ {i}\right]=\frac{1}{n} \sum _ {i=1}^{n} \mu=\mu .
$$

The first equality holds by linearity of expectations. The second equality is the assumption that the observations are identically distributed with mean $\mu=𝔼[X]$, and the third equality is an algebraic simplification. Thus the expectation of the sample mean is the population expectation. This implies that the former is unbiased. The only assumption needed (beyond i.i.d. sampling) is that the expectation is finite. Thus the class of distributions for which $\bar{X} _ {n}$ is unbiased is the set of distributions with a finite expectation.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ (`Definition 6.7`; companion `hansen_2022_econometrics :: Result (4.3 sample mean expectation)`). Under $𝔼\vert X\vert \lt \infty$, identical marginal laws and the triangle inequality give $𝔼\vert\bar{X} _ {n}\vert \le \frac{1}{n}\sum _ {i=1}^{n}𝔼\vert X _ {i}\vert = 𝔼\vert X\vert \lt \infty$, verifying $\bar{X} _ {n} \in L^{1}(ℙ)$ so $\mathop{\mathrm{bias}}\nolimits[\bar{X} _ {n}]$ is well-defined (`Definition 6.8`), and finite-sum linearity of expectation (`Theorem A.17`; Bass (2024, Theorem 7.4)) yields $𝔼[\bar{X} _ {n}] = \mu$ (identifying $\bar{X} _ {n}$ as a $\text{degree-}{1}$ U-statistic in van der Vaart (1998, Example 12.1)). Notably, mutual independence is not needed in the proof: $𝔼[\bar{X} _ {n}] = \mu$ holds for any $n \ge 1$ observations satisfying $𝔼\vert X _ {i}\vert \lt \infty$ and $𝔼[X _ {i}] = \mu$ under arbitrary dependence across $i$. Conversely, $𝔼\vert X\vert \lt \infty$ cannot be dropped: for $X _ {i}$ i.i.d. standard Cauchy (`Result (3.13 Cauchy integer moments)`), $\bar{X} _ {n}$ is standard Cauchy and neither $\mu$ nor $𝔼[\bar{X} _ {n}]$ exists.

**Note.** The preceding paragraph computes the expectation term by term. Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 305-305; proof lines 297-303; manuscript p. 136.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L77-L87). Also: [`theorem_6_1_identDistrib`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L89-L96)
