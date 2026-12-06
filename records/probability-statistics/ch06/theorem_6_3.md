[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.3

**Depends on:** Definition 6.2, Definition 6.7, Definition (6.10 sampling variance), Definition (6.9 population mean and variance), Exercise 4.12

**Regime.** i.i.d. observations with finite second moment.

**Delivers.** Sampling variance of the sample mean.

**Statement.**
**Theorem 6.3** If $𝔼\left[X^{2}\right]\lt\infty$ then $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\sigma^{2} / n$.

**Proof.**
Take the sample mean $\bar{X} _ {n}$ and consider its variance. The key is the following equality. The assumption that $X _ {i}$ are mutually independent implies that they are uncorrelated. Uncorrelatedness implies that the variance of the sum equals the sum of the variances

$$
    \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} X _ {i}\right]=\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits\left[X _ {i}\right] .
$$

See Exercise 4.12. The assumption of identical distributions implies $\mathop{\mathrm{var}}\nolimits\left[X _ {i}\right]=\sigma^{2}$ are identical across $i$. Hence the above expression equals $n \sigma^{2}$. Thus

$$
    \mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\mathop{\mathrm{var}}\nolimits\left[\frac{1}{n} \sum _ {i=1}^{n} X _ {i}\right]=\frac{1}{n^{2}} \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} X _ {i}\right]=\frac{\sigma^{2}}{n} .
$$

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and i.i.d. (or more generally, pairwise uncorrelated) observations $X _ {1}, \dots, X _ {n}$ with common mean $\mu$ and common finite second moment $𝔼[X _ {i}^{2}] \lt \infty$ (companion `hansen_2022_econometrics :: Result (4.3 sample mean variance)`). First, $𝔼[X^{2}] \lt \infty$ implies $𝔼\vert X\vert \le (𝔼[X^{2}])^{1/2} \lt \infty$ (Davidson (1994, Theorem 9.23)), so $\mu = 𝔼[X _ {i}]$ is finite, $𝔼[\bar{X} _ {n}] = \mu$ by Theorem 6.1, and $\vert(X _ {i} - \mu)(X _ {j} - \mu)\vert \le \frac{1}{2}((X _ {i} - \mu)^{2} + (X _ {j} - \mu)^{2}) \in L^{1}(ℙ)$. To make the proof self-contained without relying on unsolved Exercise 4.12, note that for $i \ne j$, mutual independence of $X _ {i}$ and $X _ {j}$ implies independence of $X _ {i} - \mu$ and $X _ {j} - \mu$, so Bass (2024, Theorem 21.10) and Davidson (1994, Theorem 9.17) give $𝔼[(X _ {i} - \mu)(X _ {j} - \mu)] = 𝔼[X _ {i} - \mu]𝔼[X _ {j} - \mu] = 0$; expanding the square directly via Bass (2024, Theorem 7.4) gives $\mathop{\mathrm{var}}\nolimits[\sum _ {i=1}^{n}X _ {i}] = 𝔼[(\sum _ {i=1}^{n}(X _ {i} - \mu))^{2}] = \sum _ {i=1}^{n}𝔼[(X _ {i} - \mu)^{2}] + \sum _ {1 \le i \ne j \le n}𝔼[(X _ {i} - \mu)(X _ {j} - \mu)] = n\sigma^{2}$, whence $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = \frac{1}{n^{2}}(n\sigma^{2}) = \frac{\sigma^{2}}{n}$ (by contrast, under finite-population sampling without replacement of size $n$ from $N \ge 2$ units, negative cross-observation covariance scales $\sigma^{2}/n$ by the finite-population correction $\frac{N - n}{N - 1} \le 1$; cf. Kallenberg (2005, Proposition 1.12)).

**Note.** The preceding calculation sums the variances of independent observations. The proof cites Exercise 4.12, which is UNVERIFIED as an exercise posed without a solution. Section 6.10 Estimation Variance. Source passage: Ch_06/Ch_06.md, lines 371-371; proof lines 359-369; manuscript p. 137.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L165-L173). Also: [`theorem_6_3_uncorrelated`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L812-L829), [`theorem_6_3_pairwise`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L147-L163)
