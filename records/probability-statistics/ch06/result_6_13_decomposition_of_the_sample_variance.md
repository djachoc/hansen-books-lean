[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.13 decomposition of the sample variance)

**Depends on:** Definition (6.7 plug-in variance and standard deviation), Definition (6.13 variance estimator with known mean), Exercise 6.8

**Regime.** Deterministic identity for sample and population centering, no moment condition in the algebra.

**Delivers.** Exact adjustment for estimating the mean.

**Statement.**
Next, we introduce an algebraic trick. Rewrite the expression for $\widehat{\sigma}^{2}$ as

$$
    \begin{aligned}
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)\right)^{2} \cr
    & =\widetilde{\sigma}^{2}-\left(\bar{X} _ {n}-\mu\right)^{2}
    \end{aligned}
    \qquad (6.1)
$$

(see Exercise 6.8). This shows that the sample variance estimator equals the idealized estimator minus an adjustment for estimation of $\mu$.

**Proof.** Not proved in source. The book says: "(see Exercise 6.8)."

**Note (addendum).** Mathematical completion (omitted proof of `Result (6.13 decomposition of the sample variance)`): Equation (6.1) holds deterministically for every integer $n \ge 1$, every tuple $(X _ {1}, \dots, X _ {n}) \in ℝ^{n}$, and every real scalar $\mu \in ℝ$ (requiring no randomness or moment conditions, and making Theorems 6.8, 6.9, 6.12, and 6.13 independent of unsolved Exercise 6.8; compare the regression residual decomposition in `hansen_2022_econometrics :: Result (3.13 feasible and infeasible error variance comparison)` and `hansen_2022_econometrics :: Result (4.11 bias of the residual variance estimator)`). Writing $X _ {i} - \bar{X} _ {n} = (X _ {i} - \mu) - (\bar{X} _ {n} - \mu)$ and noting $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu) = \bar{X} _ {n} - \mu$, expanding the square gives $\widehat{\sigma}^{2}$ ${} = \frac{1}{n}\sum _ {i=1}^{n}((X _ {i} - \mu) - (\bar{X} _ {n} - \mu))^{2}$ ${} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} - 2(\bar{X} _ {n} - \mu)\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu) + (\bar{X} _ {n} - \mu)^{2}$ ${} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} - (\bar{X} _ {n} - \mu)^{2}$ ${} = \widetilde{\sigma}^{2} - (\bar{X} _ {n} - \mu)^{2}$. (In $ℝ^{m}$, the identical outer-product expansion yields $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)(X _ {i} - \mu)^{\prime} - (\bar{X} _ {n} - \mu)(\bar{X} _ {n} - \mu)^{\prime}$.)

**Note.** The book defers the algebra to Exercise 6.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 478-488; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L135-L141)
