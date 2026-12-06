[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.6

**Depends on:** Definition 6.2, Definition 6.7, Definition (6.12 best linear unbiased estimator), Definition (6.9 population mean and variance)

**Regime.** i.i.d. observations with finite variance, linear unbiased estimators of the mean.

**Delivers.** Minimum variance of the sample mean among linear unbiased estimators.

**Statement.**
**Theorem 6.6** **Best Linear Unbiased Estimator (BLUE)**. If $\sigma^{2}\lt\infty$ the sample mean $\bar{X} _ {n}$ has the lowest variance among all linear unbiased estimators of $\mu$.

**Proof.**
Unbiasedness requires

$$
    𝔼[\tilde{\mu}]=𝔼\left[\sum _ {i=1}^{n} w _ {i} X _ {i}\right]=\sum _ {i=1}^{n} w _ {i} 𝔼\left[X _ {i}\right]=\sum _ {i=1}^{n} w _ {i} \mu=\mu,
$$

which holds if and only if $\sum _ {i=1}^{n} w _ {i}=1$. The variance of $\widetilde{\mu}$ is

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\mu}]=\mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} w _ {i} X _ {i}\right]=\sigma^{2} \sum _ {i=1}^{n} w _ {i}^{2} .
$$

Hence the best (minimum variance) estimator is $\widetilde{\mu}=\sum _ {i=1}^{n} w _ {i} X _ {i}$ with the weights selected to minimize $\sum _ {i=1}^{n} w _ {i}^{2}$ subject to the restriction $\sum _ {i=1}^{n} w _ {i}=1$.

This can be solved by Lagrangian methods. The problem is to minimize

$$
    L\left(w _ {1}, \ldots, w _ {n}\right)=\sum _ {i=1}^{n} w _ {i}^{2}-\lambda\left(\sum _ {i=1}^{n} w _ {i}-1\right) .
$$

The first order condition with respect to $w _ {i}$ is $2 w _ {i}-\lambda=0$ or $w _ {i}=\lambda / 2$. This implies the optimal weights are all identical, which implies they must satisfy $w _ {i}=1 / n$ in order to satisfy $\sum _ {i=1}^{n} w _ {i}=1$. We conclude that the BLUE estimator is

$$
    \sum _ {i=1}^{n} \frac{1}{n} X _ {i}=\bar{X} _ {n} .
$$

We have shown that the sample mean is BLUE.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and i.i.d. (or merely pairwise uncorrelated) observations with common mean $\mu$ and common variance $0 \le \sigma^{2} \lt \infty$ ($𝔼[X^{2}] \lt \infty$; this is the intercept-only $k = 1, 𝑿 = 𝟏 _ {n}$ specialization of the Gauss-Markov theorem in `hansen_2022_econometrics :: Result (4.8 best linear unbiased estimator)` and `hansen_2022_econometrics :: Theorem 4.2`). Three points complete the formalization: (1) *Unbiasedness characterization*: For a single law with $\mu = 0$, $(\sum _ {i=1}^{n}w _ {i})\mu = \mu$ holds for all $w \in ℝ^{n}$ (and $w = 0$ gives zero variance); the equivalence $𝔼 _ {F}[\widetilde{\mu}] = \mu(F) \iff \sum _ {i=1}^{n}w _ {i} = 1$ holds because unbiasedness (`Definition 6.9`) is imposed across a family $ℱ$ containing at least one distribution with $\mu(F) \ne 0$ (such as $ℱ _ {2} = \lbrace F : 𝔼 _ {F}[X^{2}] \lt \infty\rbrace$). (2) *Global optimality and strict uniqueness without second-order calculus gaps*: For any $w _ {1}, \dots, w _ {n} \in ℝ$ satisfying $\sum _ {i=1}^{n}w _ {i} = 1$, expanding $\sum _ {i=1}^{n}(w _ {i} - \frac{1}{n})^{2}$ yields $\sum _ {i=1}^{n}w _ {i}^{2} - \frac{1}{n} = \sum _ {i=1}^{n}(w _ {i} - \frac{1}{n})^{2} + \frac{2}{n}\sum _ {i=1}^{n}(w _ {i} - \frac{1}{n}) = \sum _ {i=1}^{n}(w _ {i} - \frac{1}{n})^{2} \ge 0$, with equality if and only if $w _ {1} = \dots = w _ {n} = \frac{1}{n}$. Multiplying by $\sigma^{2} \ge 0$ gives $\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] = \frac{\sigma^{2}}{n} + \sigma^{2}\sum _ {i=1}^{n}(w _ {i} - \frac{1}{n})^{2} \ge \frac{\sigma^{2}}{n} = \mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}]$ globally; when $0 \lt \sigma^{2} \lt \infty$, $\bar{X} _ {n}$ is the *unique* BLUE, whereas when $\sigma^{2} = 0$, every weight vector with $\sum _ {i=1}^{n}w _ {i} = 1$ gives $\widetilde{\mu} = \mu$ a.s. and variance ${0}$. (3) *Unbiasedness vs. MSE admissibility*: Optimality in Theorem 6.6 requires *unbiasedness*; dropping unbiasedness allows linear shrinkage $(1 - w)\bar{X} _ {n}$ to achieve lower MSE at small $\vert\mu\vert$ (Theorem 15.2; `hansen_2022_econometrics :: Theorem 28.11`), and in dimension $m \ge 3$ feasible nonlinear James-Stein estimators strictly dominate $\bar{X} _ {n}$ in weighted MSE across *all* $\mu \in ℝ^{m}$ (Stein (1956); James and Stein (1961); Theorem 15.3; `hansen_2022_econometrics :: Theorem 28.12`).

**Note.** The section enforces the weight-sum constraint and minimizes the variance by a Lagrangian before stating the theorem. Section 6.12 Best Unbiased Estimator. Source passage: Ch_06/Ch_06.md, lines 444-444; proof lines 416-442; manuscript p. 138.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (3) Stein, Charles (1956): “Inadmissibility of the usual estimator for the mean of a multivariate normal distribution,” in *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, *Volume 1: Contributions to the Theory of Statistics*, Jerzy Neyman (editor), 197-206. University of California Press. · [DOI 10.1525/9780520313880-018](https://doi.org/10.1525/9780520313880-018)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L882-L900). Also: [`theorem_6_6_uncorrelated_var_eq`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L847-L880), [`theorem_6_6_uncorrelated_eq_iff`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L902-L929), [`theorem_6_6_eq_iff`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L931-L944), [`theorem_6_6_pairwise`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L216-L254), [`theorem_6_6`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L256-L266)
