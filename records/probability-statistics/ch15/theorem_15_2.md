[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.2

**Depends on:** Definition (15.3 fixed-weight shrinkage estimator), Result (15.3 fixed-weight shrinkage risk), Theorem 15.1

**Regime.** Unbiased initial estimator with covariance V and fixed shrinkage weight between zero and one.

**Delivers.** The MSE-improving weight interval, the minimizing weight and its attained MSE.

**Statement.**
**Theorem 15.2** If $\widehat{\theta} \sim(\theta, 𝑽)$ and $\widetilde{\theta}=(1-w) \widehat{\theta}$ then

1. $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$ if $0\lt w\lt2 K /(K+\lambda)$.
2. mse $[\widetilde{\theta}]$ is minimized by the shrinkage weight $w _ {0}=K /(K+\lambda)$.
3. The minimized MSE is mse $[\tilde{\theta}]=K \lambda /(K+\lambda)$.

**Proof.**
Its MSE equals

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\tilde{\theta}] & =\mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]^{\prime} 𝑽^{-1} \mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]\right) \cr
    & =w \theta^{\prime} 𝑽^{-1} w \theta+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} 𝑽(1-w)^{2}\right) \cr
    & =w^{2} \theta^{\prime} 𝑽^{-1} \theta+(1-w)^{2} \mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\right) \cr
    & =w^{2} \lambda+(1-w)^{2} K \qquad (15.3)
    \end{aligned}
$$

where $\lambda=\theta^{\prime} 𝑽^{-1} \theta$.

**Note (addendum).** Mathematical completion (omitted proof of parts 1–3): The printed proof stops at (15.3) without deriving parts 1–3, and requires $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and $𝑽 \gt 0$ so $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$ and $K + \lambda \ge K \ge 1 \gt 0$ (companion `hansen_2022_econometrics :: Theorem 28.11`; compare the constant-weight linear oracle (3.67) in Tsybakov (2009, Section 3.5)). Combining (15.3) with `Theorem 15.1` ($\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] = K$): (1) Over $w \in ℝ$, $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] - \mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] = w^{2}\lambda + (1 - w)^{2}K - K = w((K + \lambda)w - 2K) \lt 0$ if and only if $0 \lt w \lt 2K/(K + \lambda)$. Note that when $0 \le \lambda \lt K$, the upper endpoint $2K/(K + \lambda)$ exceeds ${1}$, so if $w$ is restricted to $[0, 1]$ as in `Definition (15.3 fixed-weight shrinkage estimator)`, the MSE-improving set within $[0, 1]$ is $(0, 1]$ for $\lambda \lt K$ and $(0, 2K/(K + \lambda))$ for $\lambda \ge K$. (2) Completing the square gives $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] = (K + \lambda)(w - w _ {0})^{2} + K\lambda/(K + \lambda)$ where $w _ {0} = K/(K + \lambda) \in (0, 1]$; since $K + \lambda \gt 0$, $w _ {0}$ is the unique global minimizer both on $ℝ$ and on $[0, 1]$. (3) Evaluating at $w = w _ {0}$ yields the infeasible linear-oracle MSE $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] = K\lambda/(K + \lambda) \lt K$.

**Note.** The source deduces the three parts from the preceding risk calculation. The proof range includes that calculation and its definition of λ. Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 96-100; proof lines 82-93; manuscript p. 306.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L396-L414). Also: [`theorem_15_2_part1_iff`](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L416-L451), [`theorem_15_2_part2_unique`](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L453-L476)
