[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.14

**Depends on:** Assumption 7.2, Assumption 7.3, Definition (7.17 homoskedastic Wald statistic), Theorem 7.13

**Regime.** i.i.d., finite fourth moments, smooth full-rank transformation and positive constant conditional error variance. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Convergence of the homoskedastic Wald statistic to chi-square with q degrees of freedom.

**Statement.**
**Theorem 7.14** Under Assumptions 7.2, 7.3, and $𝔼\left[e^{2} \mid X\right]=\sigma^{2}\gt0$, as $n \rightarrow \infty$, $W^{0}(\theta) \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Proof.**
Under the assumption of conditional homoskedasticity it has the same asymptotic distribution as $W(\theta)$.

**Note (addendum).** Mathematical completion: Complete proof of `Theorem 7.14` (which holds more generally when $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$ is weakened to condition (7.10) $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$ with $\sigma^{2} = 𝔼[e^{2}] \gt 0$): Under `Assumption 7.2` and $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$ with $\sigma^{2} \gt 0$, `Result (7.3 covariance simplification)` gives $\Omega = \sigma^{2}𝑸 _ {XX} \gt 0$ and $𝑽 _ {\beta} = 𝑽 _ {\beta}^{0} = \sigma^{2}𝑸 _ {XX}^{-1} \gt 0$; since $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ (`Assumption 7.3`), congruence (`Theorem A.4`) yields $𝑽 _ {\theta} = 𝑹'𝑽 _ {\beta}𝑹 = \sigma^{2}𝑹'𝑸 _ {XX}^{-1}𝑹 \gt 0$, automatically verifying `Assumption 7.4` without listing it separately. Meanwhile, `Theorem 7.5` gives $\widehat{𝑽} _ {\beta}^{0} \xrightarrow{p} 𝑽 _ {\beta}^{0} = 𝑽 _ {\beta}$ and `Assumption 7.3` with `Theorem 7.1` and `Theorem 6.6` gives $\widehat{𝑹} \xrightarrow{p} 𝑹$, so $\widehat{𝑽} _ {\theta}^{0} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}^{0}\widehat{𝑹} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$ and $(\widehat{𝑽} _ {\theta}^{0})^{-1} \xrightarrow{p} 𝑽 _ {\theta}^{-1}$ w.p.a. 1. Combining with $Z _ {n} := \sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\theta})$ (`Theorem 7.9`) via Slutsky's theorem and item 5 of `Theorem 5.3` gives $W^{0}(\theta) = Z _ {n}'(\widehat{𝑽} _ {\theta}^{0})^{-1}Z _ {n} \xrightarrow{d} Z'𝑽 _ {\theta}^{-1}Z \sim \chi _ {q}^{2}$ (with $W^{0}(\theta) - W(\theta) = o _ {p}(1){}$). Under heteroskedasticity violating (7.10), $W^{0}(\theta) \xrightarrow{d} Z'(𝑽 _ {\theta}^{0})^{-1}Z \stackrel{d}{=} \sum _ {j=1}^{q}\lambda _ {j}\xi _ {j}^{2}$ ($\xi _ {j} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $\lambda _ {j}$ the eigenvalues of $(𝑽 _ {\theta}^{0})^{-1/2}𝑽 _ {\theta}(𝑽 _ {\theta}^{0})^{-1/2}$), which is not $\chi _ {q}^{2}$ whenever some $\lambda _ {j} \ne 1$.

**Note.** The sentence following (7.38) identifies its limiting law with that of the preceding Wald statistic under conditional homoskedasticity. Section 7.17 Homoskedastic Wald Statistic. Source passage: Ch_07/Ch_07.md, lines 1129-1129; proof lines 1127-1127; manuscript p. 185.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2007-L2245). Also: [`theorem_7_14_of_scoreCov_eq`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2247-L2416)
