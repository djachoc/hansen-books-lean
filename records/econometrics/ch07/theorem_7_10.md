[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.10

**Depends on:** Assumption 7.2, Assumption 7.3, Definition (7.10 asymptotic covariance matrix estimator), Theorem 7.1, Theorem 7.6

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix and continuously differentiable transformation with full-rank derivative. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Consistency of the covariance estimator for a smooth parameter transformation.

**Statement.**
**Theorem 7.10** Under Assumptions 7.2 and 7.3, as $n \rightarrow \infty, \widehat{𝑽} _ {\theta} \xrightarrow[p]{ } 𝑽 _ {\theta}$.

**Proof.**
The estimator $\widehat{𝑽} _ {\theta}$ is consistent for $𝑽 _ {\theta}$ under the conditions of Theorem 7.9 because $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$ by Theorem 7.6 and

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime} \underset{p}{\longrightarrow} \frac{\partial}{\partial \beta} r(\beta)^{\prime}=𝑹
$$

because $\widehat{\beta} \xrightarrow[p]{ } \beta$ and the function $\frac{\partial}{\partial \beta} r(\beta)^{\prime}$ is continuous in $\beta$.

**Note (addendum).** Mathematical completion: Because Section 7.9 defines $\widehat{𝑽} _ {\beta}$ to denote any of the four estimators HC0, HC1, HC2, or HC3, invoke both `Theorem 7.6` (for HC0) and `Theorem 7.7` (for HC1–HC3) under `Assumption 7.2` to obtain $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$. Extending $b \mapsto \frac{\partial}{\partial\beta}r(b)'$ Borel-measurably outside its open differentiability domain $U \ni \beta$, continuity at $\beta$ (`Assumption 7.3`), $\widehat{\beta} \xrightarrow{p} \beta$ (`Theorem 7.1`), and `Theorem 6.6` give $\widehat{𝑹} \xrightarrow{p} 𝑹$; combining both limits via `Result (6.2 componentwise convergence in probability)` and `Theorem 6.6` on the continuous map $(𝑨, 𝑩) \mapsto 𝑨'𝑩𝑨$ yields $\widehat{𝑽} _ {\theta} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}\widehat{𝑹} \xrightarrow{p} 𝑹'𝑽 _ {\beta}𝑹 = 𝑽 _ {\theta}$ (similarly, under `Assumption 7.1` and `Assumption 7.3` alone, `Theorem 7.5` gives $\widehat{𝑽} _ {\theta}^{0} \xrightarrow{p} 𝑹'𝑽 _ {\beta}^{0}𝑹$).

**Note.** Section 7.10 uses continuity of the derivative at the true coefficient and consistency of the estimated coefficient covariance. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 751-751; proof lines 743-749; manuscript p. 177.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L336-L375). Also: [`theorem_7_10_of_continuousAt_fderiv`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L377-L419), [`theorem_7_10_homo`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L421-L462)
