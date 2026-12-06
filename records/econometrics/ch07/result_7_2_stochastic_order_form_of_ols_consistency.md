[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.2 stochastic-order form of OLS consistency)

**Depends on:** Theorem 7.1

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.1.

**Delivers.** A little-o probability representation of the OLS estimation error.

**Statement.**

$$
    \widehat{\beta}=\beta+o _ {p}(1) . \qquad (7.4)
$$

**Proof.**
Theorem 7.1 states that the OLS estimator $\widehat{\beta}$ converges in probability to $\beta$ as $n$ increases and thus $\widehat{\beta}$ is consistent for $\beta$. In the stochastic order notation, Theorem 7.1 can be equivalently written as

**Note (addendum).** Mathematical completion: Under `Assumption 7.1`, let $R _ {n} := \widehat{\beta} - \beta \in ℝ^{k}$ (defined Borel-measurably outside $\lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$). Extending `Definition (6.7 little o in probability)` to $ℝ^{k}$-valued sequences via the Euclidean norm $\Vert\cdot\Vert$ (`Result (6.2 componentwise convergence in probability)`), $R _ {n} = o _ {p}(1)$ means $R _ {n} \xrightarrow{p} 0 \in ℝ^{k}$, i.e., $\lim _ {n \to \infty}ℙ[\Vert\widehat{\beta} - \beta\Vert \gt \delta] = 0$ for every ${\delta \gt 0}$, which by `Definition 6.1` is equivalent to $\widehat{\beta} \xrightarrow{p} \beta$ (`Theorem 7.1`) and decomposes $\widehat{\beta} = \beta + R _ {n} = \beta + o _ {p}(1)$.

**Note.** The preceding sentence identifies this expression as the stochastic-order restatement of Theorem 7.1. Section 7.2 Consistency of Least Squares Estimator. Source passage: Ch_07/Ch_07.md, lines 92-94; proof lines 90-90; manuscript p. 164.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L575-L597)
