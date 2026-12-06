[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.5

**Depends on:** Assumption 7.1, Definition (7.6 homoskedastic plug-in covariance estimator), Theorem 7.1, Theorem 7.4

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.1.

**Delivers.** Consistency of the homoskedastic plug-in estimator for the homoskedastic covariance formula.

**Statement.**
**Theorem 7.5** Under Assumption 7.1, $\widehat{𝑽} _ {\beta}^{0} \xrightarrow[p]{ } 𝑽 _ {\beta}^{0}$ as $n \rightarrow \infty$.

**Proof.**
Consistency of $\widehat{𝑽} _ {\beta}^{0}$ for $𝑽 _ {\beta}^{0}$ follows from consistency of the moment estimators $\widehat{𝑸} _ {X X}$ and $s^{2}$ and an application of the continuous mapping theorem. Specifically, Theorem 7.1 established $\widehat{𝑸} _ {X X} \xrightarrow[p]{} 𝑸 _ {X X}$, and Theorem 7.4 established $s^{2} \xrightarrow[p]{ } \sigma^{2}$. The function $𝑽 _ {\beta}^{0}=𝑸 _ {X X}^{-1} \sigma^{2}$ is a continuous function of $𝑸 _ {X X}$ and $\sigma^{2}$ so long as $𝑸 _ {X X}\gt0$, which holds true under Assumption 7.1.4. It follows by the CMT that

$$
    \widehat{𝑽} _ {\beta}^{0}=\widehat{𝑸} _ {X X}^{-1} s^{2} \xrightarrow[p]{ } 𝑸 _ {X X}^{-1} \sigma^{2}=𝑽 _ {\beta}^{0}
$$

so that $\widehat{𝑽} _ {\beta}^{0}$ is consistent for $𝑽 _ {\beta}^{0}$.

**Note (addendum).** Mathematical completion: Under `Assumption 7.1` (requiring only second moments, unlike `Theorem 7.6`), `Theorem 7.1` gives $\widehat{𝑸} _ {XX} \xrightarrow{p} 𝑸 _ {XX} \gt 0$ and `Theorem 7.4` gives $s^{2} \xrightarrow{p} \sigma^{2} \in [0, \infty)$ ($n \gt k$, fixed $k$). By `Result (6.2 componentwise convergence in probability)`, $(\mathop{\mathrm{vec}}\nolimits(\widehat{𝑸} _ {XX}), s^{2}) \xrightarrow{p} (\mathop{\mathrm{vec}}\nolimits(𝑸 _ {XX}), \sigma^{2})$ in $ℝ^{k^{2}+1}$. Extending $(𝑨, v) \mapsto 𝑨^{-1}v$ Borel-measurably outside $\mathrm{GL} _ {k}(ℝ) \times ℝ$, continuity at $(𝑸 _ {XX}, \sigma^{2}) \in 𝒮 _ {++}^{k} \times ℝ$ and `Theorem 6.6` yield $\widehat{𝑽} _ {\beta}^{0} \xrightarrow{p} 𝑸 _ {XX}^{-1}\sigma^{2} = 𝑽 _ {\beta}^{0}$ (which equals $\mathop{\mathrm{avar}}\nolimits[\sqrt{n}(\widehat{\beta} - \beta)] = 𝑽 _ {\beta}$ if and only if (7.10) holds, `Result (7.3 covariance simplification)`).

**Note.** The argument just before the theorem applies continuous mapping to the estimated moment matrix and error variance. The target is the homoskedastic formula even when the errors are heteroskedastic. Section 7.3 states condition (7.10) for equality with the sandwich covariance. Section 7.6 Homoskedastic Covariance Matrix Estimation. Source passage: Ch_07/Ch_07.md, lines 432-432; proof lines 424-430; manuscript p. 171.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1850-L1863)
