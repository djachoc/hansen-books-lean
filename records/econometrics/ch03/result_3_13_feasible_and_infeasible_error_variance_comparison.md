[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.13 feasible and infeasible error variance comparison)

**Depends on:** Definition (3.13 moment estimator of error variance), Result (3.12 residuals as transformed errors), Definition (3.12 annihilator matrix), Theorem 3.3, Result (3.12 annihilator properties and trace)

**Regime.** Algebra for a realized linear projection sample. The error variance is the second moment of the error.

**Delivers.** The feasible residual variance is bounded above by the infeasible mean squared error computed from the model errors.

**Statement.**
An interesting implication is that

$$
    \widetilde{\sigma}^{2}-\widehat{\sigma}^{2}=n^{-1} 𝒆^{\prime} 𝒆-n^{-1} 𝒆^{\prime} 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑷 𝒆 \geq 0 .
$$

This shows that the feasible estimator $\widehat{\sigma}^{2}$ is numerically smaller than the idealized estimator (3.25).

**Referenced equations:**

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2} . \qquad (3.25)
$$

$$
    𝑴 𝒀=𝒀-𝑷 𝒀=𝒀-𝑿 \widehat{\beta}=\widehat{𝒆} . \qquad (3.23)
$$

$$
    \widehat{𝒆}=𝑴 𝒀=𝑴(𝑿 \beta+𝒆)=𝑴 𝒆 \qquad (3.24)
$$

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆} . \qquad (3.27)
$$

**Proof.**
Recall the expressions $\widehat{𝒆}=𝑴 𝒀=𝑴 𝒆$ from (3.23) and (3.24). Applied to (3.27) we find

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆}=n^{-1} 𝒆^{\prime} 𝑴 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑴 𝒆 \qquad (3.28)
$$

the third equality because $𝑴 𝑴=𝑴$.

The final inequality holds because $𝑷$ is positive semi-definite and $𝒆^{\prime} 𝑷 𝒆$ is a quadratic form.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $𝒀 = 𝑿\beta + 𝒆$ ($𝒆 \in ℝ^{n}$). In (3.28), $\widehat{𝒆}^{\prime}\widehat{𝒆} = (𝑴𝒆)^{\prime}(𝑴𝒆) = 𝒆^{\prime}𝑴^{\prime}𝑴𝒆 = 𝒆^{\prime}𝑴𝒆$ uses both $𝑴^{\prime} = 𝑴$ and $𝑴^{2} = 𝑴$ (`Result (3.12 annihilator properties and trace)`). Using $𝑷 = 𝑰 _ {n} - 𝑴 = 𝑷^{\prime}𝑷$ (`Theorem 3.3`), the exact discrepancy is $\widetilde{\sigma}^{2} - \widehat{\sigma}^{2} = n^{-1}𝒆^{\prime}𝑷𝒆 = n^{-1}\Vert 𝑷𝒆\Vert _ {2}^{2} = n^{-1}(\widehat{\beta} - \beta)^{\prime}(𝑿^{\prime}𝑿)(\widehat{\beta} - \beta) \ge 0$, with equality $\widetilde{\sigma}^{2} = \widehat{\sigma}^{2}$ **if and only if** $𝑷𝒆 = 𝟎 _ {n} \iff 𝑿^{\prime}𝒆 = 𝟎 _ {k} \iff \widehat{\beta} = \beta$. (Variationally, $n\widehat{\sigma}^{2} = \min _ {b \in ℝ^{k}}\Vert 𝒀 - 𝑿b\Vert _ {2}^{2} \le \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} = n\widetilde{\sigma}^{2}$ holds even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$.)

**Note.** The preceding calculation uses symmetry and idempotence of the annihilator. The sentence after the comparison invokes positive semidefiniteness of the projection. Section 3.13 Estimation of Error Variance. Source passage: Ch_03/Ch_03.md, lines 701-705, 708-708; proof lines 693-699, 707-707; manuscript p. 76.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1082-L1103). Also: [`result_3_13_feasible_infeasible_error_variance_eq_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1105-L1133)
