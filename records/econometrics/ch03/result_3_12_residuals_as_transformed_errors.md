[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.12 residuals as transformed errors)

**Depends on:** Definition (3.12 annihilator matrix), Theorem 3.2, Definition (3.8 fitted value and residual)

**Regime.** Deterministic linear regression with the annihilator for the regressor matrix.

**Delivers.** The annihilator applied to either the response or the model error gives the OLS residual vector.

**Statement.**
While $𝑷$ creates fitted values, $𝑴$ creates least squares residuals:

$$
    𝑴 𝒀=𝒀-𝑷 𝒀=𝒀-𝑿 \widehat{\beta}=\widehat{𝒆} . \qquad (3.23)
$$

**Proof.**
We can also use (3.23) to write an alternative expression for the residual vector. Substituting $𝒀=$ $𝑿 \beta+𝒆$ into $\widehat{𝒆}=𝑴 𝒀$ and using $𝑴 𝑿=𝟎$ we find

$$
    \widehat{𝒆}=𝑴 𝒀=𝑴(𝑿 \beta+𝒆)=𝑴 𝒆 \qquad (3.24)
$$

which is free of dependence on the regression coefficient $\beta$.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$ and $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. Identity (3.24) holds algebraically for **every** decomposition $𝒀 = 𝑿\beta + 𝒆$ ($\beta \in ℝ^{k}$, $𝒆 := 𝒀 - 𝑿\beta \in ℝ^{n}$), expressing exact regression-shift invariance $\widehat{𝒆}(𝒀 + 𝑿\delta) = 𝑴(𝒀 + 𝑿\delta) = 𝑴𝒀 = \widehat{𝒆}(𝒀)$ for all $\delta \in ℝ^{k}$; moreover, since $𝒆 = 𝑴𝒆 + 𝑷𝒆 = \widehat{𝒆} + 𝑿(\widehat{\beta} - \beta)$, one has $\widehat{𝒆} = 𝒆$ if and only if $𝑷𝒆 = 𝟎 _ {n}$ (equivalently $𝑿^{\prime}𝒆 = 𝟎 _ {k}$, i.e., $\widehat{\beta} = \beta$).

**Note.** Section 3.12 substitutes the stacked model and uses the fact that the annihilator kills the design. Section 3.12 Annihilator Matrix. Source passage: Ch_03/Ch_03.md, lines 645-649; proof lines 665-671; manuscript p. 75.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L709-L722). Also: [`result_3_12_residuals_transformed_errors_eq_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L724-L751)
