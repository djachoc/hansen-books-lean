[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.4 homoskedastic block covariance)

**Depends on:** Definition (7.3 homoskedastic asymptotic covariance matrix)

**Regime.** Homoskedastic model with partitioned regressors and the inverses in the displayed block formula.

**Delivers.** Cross-block covariance formula from inversion of the partitioned regressor moment matrix.

**Statement.**
Thus when the error is homoskedastic

$$
    \mathop{\mathrm{cov}}\nolimits\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)=-\sigma^{2} 𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1}
$$

which is a matrix generalization of the two-regressor case.

**Referenced equations:**

$$
    𝑸 _ {X X}^{-1}=\left[\begin{array}{ll}
    𝑸 _ {11} & 𝑸 _ {12} \cr
    𝑸 _ {21} & 𝑸 _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{ll}
    𝑸^{11} & 𝑸^{12} \cr
    𝑸^{21} & 𝑸^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    𝑸 _ {11 \cdot 2}^{-1} & -𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1} \cr
    -𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {21} 𝑸 _ {11}^{-1} & 𝑸 _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (2.43)
$$

**Proof.**
We can extend the above analysis to study the covariance between coefficient sub-vectors. For example, partitioning $X^{\prime}=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$ and $\beta^{\prime}=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)$, we can write the general model as

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e
$$

and the coefficient estimates as $\widehat{\beta}^{\prime}=\left(\widehat{\beta} _ {1}^{\prime}, \widehat{\beta} _ {2}^{\prime}\right)$. Make the partitions

$$
    𝑸 _ {X X}=\left[\begin{array}{ll}
    𝑸 _ {11} & 𝑸 _ {12} \cr
    𝑸 _ {21} & 𝑸 _ {22}
    \end{array}\right], \quad \Omega=\left[\begin{array}{ll}
    \Omega _ {11} & \Omega _ {12} \cr
    \Omega _ {21} & \Omega _ {22}
    \end{array}\right] .
$$

From (2.43)

$$
    𝑸 _ {X X}^{-1}=\left[\begin{array}{cc}
    𝑸 _ {11 \cdot 2}^{-1} & -𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1} \cr
    -𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {21} 𝑸 _ {11}^{-1} & 𝑸 _ {22 \cdot 1}^{-1}
    \end{array}\right]
$$

where $𝑸 _ {11 \cdot 2}=𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}$ and $𝑸 _ {22 \cdot 1}=𝑸 _ {22}-𝑸 _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {12}$.

**Note (addendum).** The display writes cov(β̂₁, β̂₂) = −σ² Q₁₁·₂⁻¹ Q₁₂ Q₂₂⁻¹. The right-hand side is the off-diagonal block of the homoskedastic asymptotic covariance matrix V⁰_β = σ² Q_XX⁻¹, so it is the asymptotic covariance of √n(β̂₁ − β₁) and √n(β̂₂ − β₂). It is not the finite-sample covariance of the two estimators; the approximation to that is this expression divided by n.

**Note (addendum).** Mathematical completion: Partition $X = (X _ {1}', X _ {2}')' \in ℝ^{k _ {1}+k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$, $k _ {1} + k _ {2} = k$) under `Assumption 7.2` and condition (7.10) $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$. Because $𝑸 _ {XX} \gt 0$, both principal submatrices satisfy $𝑸 _ {11} \gt 0$ and $𝑸 _ {22} \gt 0$ (Horn and Johnson (2012, Observation 7.1.2)), and the Aitken block congruence $\bigl[\substack{𝑰 _ {k _ {1}}\cr 0}\mkern4mu \substack{-𝑸 _ {12}𝑸 _ {22}^{-1}\cr 𝑰 _ {k _ {2}}}\bigr]𝑸 _ {XX}\bigl[\substack{𝑰 _ {k _ {1}}\cr -𝑸 _ {22}^{-1}𝑸 _ {21}}\mkern4mu \substack{0\cr 𝑰 _ {k _ {2}}}\bigr] = \bigl[\substack{𝑸 _ {11 \cdot 2}\cr 0}\mkern4mu \substack{0\cr 𝑸 _ {22}}\bigr]$ (together with its symmetric counterpart) proves that both Schur complements $𝑸 _ {11 \cdot 2} = 𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} \gt 0$ and $𝑸 _ {22 \cdot 1} = 𝑸 _ {22} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {12} \gt 0$ are invertible (`Theorem A.4`; Horn and Johnson (2012, Theorem 7.7.7)). Inverting the block factorization yields (2.43), and multiplying its $(1, 2)$ block by $\sigma^{2}$ via `Result (7.3 covariance simplification)` gives $[𝑽 _ {\beta}^{0}] _ {12} = -\sigma^{2}𝑸 _ {11 \cdot 2}^{-1}𝑸 _ {12}𝑸 _ {22}^{-1} = -\sigma^{2}𝑸 _ {11}^{-1}𝑸 _ {12}𝑸 _ {22 \cdot 1}^{-1}$.

**Note.** Section 7.4 partitions the model and the moment matrices, then substitutes the off-diagonal block of the inverse. The display concerns asymptotic covariance in the section’s partitioned model. Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 341-347; proof lines 313-340; manuscript p. 170.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1583-L1603). Also: [`result_7_4_homoskedastic_block_covariance_alt`](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1605-L1627)
