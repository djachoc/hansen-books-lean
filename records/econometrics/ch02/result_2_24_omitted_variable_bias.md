[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.24 omitted variable bias)

**Depends on:** Definition (2.24 long and short regressions), Theorem 2.9

**Regime.** Nested population linear projections with second moments and invertible regressor moment matrices, inherited: Assumption 2.1.

**Delivers.** Difference between the coefficient vectors in the short and long projections.

**Statement.**
Observe that $\gamma _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2} \neq \beta _ {1}$ unless $\Gamma _ {12}=0$ or $\beta _ {2}=0$. Thus the short and long regressions have different coefficients. They are the same only under one of two conditions. First, if the projection of $X _ {2}$ on $X _ {1}$ yields a set of zero coefficients (they are uncorrelated), or second, if the coefficient on $X _ {2}$ in (2.42) is zero. The difference $\Gamma _ {12} \beta _ {2}$ between $\gamma _ {1}$ and $\beta _ {1}$ is known as **omitted variable bias**. It is the consequence of omission of a relevant correlated variable.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e  \qquad (2.42)\cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

**Proof.**
Typically, $\beta _ {1} \neq \gamma _ {1}$, except in special cases. To see this, we calculate

$$
    \begin{aligned}
    \gamma _ {1} & =\left(𝔼\left[X _ {1} X _ {1}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {1} Y\right] \cr
    & =\left(𝔼\left[X _ {1} X _ {1}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {1}\left(X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e\right)\right] \cr
    & =\beta _ {1}+\left(𝔼\left[X _ {1} X _ {1}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {1} X _ {2}^{\prime}\right] \beta _ {2} \cr
    & =\beta _ {1}+\Gamma _ {12} \beta _ {2}
    \end{aligned}
$$

where $\Gamma _ {12}=𝑸 _ {11}^{-1} 𝑸 _ {12}$ is the coefficient matrix from a projection of $X _ {2}$ on $X _ {1}$ where we use the notation from Section 2.22.

**Note (addendum).** The text says the short and long coefficients are the same “only under one of two conditions”, Γ₁₂ = 0 or β₂ = 0. Those conditions are sufficient, and they are necessary when X₂ is a single variable. When X₂ has several components the product Γ₁₂β₂ can be zero with both factors non-zero (the separate biases cancel), so in general γ₁ = β₁ exactly when Γ₁₂β₂ = 0.

**Note (addendum).** Mathematical completion (matrix dimensions, uncentered orthogonality vs zero covariance, and error-variance inflation): Complementing the addendum that $\gamma _ {1} = \beta _ {1} \iff \Gamma _ {12}\beta _ {2} = 0$, clarify three points under `Assumption 2.1` on $X = (X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + k _ {2}}$: (1) *Matrix orientation*: $\Gamma _ {12} = 𝑸 _ {11}^{-1}𝑸 _ {12} \in ℝ^{k _ {1} \times k _ {2}}$ has $\ell$-th column $𝑸 _ {11}^{-1}𝔼[X _ {1}X _ {2\ell}]$, so the vector linear projection of $X _ {2}$ on $X _ {1}$ is $𝒫[X _ {2} \mid X _ {1}] = \Gamma _ {12}^{\prime}X _ {1}$, and the third line of the proof uses $𝔼[X _ {1}e] = 0$ (the first $k _ {1}$ rows of $𝔼[X e] = 0$). (2) *Uncentered orthogonality vs zero covariance*: The text's parenthetical gloss "(they are uncorrelated)" for $\Gamma _ {12} = 0$ requires $X _ {1}$ to contain a constant! Algebraically, $\Gamma _ {12} = 𝟎 \iff 𝑸 _ {12} = 𝔼[X _ {1}X _ {2}^{\prime}] = 𝟎$ (uncentered orthogonality): if $X _ {1} = (\tilde{X} _ {1}^{\prime}, 1)^{\prime}$ includes a constant, applying `Theorem 2.10` shows the non-intercept slope subvectors satisfy $\tilde{\gamma} _ {1} = \tilde{\beta} _ {1} + \mathop{\mathrm{var}}\nolimits[\tilde{X} _ {1}]^{-1}\mathop{\mathrm{cov}}\nolimits(\tilde{X} _ {1}, X _ {2})\beta _ {2}$, so $\mathop{\mathrm{cov}}\nolimits(\tilde{X} _ {1}, X _ {2}) = 𝟎$ indeed makes $\tilde{\gamma} _ {1} = \tilde{\beta} _ {1}$ (shifting only the intercept by $𝔼[X _ {2}]^{\prime}\beta _ {2}$); if $X _ {1}$ does *not* include a constant, independent $X _ {1}, X _ {2}$ with $𝔼[X _ {1}] = 𝔼[X _ {2}] = 1$ and $\beta _ {2} = 1$ are uncorrelated ($\mathop{\mathrm{cov}}\nolimits(X _ {1}, X _ {2}) = 0$) yet have $𝔼[X _ {1}X _ {2}] = 1 \ne 0$ and $\gamma _ {1} - \beta _ {1} = 𝔼[X _ {1}^{2}]^{-1} \gt 0$. (3) *Induced short-regression error*: Substituting $\gamma _ {1} = \beta _ {1} + \Gamma _ {12}\beta _ {2}$ gives $u = e + (X _ {2} - \Gamma _ {12}^{\prime}X _ {1})^{\prime}\beta _ {2}$, with orthogonal second-moment decomposition $𝔼[u^{2}] = 𝔼[e^{2}] + \beta _ {2}^{\prime}𝑸 _ {22 \cdot 1}\beta _ {2} \ge 𝔼[e^{2}]$.

**Note.** Section 2.24 substitutes the long projection into the short projection formula. Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1447-1447; proof lines 1434-1445; manuscript p. 43.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1238-L1265). Also: [`result_2_24_omitted_variable_bias_iff`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1267-L1280), [`result_2_24_omitted_variable_bias_iff_unique`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1282-L1313)
