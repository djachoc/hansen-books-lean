[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.5

**Depends on:** Theorem 11.1, Theorem 11.4, Exercise 11.12, Assumption 7.2

**Regime.** i.i.d. observations under Assumption 7.2 and conditional homoskedasticity (11.8); inherited: Assumption 7.2.

**Delivers.** Positive semi-definite matrix inequality V_beta^* <= V_beta establishing asymptotic efficiency of SUR over systems OLS.

**Statement.**
**Theorem 11.5** Under Assumption 7.2 and (11.8)

$$
    𝑽 _ {\beta}^{\ast}=\left(𝔼\left[\bar{X}^{\prime} \Sigma^{-1} \bar{X}\right]\right)^{-1} \leq\left(𝔼\left[\bar{X}^{\prime} \bar{X}\right]\right)^{-1} 𝔼\left[\bar{X}^{\prime} \Sigma \bar{X}\right]\left(𝔼\left[\bar{X}^{\prime} \bar{X}\right]\right)^{-1}=𝑽 _ {\beta}
$$

and thus $\widehat{\beta} _ {\text {sur }}$ is asymptotically more efficient than $\widehat{\beta} _ {\text {ols }}$.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.12."

**Note (addendum).** Mathematical completion (hypotheses, omitted proof, and exact equality condition): The matrix Loewner inequality $𝑽 _ {\beta}^{\ast} \le 𝑽 _ {\beta}$ requires ${\Sigma \gt 0}$, $𝔼\Vert\bar{X}\Vert _ {F}^{2} \lt \infty$, and $𝑸 = 𝔼[\bar{X}^{\prime}\bar{X}] \gt 0$ (which implies $𝑴 _ {\Sigma} := 𝔼[\bar{X}^{\prime}\Sigma^{-1}\bar{X}] \ge \lambda _ {\max}(\Sigma)^{-1}𝑸 \gt 0$), while interpreting $𝑽 _ {\beta}^{\ast}$ and $𝑽 _ {\beta}$ as the asymptotic variances of $\widehat{\beta} _ {\mathrm{sur}}$ and $\widehat{\beta} _ {\mathrm{ols}}$ additionally requires $m$-equation `Assumption 7.2`, $𝔼[e \mid X] = 0$, and conditional homoskedasticity (11.8) (if (11.8) fails, the ordering $𝑽 _ {\beta}^{\ast} \le 𝑽 _ {\beta}$ is no longer guaranteed, so $\widehat{\beta} _ {\mathrm{sur}}$ need not dominate $\widehat{\beta} _ {\mathrm{ols}}$). *Proof* (completing the corrected hint of `Exercise 11.12` and `Result (Matrix Cauchy-Schwarz Inequality B.33)` of Tripathi (1999)): Define the random $m \times \bar{k}$ residual matrix $\boldsymbol{\Xi} := \Sigma^{1/2}\bar{X} - \Sigma^{-1/2}\bar{X}𝑴 _ {\Sigma}^{-1}𝑸$ (corresponding to $V - U(𝔼[U^{\prime}U])^{-1}𝔼[U^{\prime}V]$ with $U = \Sigma^{-1/2}\bar{X}$ and $V = \Sigma^{1/2}\bar{X}$). For every $c \in ℝ^{\bar{k}}$, $c^{\prime}𝔼[\boldsymbol{\Xi}^{\prime}\boldsymbol{\Xi}]c = 𝔼[\Vert\boldsymbol{\Xi}c\Vert^{2}] \ge 0$, so $0 \le 𝔼[\boldsymbol{\Xi}^{\prime}\boldsymbol{\Xi}] = 𝔼[\bar{X}^{\prime}\Sigma\bar{X}] - 𝑸𝑴 _ {\Sigma}^{-1}𝑸 - 𝑸𝑴 _ {\Sigma}^{-1}𝑸 + 𝑸𝑴 _ {\Sigma}^{-1}𝑴 _ {\Sigma}𝑴 _ {\Sigma}^{-1}𝑸 = 𝔼[\bar{X}^{\prime}\Sigma\bar{X}] - 𝑸𝑴 _ {\Sigma}^{-1}𝑸$. Pre- and post-multiplying this positive semidefinite matrix by the symmetric matrix $𝑸^{-1}$ preserves positive semidefiniteness and yields $0 \le 𝑸^{-1}𝔼[\bar{X}^{\prime}\Sigma\bar{X}]𝑸^{-1} - 𝑴 _ {\Sigma}^{-1} = 𝑽 _ {\beta} - 𝑽 _ {\beta}^{\ast}$, with equality $𝑽 _ {\beta}^{\ast} = 𝑽 _ {\beta}$ if and only if $\boldsymbol{\Xi} = 0$ $ℙ$-a.s., i.e., $\Sigma\bar{X} = \bar{X}𝑴 _ {\Sigma}^{-1}𝑸$ $ℙ$-a.s. (the population Zyskind (1967, Theorem 1) subspace-invariance condition).

**Note.** The book defers the proof to Exercise 11.12, while Theorem 11.1 and Theorem 11.4 defer their proofs to Exercise 11.4 and Exercise 11.11; Exercise 11.4, Exercise 11.11, and Exercise 11.12 are marked UNVERIFIED (exercises posed without solutions). Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 522-528; manuscript p. 314.

**Note (references).** (1) Tripathi, Gautam (1999): “A matrix extension of the Cauchy-Schwarz inequality,” *Economics Letters*, 63, 1-3. · [DOI 10.1016/s0165-1765(99)00014-2](https://doi.org/10.1016/s0165-1765%2899%2900014-2) (2) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L3814-L3958). Also: [`theorem_11_5_of_posDef`](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4064-L4076), [`theorem_11_5_quad_eq`](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4078-L4189), [`theorem_11_5_eq_iff`](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4191-L4271)
