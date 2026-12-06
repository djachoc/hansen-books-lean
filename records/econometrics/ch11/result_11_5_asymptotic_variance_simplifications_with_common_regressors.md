[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.5 asymptotic variance simplifications with common regressors)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.5 simplifications of asymptotic score covariance), Theorem 11.1, Exercise 11.5, Exercise 11.6, Assumption 7.2

**Regime.** i.i.d. common-regressor system X_j = X under Assumption 7.2, without or with conditional homoskedasticity (11.8); inherited: Assumption 7.2.

**Delivers.** Kronecker-product simplifications Q = I_m otimes E[XX'] (11.13) and V_beta = Sigma otimes (E[XX'])^{-1} (11.14).

**Statement.**
When the regressors are common the matrix $𝑸$ simplifies as

$$
    𝑸=𝑰 _ {m} \otimes 𝔼\left[X X^{\prime}\right] \qquad (11.13)
$$

(See Exercise 11.5).

If both the regressors are common and the errors are conditionally homoskedastic (11.8) then we have the simplification

$$
    𝑽 _ {\beta}=\Sigma \otimes\left(𝔼\left[X X^{\prime}\right]\right)^{-1} \qquad (11.14)
$$

(see Exercise 11.6).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "(See Exercise 11.5)" and "(see Exercise 11.6)".

**Note (addendum).** Mathematical completion (omitted proofs of (11.13) and (11.14)): Assume common regressors $X _ {ji} = X _ {i} \in ℝ^{k}$ under `Assumption 7.2`, so $𝑸 _ {XX} := 𝔼[XX^{\prime}] \gt 0$ is finite and nonsingular. (1) *Proof of (11.13)*: Substituting $\bar{X} = 𝑰 _ {m} \otimes X^{\prime}$ and applying `Theorem A.7` parts 4 and 2 gives $\bar{X}^{\prime}\bar{X} = (𝑰 _ {m} \otimes X)(𝑰 _ {m} \otimes X^{\prime}) = 𝑰 _ {m} \otimes (XX^{\prime})$; taking expectations entrywise yields $𝑸 = 𝔼[𝑰 _ {m} \otimes XX^{\prime}] = 𝑰 _ {m} \otimes 𝔼[XX^{\prime}]$. Note also that even without conditional homoskedasticity (11.8), combining (11.13) and (11.11) via `Theorem A.7` part 7 ($𝑸^{-1} = 𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1}$; Magnus and Neudecker (2019, eq. (2.8))) simplifies the sandwich variance to $𝑽 _ {\beta} = (𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1})𝔼[ee^{\prime} \otimes XX^{\prime}] (𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1})$. (2) *Proof of (11.14)*: When conditional homoskedasticity (11.8) $𝔼[ee^{\prime} \mid X] = \Sigma$ also holds, substituting (11.12) $\Omega = \Sigma \otimes 𝑸 _ {XX}$ into $𝑽 _ {\beta} = 𝑸^{-1}\Omega 𝑸^{-1}$ and applying `Theorem A.7` part 2 twice gives $𝑽 _ {\beta} = (𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1})(\Sigma \otimes 𝑸 _ {XX})(𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1}) = (𝑰 _ {m}\Sigma 𝑰 _ {m}) \otimes (𝑸 _ {XX}^{-1}𝑸 _ {XX}𝑸 _ {XX}^{-1}) = \Sigma \otimes (𝔼[XX^{\prime}])^{-1}$.

**Note.** The book defers the derivations to Exercise 11.5 and Exercise 11.6, and Theorem 11.1 defers its proof to Exercise 11.4; Exercise 11.4, Exercise 11.5, and Exercise 11.6 are marked UNVERIFIED (exercises posed without solutions). Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 363-377; manuscript p. 312.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2014-L2076)
