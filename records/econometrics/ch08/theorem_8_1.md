[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.1

**Depends on:** Result (8.2 closed-form CLS estimator), Definition (8.2 CLS residuals), Exercise 8.6

**Regime.** Deterministic least squares under the full-rank linear restriction (8.1), with invertible design cross-product. No moment condition.

**Delivers.** Linear identities for the coefficient and residual errors, and symmetry, idempotence and trace of the restricted residual matrix.

**Statement.**
**Theorem 8.1** The CLS estimator satisfies

1. $𝑹^{\prime} \widehat{\beta}-𝒄=𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆$
2. $\widetilde{\beta} _ {\mathrm{cls}}-\beta=\left(\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}-𝑨 𝑿^{\prime}\right) 𝒆$
3. $\widetilde{𝒆}=\left(𝑰-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆$
4. $𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}$ is symmetric and idempotent
5. $\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right)=n-k+q$

where $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$ and $𝑨=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}$.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.6."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.1`): Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $𝑿^{\prime}𝑿 \gt 0$), and $𝑹 \in ℝ^{k \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (so $𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹 \gt 0$). Crucially, while Parts 4–5 are pure matrix identities depending only on $(𝑿, 𝑹)$, Parts 1–3 additionally require the linear decomposition $𝒀 = 𝑿\beta + 𝒆$ at a vector $\beta \in ℝ^{k}$ satisfying $𝑹^{\prime}\beta = 𝒄$ (if $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, Part 1 acquires the nonzero shift $𝒄^{\ast} - 𝒄$). *Proof*: (1) Substituting $\widehat{\beta} - \beta = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒆$ (`Result (4.5 OLS error decomposition)`) and $𝒄 = 𝑹^{\prime}\beta$ gives $𝑹^{\prime}\widehat{\beta} - 𝒄 = 𝑹^{\prime}(\widehat{\beta} - \beta) = 𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒆$. (2) Subtracting $\beta$ from (8.8) and inserting Part 1 yields $\widetilde{\beta} _ {\mathrm{cls}} - \beta = (\widehat{\beta} - \beta) - (𝑿^{\prime}𝑿)^{-1}𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒆 = ((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime} - 𝑨𝑿^{\prime})𝒆$. (3) Using $𝒀 = 𝑿\beta + 𝒆$ and Part 2 gives $\widetilde{𝒆} = 𝒀 - 𝑿\widetilde{\beta} _ {\mathrm{cls}} = 𝒆 - 𝑿(\widetilde{\beta} _ {\mathrm{cls}} - \beta) = (𝑰 _ {n} - 𝑷 + 𝑿𝑨𝑿^{\prime})𝒆$. (4) Put $𝑴 _ {\mathrm{cls}} := 𝑰 _ {n} - 𝑷 + 𝑷 _ {R}$ with $𝑷 _ {R} := 𝑿𝑨𝑿^{\prime}$. Symmetry $𝑴 _ {\mathrm{cls}}^{\prime} = 𝑴 _ {\mathrm{cls}}$ follows from $𝑷^{\prime} = 𝑷$ and $𝑨^{\prime} = 𝑨$. Since $𝑷^{2} = 𝑷$, $𝑷𝑿 = 𝑿$ (hence $(𝑰 _ {n} - 𝑷)𝑷 _ {R} = 𝑷 _ {R}(𝑰 _ {n} - 𝑷) = 0$), and $𝑨(𝑿^{\prime}𝑿)𝑨 = 𝑨$ (hence $𝑷 _ {R}^{2} = 𝑿𝑨(𝑿^{\prime}𝑿)𝑨𝑿^{\prime} = 𝑷 _ {R}$), orthogonal addition of projections gives $𝑴 _ {\mathrm{cls}}^{2} = (𝑰 _ {n} - 𝑷)^{2} + 𝑷 _ {R}^{2} = 𝑴 _ {\mathrm{cls}}$. (5) By linearity and cyclic invariance of trace (`Definition (A.5 trace)`; `Result (A.5 trace of a matrix product)`), $\mathop{\mathrm{tr}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝑿) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {k}) = k$ and $\mathop{\mathrm{tr}}\nolimits(𝑿𝑨𝑿^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑨𝑿^{\prime}𝑿) = \mathop{\mathrm{tr}}\nolimits([𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {q}) = q$, so $\mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{cls}}) = n - k + q$ (which also equals $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {\mathrm{cls}})$ by Magnus and Neudecker (2019, Theorem 1.21)).

**Note.** The book defers the proof to Exercise 8.6, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 200-208; manuscript p. 200.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L421-L527)
