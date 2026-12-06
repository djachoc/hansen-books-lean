[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.2

**Depends on:** Theorem 13.1, Definition (13.6 one-step GMM estimator)

**Regime.** Deterministic algebraic specialization of linear GMM with invertible instrument cross-product matrix Z'Z (for 2SLS) or invertible square cross-product matrix Z'X when k = l. No moment condition.

**Delivers.** Equality of the linear GMM estimator with 2SLS when W = (Z'Z)^{-1} and with the IV estimator when k = l.

**Statement.**
**Theorem 13.2** If $𝑾=\left(𝒁^{\prime} 𝒁\right)^{-1}$ then $\widehat{\beta} _ {\mathrm{gmm}}=\widehat{\beta} _ {2 \mathrm{sls}}$. Furthermore, if $k=\ell$ then $\widehat{\beta} _ {\mathrm{gmm}}=\widehat{\beta} _ {\mathrm{iv}}$.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right) . \qquad (13.6)
$$

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \widehat{\Gamma}\right)^{-1}\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒀 _ {1}\right) \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} . \qquad (12.29)
    \end{aligned}
$$

**Proof.**
The formula (13.6) applies for the over-identified $(\ell\gt k)$ and the just-identified $(\ell=k)$ case. When the model is just-identified then $𝑿^{\prime} 𝒁$ is $k \times k$ so expression (13.6) simplifies to

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝒁^{\prime} 𝑿\right)^{-1} 𝑾^{-1}\left(𝑿^{\prime} 𝒁\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right)=\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒀\right)=\widehat{\beta} _ {\mathrm{iv}}
$$

the IV estimator.

The GMM estimator (13.6) resembles the 2SLS estimator (12.29). In fact they are equal when $𝑾=$ $\left(𝒁^{\prime} 𝒁\right)^{-1}$. This means that the 2SLS estimator is a one-step GMM estimator for the linear model.

**Note (addendum).** Mathematical completion: Each algebraic identity requires its own finite-sample nonsingularity hypotheses: (1) *2SLS specialization*: For $𝑾 = (𝒁^{\prime}𝒁)^{-1}$, well-posedness requires $\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$ ($n \ge \ell$, so $𝒁^{\prime}𝒁 \gt 0$ and $(𝒁^{\prime}𝒁)^{-1} \gt 0$ by `Theorem A.4`) and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ ($\ell \ge k$, so $𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿 \gt 0$ is invertible); substituting $𝑾 = (𝒁^{\prime}𝒁)^{-1}$ into (13.6) with $𝒀 = 𝒀 _ {1}$ directly yields (12.29). (2) *Just-identified IV specialization (*$k = \ell$): Requires both $\det(𝑾) \ne 0$ (satisfied for any $𝑾 \gt 0$, without requiring $𝒁^{\prime}𝒁$ to be inverted explicitly) and nonsingularity of the square $k \times k$ matrix $𝒁^{\prime}𝑿$ ($\det(𝒁^{\prime}𝑿) \ne 0$, whence $\det(𝑿^{\prime}𝒁) = \det(𝒁^{\prime}𝑿) \ne 0$). Applying reverse-order inversion $(A B C)^{-1} = C^{-1}B^{-1}A^{-1}$ (`Result (A.6 basic properties of matrix inverses)`) to square $k \times k$ factors gives $(𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿)^{-1}𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝒀 = (𝒁^{\prime}𝑿)^{-1}𝑾^{-1}(𝑿^{\prime}𝒁)^{-1}𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝒀 = (𝒁^{\prime}𝑿)^{-1}𝒁^{\prime}𝒀 = \widehat{\beta} _ {\mathrm{iv}}$ (counterexample if $𝑾$ is singular when $k = \ell = 2$: $𝑾 = \mathop{\mathrm{diag}}\nolimits(1, 0)$ makes $\mathop{\mathrm{rank}}\nolimits(𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿) \le 1 \lt 2$, so $\widehat{\beta} _ {\mathrm{gmm}}$ is undefined even when $\det(𝒁^{\prime}𝑿) \ne 0$).

**Note.** Section 13.6 derives the just-identified reduction to IV and the algebraic identity with 2SLS under $𝑾 = (𝒁^{\prime}𝒁)^{-1}$ immediately before the theorem. Section 13.6 GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 182-182; proof lines 172-180; manuscript p. 418.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L528-L561)
