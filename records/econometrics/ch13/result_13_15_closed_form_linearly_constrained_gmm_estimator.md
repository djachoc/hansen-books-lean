[Econometrics: records](../README.md) / [`ch13`](README.md)

### Result (13.15 closed-form linearly constrained GMM estimator)

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Theorem 13.1, Exercise 13.6

**Regime.** Deterministic linear IV GMM criterion minimization subject to full-rank linear constraints R' beta = c with fixed positive definite weight matrix W and invertible weighted cross-products. No moment condition.

**Delivers.** Closed-form linearly constrained GMM estimator (13.16) as a linear adjustment of the unconstrained GMM estimator.

**Statement.**
Suppose the weight matrix $𝑾$ is fixed. Using the methods of Chapter 8 it is straightforward to derive that the constrained GMM estimator is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

**Proof.** Not proved in source. The book says: "(For details, see Exercise 13.6.)"

**Note (addendum).** Mathematical completion (omitted derivation and global-optimality proof): Assume $𝒀 \in ℝ^{n}$, $𝑿 \in ℝ^{n \times k}$, $𝒁 \in ℝ^{n \times \ell}$, symmetric $𝑾 \in ℝ^{\ell \times \ell}$ such that $𝑴 := 𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿 \gt 0$ (e.g., $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$), and $𝑹 \in ℝ^{k \times q}$ ($1 \le q \le k$) with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, so $𝑹^{\prime}𝑴^{-1}𝑹 \gt 0$ is invertible (`Theorem A.4`). By the orthogonal decomposition established in `Theorem 13.1`, $J(\beta) = J(\widehat{\beta} _ {\mathrm{gmm}}) + n^{-1}(\beta - \widehat{\beta} _ {\mathrm{gmm}})^{\prime}𝑴(\beta - \widehat{\beta} _ {\mathrm{gmm}})$ for all $\beta \in ℝ^{k}$, where $J(\widehat{\beta} _ {\mathrm{gmm}})$ is independent of $\beta$. Forming the Lagrangian $ℒ(\beta, \lambda) = \frac{1}{2}(\beta - \widehat{\beta} _ {\mathrm{gmm}})^{\prime}𝑴(\beta - \widehat{\beta} _ {\mathrm{gmm}}) + \lambda^{\prime}(𝑹^{\prime}\beta - 𝒄)$ gives $\nabla _ {\beta}ℒ = 𝑴(\beta - \widehat{\beta} _ {\mathrm{gmm}}) + 𝑹\lambda = 0 \iff \beta = \widehat{\beta} _ {\mathrm{gmm}} - 𝑴^{-1}𝑹\lambda$; premultiplying by $𝑹^{\prime}$ and imposing $𝑹^{\prime}\beta = 𝒄$ yields $(𝑹^{\prime}𝑴^{-1}𝑹)\widehat{\lambda} = 𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - 𝒄$, whence $\widehat{\lambda} = (𝑹^{\prime}𝑴^{-1}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - 𝒄)$ and substituting $\widehat{\lambda}$ produces $\widehat{\beta} _ {\mathrm{cgmm}}$ in (13.16). To verify *strict global optimality* on $B _ {𝑹, 𝒄} := \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$ directly without second-order calculus: for every $\beta \in B _ {𝑹, 𝒄}$, $𝑹^{\prime}(\beta - \widehat{\beta} _ {\mathrm{cgmm}}) = 𝒄 - 𝒄 = 0$ implies $(\beta - \widehat{\beta} _ {\mathrm{cgmm}})^{\prime}𝑴(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}}) = -(\beta - \widehat{\beta} _ {\mathrm{cgmm}})^{\prime}𝑹\widehat{\lambda} = 0$, so $J(\beta) = J(\widehat{\beta} _ {\mathrm{cgmm}}) + n^{-1}(\beta - \widehat{\beta} _ {\mathrm{cgmm}})^{\prime}𝑴(\beta - \widehat{\beta} _ {\mathrm{cgmm}}) \gt J(\widehat{\beta} _ {\mathrm{cgmm}})$ for all $\beta \in B _ {𝑹, 𝒄} \setminus \lbrace\widehat{\beta} _ {\mathrm{cgmm}}\rbrace$.

**Note.** The book defers the derivation to Exercise 13.6, which is marked UNVERIFIED (an exercise posed without a solution). Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 403-407; manuscript p. 424.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L2183-L2303)
