[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.6 basic properties of matrix inverses)

**Depends on:** Definition (A.4 orthogonal and orthonormal matrices), Definition (A.6 matrix rank nonsingularity and inverse)

**Regime.** Deterministic; nonsingular square matrices A and C (with A + C and A^{-1} + C^{-1} nonsingular where inverted) and k x k orthonormal matrix H.

**Delivers.** Algebraic identities for inverses of transposes, products, sums, and square orthonormal matrices.

**Statement.**
For non-singular $𝑨$ and $𝑪$ some important properties include

$$
    \begin{aligned}
    𝑨 𝑨^{-1} & =𝑨^{-1} 𝑨=𝑰 _ {k} \cr
    \left(𝑨^{-1}\right)^{\prime} & =\left(𝑨^{\prime}\right)^{-1} \cr
    (𝑨 𝑪)^{-1} & =𝑪^{-1} 𝑨^{-1} \cr
    (𝑨+𝑪)^{-1} & =𝑨^{-1}\left(𝑨^{-1}+𝑪^{-1}\right)^{-1} 𝑪^{-1} \cr
    𝑨^{-1}-(𝑨+𝑪)^{-1} & =𝑨^{-1}\left(𝑨^{-1}+𝑪^{-1}\right)^{-1} 𝑨^{-1} .
    \end{aligned}
$$

If a $k \times k$ matrix $𝑯$ is orthonormal (so that $𝑯^{\prime} 𝑯=𝑰 _ {k}$ ) then $𝑯$ is nonsingular and $𝑯^{-1}=𝑯^{\prime}$. Furthermore, $𝑯 𝑯^{\prime}=𝑰 _ {k}$ and $𝑯^{\prime-1}=𝑯$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of matrix inverse identities): Assume $k \ge 1$ and nonsingular $𝑨, 𝑪 \in ℝ^{k \times k}$, and in the fourth and fifth lines additionally assume $𝑨 + 𝑪$ is nonsingular (essential: for $𝑨 = 𝑰 _ {k}$ and $𝑪 = -𝑰 _ {k}$, both $𝑨$ and $𝑪$ are nonsingular, yet $𝑨 + 𝑪 = 𝟎$ and $𝑨^{-1} + 𝑪^{-1} = 𝟎$ are singular). *Proof* (by uniqueness of two-sided inverses in `Definition (A.6 matrix rank nonsingularity and inverse)`): (1) $𝑨𝑨^{-1} = 𝑨^{-1}𝑨 = 𝑰 _ {k}$ holds by definition. (2) Applying $(𝑿𝒀)^{\prime} = 𝒀^{\prime}𝑿^{\prime}$ (`Definition (A.4 matrix multiplication)`) to $𝑨𝑨^{-1} = 𝑰 _ {k}$ and $𝑨^{-1}𝑨 = 𝑰 _ {k}$ gives $(𝑨^{-1})^{\prime}𝑨^{\prime} = 𝑰 _ {k}$ and $𝑨^{\prime}(𝑨^{-1})^{\prime} = 𝑰 _ {k}$, so $(𝑨^{\prime})^{-1} = (𝑨^{-1})^{\prime}$. (3) $(𝑨𝑪)(𝑪^{-1}𝑨^{-1}) = 𝑨(𝑪𝑪^{-1})𝑨^{-1} = 𝑨𝑨^{-1} = 𝑰 _ {k}$ and $(𝑪^{-1}𝑨^{-1})(𝑨𝑪) = 𝑰 _ {k}$, so $(𝑨𝑪)^{-1} = 𝑪^{-1}𝑨^{-1}$. (4) Factor $𝑨 + 𝑪 = 𝑪(𝑨^{-1} + 𝑪^{-1})𝑨$: since $𝑨$ and $𝑪$ are nonsingular, $𝑨 + 𝑪$ is nonsingular if and only if $𝑨^{-1} + 𝑪^{-1}$ is nonsingular, in which case iterating (3) yields $(𝑨 + 𝑪)^{-1} = 𝑨^{-1}(𝑨^{-1} + 𝑪^{-1})^{-1}𝑪^{-1}$ (and symmetrically $𝑪^{-1}(𝑨^{-1} + 𝑪^{-1})^{-1}𝑨^{-1}$ from $𝑨 + 𝑪 = 𝑨(𝑨^{-1} + 𝑪^{-1})𝑪$; Searle / Hua identity). (5) Using (4), $𝑨^{-1} - (𝑨 + 𝑪)^{-1} = 𝑨^{-1}(𝑨^{-1} + 𝑪^{-1})^{-1}[(𝑨^{-1} + 𝑪^{-1}) - 𝑪^{-1}] = 𝑨^{-1}(𝑨^{-1} + 𝑪^{-1})^{-1}𝑨^{-1}$. (6) If $𝑯 \in ℝ^{k \times k}$ satisfies $𝑯^{\prime}𝑯 = 𝑰 _ {k}$, then $𝑯𝒄 = 𝟎 \implies 𝒄 = 𝑯^{\prime}𝑯𝒄 = 𝟎$, so $\mathop{\mathrm{rank}}\nolimits(𝑯) = k$ and $𝑯^{-1}$ exists; right-multiplying $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ by $𝑯^{-1}$ gives $𝑯^{\prime} = 𝑯^{-1}$, whence $𝑯𝑯^{\prime} = 𝑯𝑯^{-1} = 𝑰 _ {k}$ and $(𝑯^{\prime})^{-1} = (𝑯^{-1})^{-1} = 𝑯$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 277-289; manuscript p. 962.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L135-L152). Also: [`result_A_6_add_inv_identities_iff`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L89-L106)
