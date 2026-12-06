[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.6 Woodbury matrix identity)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse)

**Regime.** Deterministic; nonsingular matrix A and conformable matrices B, C, D such that A + BCD and C + CDA^{-1}BC are nonsingular.

**Delivers.** Woodbury matrix identity for (A + BCD)^{-1}.

**Statement.**
Another useful result for non-singular $𝑨$ is known as the **Woodbury matrix identity**

$$
    (𝑨+𝑩 𝑪 𝑫)^{-1}=𝑨^{-1}-𝑨^{-1} 𝑩 𝑪\left(𝑪+𝑪 𝑫 𝑨^{-1} 𝑩 𝑪\right)^{-1} 𝑪 𝑫 𝑨^{-1} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact invertibility hypotheses and omitted proof of Woodbury identity): Let $𝑨 \in ℝ^{k \times k}$ be nonsingular, $𝑩 \in ℝ^{k \times m}$, $𝑪 \in ℝ^{m \times m}$, and $𝑫 \in ℝ^{m \times k}$ ($k, m \ge 1$; Horn and Johnson (2012, Section 0.7.4)). Because $𝑴 := 𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪 = 𝑪(𝑰 _ {m} + 𝑫𝑨^{-1}𝑩𝑪)$, nonsingularity of the printed middle factor $𝑴$ requires **both** $𝑪$ and $𝑰 _ {m} + 𝑫𝑨^{-1}𝑩𝑪$ (equivalently $𝑪^{-1} + 𝑫𝑨^{-1}𝑩$, since $𝑴 = 𝑪(𝑪^{-1} + 𝑫𝑨^{-1}𝑩)𝑪$) to be nonsingular (if $𝑪 = 𝟎 _ {m \times m}$, $𝑨 + 𝑩𝑪𝑫 = 𝑨$ is invertible while $𝑴 = 𝟎$ is singular; if $k = m = 1, A = 1, B = 1, C = -1, D = 1$, then $C^{-1} + D A^{-1}B = 0$ and $A + B C D = 0$ is singular). Conversely, once $𝑨$ and $𝑴$ are nonsingular, $𝑨 + 𝑩𝑪𝑫$ is automatically nonsingular and equals $𝑹^{-1}$ where $𝑹 := 𝑨^{-1} - 𝑨^{-1}𝑩𝑪𝑴^{-1}𝑪𝑫𝑨^{-1}$. *Proof*: Direct multiplication using $𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪 = 𝑴$ gives $(𝑨 + 𝑩𝑪𝑫)𝑹$ ${} = 𝑰 _ {k} + 𝑩𝑪𝑫𝑨^{-1} - 𝑩𝑪𝑴^{-1}𝑪𝑫𝑨^{-1} - 𝑩𝑪𝑫𝑨^{-1}𝑩𝑪𝑴^{-1}𝑪𝑫𝑨^{-1}$ ${} = 𝑰 _ {k} + 𝑩𝑪𝑫𝑨^{-1} - 𝑩(𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪)𝑴^{-1}𝑪𝑫𝑨^{-1}$ ${} = 𝑰 _ {k} + 𝑩𝑪𝑫𝑨^{-1} - 𝑩𝑪𝑫𝑨^{-1}$ ${} = 𝑰 _ {k}$, and symmetrically $𝑹(𝑨 + 𝑩𝑪𝑫) = 𝑰 _ {k} + 𝑨^{-1}𝑩𝑪𝑫 - 𝑨^{-1}𝑩𝑪𝑴^{-1}(𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪)𝑫 = 𝑰 _ {k}$. Cancelling $𝑪$ via $𝑪𝑴^{-1}𝑪 = (𝑪^{-1} + 𝑫𝑨^{-1}𝑩)^{-1}$ recovers the standard Sherman–Morrison–Woodbury form $(𝑨 + 𝑩𝑪𝑫)^{-1} = 𝑨^{-1} - 𝑨^{-1}𝑩(𝑪^{-1} + 𝑫𝑨^{-1}𝑩)^{-1}𝑫𝑨^{-1}$, and setting $𝑪 = 𝑰 _ {m}$ gives the push-through form $(𝑨 + 𝑩𝑫)^{-1} = 𝑨^{-1} - 𝑨^{-1}𝑩(𝑰 _ {m} + 𝑫𝑨^{-1}𝑩)^{-1}𝑫𝑨^{-1}$ requiring only $𝑰 _ {m} + 𝑫𝑨^{-1}𝑩$ nonsingular.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 291-295; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L156-L165). Also: [`result_A_6_woodbury_matrix_identity_isUnit`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L167-L189)
