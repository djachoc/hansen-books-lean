[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.6 Sherman-Morrison formula)

**Depends on:** Result (A.6 Woodbury matrix identity)

**Regime.** Deterministic; nonsingular k x k matrix A and k x 1 vector b such that 1 + b'A^{-1}b != 0 (or 1 - b'A^{-1}b != 0).

**Delivers.** Rank-one update inverse formulas for (A + bb')^{-1} and (A - bb')^{-1} in (A.2).

**Statement.**
In particular, for $𝑪=1, 𝑩=𝒃$, and $𝑫=𝒃^{\prime}$ for vector $𝒃$, we find the **Sherman–Morrison formula**

$$
    \left(𝑨+𝒃 𝒃^{\prime}\right)^{-1}=𝑨^{-1}-\left(1+𝒃^{\prime} 𝑨^{-1} 𝒃\right)^{-1} 𝑨^{-1} 𝒃 𝒃^{\prime} 𝑨^{-1}
$$

and similarly using $𝑪=-1$

$$
    \left(𝑨-𝒃 𝒃^{\prime}\right)^{-1}=𝑨^{-1}+\left(1-𝒃^{\prime} 𝑨^{-1} 𝒃\right)^{-1} 𝑨^{-1} 𝒃 𝒃^{\prime} 𝑨^{-1} . \qquad (\text{A.2})
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact scalar-denominator hypotheses and omitted derivation): Assume $k \ge 1$, nonsingular $𝑨 \in ℝ^{k \times k}$, and $𝒃 \in ℝ^{k}$ (Horn and Johnson (2012, Section 0.7.4)). The first formula requires $1 + 𝒃^{\prime}𝑨^{-1}𝒃 \ne 0$ (automatic when $𝑨 \gt 0$, since $𝑨^{-1} \gt 0$ implies $𝒃^{\prime}𝑨^{-1}𝒃 \ge 0$, whereas $k = 1, A = -1, b = 1$ gives $1 + b^{\prime}A^{-1}b = 0$ and singular $A + bb^{\prime} = 0$), and (A.2) requires $1 - 𝒃^{\prime}𝑨^{-1}𝒃 \ne 0$ (which can fail even when $𝑨 \gt 0$: for $𝑨 = 𝑰 _ {k}$ and $𝒃 = 𝒆 _ {1}$, $1 - 𝒃^{\prime}𝑨^{-1}𝒃 = 0$ and $𝑰 _ {k} - 𝒆 _ {1}𝒆 _ {1}^{\prime}$ is singular). *Proof*: Apply `Result (A.6 Woodbury matrix identity)` with $m = 1$, $𝑩 = 𝒃 \in ℝ^{k \times 1}$, $𝑫 = 𝒃^{\prime} \in ℝ^{1 \times k}$, and ${1 \times 1}$ nonsingular $𝑪 = [1]$ (resp. $𝑪 = [-1]$): for $𝑪 = [1]$, $𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪 = 1 + 𝒃^{\prime}𝑨^{-1}𝒃 \ne 0$ is a scalar that commutes past $𝑨^{-1}𝒃$, giving $(𝑨 + 𝒃𝒃^{\prime})^{-1} = 𝑨^{-1} - (1 + 𝒃^{\prime}𝑨^{-1}𝒃)^{-1}𝑨^{-1}𝒃𝒃^{\prime}𝑨^{-1}$; for $𝑪 = [-1]$, $𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪 = -(1 - 𝒃^{\prime}𝑨^{-1}𝒃) \ne 0$ and $(-1)[-(1 - 𝒃^{\prime}𝑨^{-1}𝒃)]^{-1}(-1) = -(1 - 𝒃^{\prime}𝑨^{-1}𝒃)^{-1}$, flipping the outer minus sign to $+$ in (A.2). More generally, for $𝒖, 𝒗 \in ℝ^{k}$ with $1 + 𝒗^{\prime}𝑨^{-1}𝒖 \ne 0$, $(𝑨 + 𝒖𝒗^{\prime})^{-1} = 𝑨^{-1} - (1 + 𝒗^{\prime}𝑨^{-1}𝒖)^{-1}𝑨^{-1}𝒖𝒗^{\prime}𝑨^{-1}$.

**Note.** Obtained directly by specializing Result (A.6 Woodbury matrix identity) to $C=1$ (or $C=-1$), $𝑩=𝒃$, and $𝑫=𝒃^{\prime}$. Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 297-307; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L309-L320)
