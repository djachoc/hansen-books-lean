[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.23 Frobenius norm of an outer product)

**Depends on:** Result (A.5 trace of a matrix product), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm), Definition (A.23 Frobenius norm)

**Regime.** Deterministic; m x 1 real vectors a and b.

**Delivers.** Outer-product Frobenius norm identities &#124;&#124;ab'&#124;&#124;\_F = &#124;&#124;a&#124;&#124; &#124;&#124;b&#124;&#124; and &#124;&#124;aa'&#124;&#124;\_F = &#124;&#124;a&#124;&#124;^2 in (A.17).

**Statement.**
A useful calculation is for any $m \times 1$ vectors $𝒂$ and $𝒃$, using (A.1),

$$
    \left\Vert 𝒂 𝒃^{\prime}\right\Vert _ {F}=\mathop{\mathrm{tr}}\nolimits\left(𝒃 𝒂^{\prime} 𝒂 𝒃^{\prime}\right)^{1 / 2}=\left(𝒃^{\prime} 𝒃 𝒂^{\prime} 𝒂\right)^{1 / 2}=\Vert 𝒂\Vert\Vert 𝒃\Vert
$$

and in particular

$$
    \left\Vert 𝒂 𝒂^{\prime}\right\Vert _ {F}=\Vert 𝒂\Vert^{2} . \qquad (\text{A.17})
$$

**Referenced equations:**

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩)=\mathop{\mathrm{tr}}\nolimits(𝑩 𝑨) . \qquad (\text{A.1})
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (rectangular extension and complete verification): Although stated for $m \times 1$ vectors $𝒂$ and $𝒃$, the identity $\Vert{𝒂𝒃}^{\prime}\Vert _ {F} = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ holds for arbitrary dimensions $𝒂 \in ℝ^{m}$ and $𝒃 \in ℝ^{k}$ ($m, k \ge 1$, so $𝒂𝒃^{\prime} \in ℝ^{m \times k}$). *Proof*: By `Definition (A.23 Frobenius norm)` and $(𝑿𝒀)^{\prime} = 𝒀^{\prime}𝑿^{\prime}$, $\Vert{𝒂𝒃}^{\prime}\Vert _ {F}^{2} = \mathop{\mathrm{tr}}\nolimits((𝒂𝒃^{\prime})^{\prime}(𝒂𝒃^{\prime})) = \mathop{\mathrm{tr}}\nolimits(𝒃𝒂^{\prime}𝒂𝒃^{\prime})$; applying `Result (A.5 trace of a matrix product)` to $𝒃𝒂^{\prime}𝒂 \in ℝ^{k \times 1}$ and $𝒃^{\prime} \in ℝ^{1 \times k}$ (whose ${1 \times 1}$ product equals its trace) gives $\mathop{\mathrm{tr}}\nolimits((𝒃𝒂^{\prime}𝒂)𝒃^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝒃^{\prime}𝒃𝒂^{\prime}𝒂) = (𝒃^{\prime}𝒃)(𝒂^{\prime}𝒂) = \Vert 𝒂\Vert^{2}\Vert 𝒃\Vert^{2}$ (equivalently, $\sum _ {i=1}^{m}\sum _ {j=1}^{k}(a _ {i}b _ {j})^{2} = (\sum _ {i=1}^{m} a _ {i}^{2})(\sum _ {j=1}^{k} b _ {j}^{2}){}$), and taking non-negative square roots yields $\Vert{𝒂𝒃}^{\prime}\Vert _ {F} = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ and (A.17) at $𝒃 = 𝒂$.

**Note.** The single-sentence statement writes out the intermediate trace steps $\mathop{\mathrm{tr}}\nolimits(𝒃𝒂^{\prime}𝒂𝒃^{\prime})^{1/2}=(𝒃^{\prime}𝒃𝒂^{\prime}𝒂)^{1/2}=\Vert 𝒂\Vert\Vert 𝒃\Vert$ directly using (A.1). Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1120-1130; manuscript p. 977.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3301-L3308)
