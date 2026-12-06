[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.15 change-of-variables invariance of generalized determinant extrema)

**Depends on:** Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Theorem A.4, Result (A.15 generalized extrema of quadratic forms)

**Regime.** Deterministic; k x k real symmetric positive definite matrices A > 0, B > 0, and C > 0.

**Delivers.** Invariance of max_X and min_X of det(X'CACX)/det(X'CBCX) under congruent rescaling by C > 0.

**Statement.**
By change-of-variables we can re-express one eigenvalue problem in terms of another. For example, let $𝑨\gt0, 𝑩\gt0$, and $𝑪\gt0$. Then

$$
    \max _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑪 𝑨 𝑪 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑪 𝑩 𝑪 𝑿\right)}=\max _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑩 𝑿\right)}
$$

and

$$
    \min _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑪 𝑨 𝑪 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑪 𝑩 𝑪 𝑿\right)}=\min _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑩 𝑿\right)} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact rank/invertibility hypotheses and omitted proof): Assume $1 \le \ell \le k$, symmetric $𝑨 \gt 0$ (or $𝑨 \ge 0$) and $𝑩 \gt 0$ in $ℝ^{k \times k}$, symmetric $𝑪 \gt 0$ in $ℝ^{k \times k}$, and optimize over $𝑿 \in ℝ^{k \times \ell}$ of full column rank $\ell$ (so $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑩𝑿) \gt 0$ and $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪𝑩𝑪𝑿) \gt 0$; nonsingularity of $𝑪$ is essential, as $𝑪 = 𝟎$ leaves ${0}/0$ undefined). *Proof*: Since $𝑪 \gt 0$, $𝑪 = 𝑪^{\prime}$ is symmetric and nonsingular (`Theorem A.4` item 2), so $𝑿^{\prime}𝑪𝑨𝑪𝑿 = (𝑪𝑿)^{\prime}𝑨(𝑪𝑿)$ and $𝑿^{\prime}𝑪𝑩𝑪𝑿 = (𝑪𝑿)^{\prime}𝑩(𝑪𝑿)$. Because $𝑿 \mapsto 𝒀 := 𝑪𝑿$ is a bijection of $\lbrace 𝑿 \in ℝ^{k \times \ell} : \mathop{\mathrm{rank}}\nolimits(𝑿) = \ell\rbrace$ onto itself with inverse $𝒀 \mapsto 𝑪^{-1}𝒀$, the image sets of objective values $\lbrace\frac{\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪𝑨𝑪𝑿)}{\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪𝑩𝑪𝑿)} : \mathop{\mathrm{rank}}\nolimits(𝑿) = \ell\rbrace$ and $\lbrace\frac{\mathop{\mathrm{det}}\nolimits(𝒀^{\prime}𝑨𝒀)}{\mathop{\mathrm{det}}\nolimits(𝒀^{\prime}𝑩𝒀)} : \mathop{\mathrm{rank}}\nolimits(𝒀) = \ell\rbrace$ are identical, forcing equality of both their maxima ($\prod _ {i=1}^{\ell} \mu _ {i}$) and their minima ($\prod _ {i=1}^{\ell} \mu _ {k-i+1}$), with optimizers related by $𝑿 _ {\ast} = 𝑪^{-1}𝒀 _ {\ast}$ (more generally, for any nonsingular not-necessarily-symmetric $𝑪$, the same bijection proves invariance of $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪^{\prime}𝑨𝑪𝑿)/\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪^{\prime}𝑩𝑪𝑿){}$).

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 722-732; manuscript p. 970.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3121-L3169)
