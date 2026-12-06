[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.23 spectral norm induced by the Euclidean norm)

**Depends on:** Result (A.15 quadratic form and trace extrema), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm), Definition (A.23 spectral norm), Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms), Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)

**Regime.** Deterministic; m x k real matrix A under the Euclidean vector norm.

**Delivers.** Identification of the Euclidean-induced matrix norm with the spectral norm &#124;&#124;A&#124;&#124;, yielding consistency with the Euclidean vector norm and sub-multiplicativity.

**Statement.**
The matrix norm induced by the Euclidean vector norm is the spectral norm.

It follows that the spectral norm is consistent with the Euclidean norm and is sub-multiplicative.

**Proof.**
Indeed,

$$
    \sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨 𝒙\Vert^{2}=\sup _ {𝒙^{\prime} 𝒙=1} 𝒙^{\prime} 𝑨^{\prime} 𝑨 𝒙=\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)=\Vert 𝑨\Vert^{2} .
$$

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $𝑨 \in ℝ^{m \times k}$ (Horn and Johnson (2012, Example 5.6.6)). Under the Euclidean norms on $ℝ^{k}$ and $ℝ^{m}$, the inducing unit sphere $\lbrace 𝒙 \in ℝ^{k} : \Vert 𝒙\Vert _ {2} = 1\rbrace$ coincides with $\lbrace 𝒙 \in ℝ^{k} : 𝒙^{\prime}𝒙 = 1\rbrace$. Because $u \mapsto u^{2}$ is continuous and strictly increasing on $[0, \infty)$, $(\sup _ {𝒙^{\prime}𝒙=1}\Vert{𝑨𝒙}\Vert _ {2})^{2} = \sup _ {𝒙^{\prime}𝒙=1}\Vert{𝑨𝒙}\Vert _ {2}^{2} = \sup _ {𝒙^{\prime}𝒙=1}𝒙^{\prime}𝑨^{\prime}𝑨𝒙$; since $𝑨^{\prime}𝑨 \in ℝ^{k \times k}$ is real symmetric (`Theorem A.4` item 1), `Result (A.15 quadratic form and trace extrema)` (Horn and Johnson (2012, Theorem 4.2.2)) shows the maximum is attained and equals $\lambda _ {\max}(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert^{2}$ (`Definition (A.23 spectral norm)`), and taking non-negative square roots proves $\sup _ {\Vert 𝒙\Vert _ {2}=1}\Vert{𝑨𝒙}\Vert _ {2} = \Vert 𝑨\Vert$. Combining `Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)`, `Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`, and `Result (A.23 equivalence of spectral and Frobenius norms)` then yields Euclidean consistency $\Vert{𝑨𝒙}\Vert _ {2} \le \Vert 𝑨\Vert\thinspace\Vert 𝒙\Vert _ {2}$ and the sub-multiplicative chain $\Vert{𝑨𝑩}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert \le \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F}$ for all conformable $𝑨 \in ℝ^{m \times k}$ and $𝑩 \in ℝ^{k \times n}$.

**Note.** The single-display derivation ('Indeed, ...') sits between the opening claim and the concluding sentence. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1187-1187, 1194-1194; proof lines 1188-1192; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3395-L3429)
