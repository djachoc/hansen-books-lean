[Econometrics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.7

**Depends on:** Definition (3.20 leave-one-out regression estimator), Definition (3.20 leave-one-out prediction and residual), Definition (3.19 leverage value), Theorem 3.2, Definition (3.8 fitted value and residual)

**Regime.** Deterministic least squares with both the full-sample and deleted-sample regressor cross-products invertible.

**Delivers.** Exact coefficient deletion and prediction-error formulas in terms of full-sample estimates and leverage.

**Statement.**
**Theorem 3.7** The leave-one-out estimator and prediction error equal

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (3.43)
$$

and

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

where $h _ {i i}$ are the leverage values as defined in (3.40).

**Referenced equations:**

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

$$
    \begin{aligned}
    \widehat{\beta} _ {(-i)} & =\left(\sum _ {j \neq i} X _ {j} X _ {j}^{\prime}\right)^{-1}\left(\sum _ {j \neq i} X _ {j} Y _ {j}\right) \cr
    & =\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right) \cr
    & =\left(𝑿 _ {(-i)}^{\prime} 𝑿 _ {(-i)}\right)^{-1} 𝑿 _ {(-i)}^{\prime} 𝒀 _ {(-i)} . \qquad (3.42)
    \end{aligned}
$$

**Proof.**
We complete the section with a proof of Theorem 3.7. The leave-one-out estimator (3.42) can be written as

$$
    \widehat{\beta} _ {(-i)}=\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right) . \qquad (3.47)
$$

Multiply (3.47) by $\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)$. We obtain

$$
    \widehat{\beta} _ {(-i)}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right)=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} Y _ {i} .
$$

Rewriting

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}\right)=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i}
$$

which is (3.43). Premultiplying this expression by $X _ {i}^{\prime}$ and using definition (3.40) we obtain

$$
    X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=X _ {i}^{\prime} \widehat{\beta}-X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i}=X _ {i}^{\prime} \widehat{\beta}-h _ {i i} \widetilde{e} _ {i} .
$$

Using the definitions for $\widehat{e} _ {i}$ and $\widetilde{e} _ {i}$ we obtain $\widetilde{e} _ {i}=\widehat{e} _ {i}+h _ {i i} \widetilde{e} _ {i}$. Re-writing we obtain (3.44).

**Note (addendum).** Mathematical completion (delete-1 rank equivalence and step-by-step Sherman–Morrison derivation): Provenance: Sherman and Morrison (1950); `Result (A.6 Sherman-Morrison formula)` and Horn and Johnson (2012, Section 0.7.4). Assume $n \gt k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $𝑿^{\prime}𝑿 \gt 0$ and $\det(𝑿^{\prime}𝑿) \gt 0$; at $n = k$, $𝑿 _ {(-i)} \in ℝ^{(k-1) \times k}$ has rank $\le k - 1 \lt k$ and $h _ {i i} = 1$). (1) *Exact delete-1 rank equivalence*: Factoring $𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)} = 𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime} = (𝑿^{\prime}𝑿)(𝑰 _ {k} - (𝑿^{\prime}𝑿)^{-1}X _ {i}X _ {i}^{\prime})$ and applying items 3 and 7 of `Theorem A.1` (Sylvester's determinant identity $\det(𝑰 _ {k} + 𝒖𝒗^{\prime}) = 1 + 𝒗^{\prime}𝒖$; Horn and Johnson (2012, Section 0.8.5)) gives $\det(𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)}) = \det(𝑿^{\prime}𝑿)\det(𝑰 _ {k} - (𝑿^{\prime}𝑿)^{-1}X _ {i}X _ {i}^{\prime}) = \det(𝑿^{\prime}𝑿)(1 - X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i}) = \det(𝑿^{\prime}𝑿)(1 - h _ {ii})$. Since $\det(𝑿^{\prime}𝑿) \gt 0$ and $0 \le h _ {ii} \le 1$ (`Theorem 3.6`), item 9 of `Theorem A.1` yields $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k \iff \det(𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)}) \ne 0 \iff 1 - h _ {ii} \gt 0$ (dropping $1 - h _ {ii} \gt 0$ falsifies the theorem: if column ${1}$ of $𝑿$ is $s _ {i}$, then $h _ {i i} = 1$, $𝑿 _ {(-i)}$ has a zero first column so $\widehat{\beta} _ {(-i)}$ is non-unique, and $(1 - h _ {i i})^{-1}$ divides by zero). (2) *Explicit Sherman–Morrison derivation*: Under $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $1 - h _ {ii} \gt 0$, `Result (A.6 Sherman-Morrison formula)` (display (A.2) with $𝑨 = 𝑿^{\prime}𝑿$ and $𝒃 = X _ {i}$, so $1 - 𝒃^{\prime}𝑨^{-1}𝒃 = 1 - h _ {ii} \gt 0$) gives $(𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)})^{-1} = (𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime})^{-1} = (𝑿^{\prime}𝑿)^{-1} + (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}$. Post-multiplying by $𝑿 _ {(-i)}^{\prime}𝒀 _ {(-i)} = 𝑿^{\prime}𝒀 - X _ {i}Y _ {i}$ and substituting $(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = \widehat{\beta}$ and $X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} = h _ {ii}$ yields $\widehat{\beta} _ {(-i)}$ ${} = \widehat{\beta} - (𝑿^{\prime}𝑿)^{-1}X _ {i}Y _ {i} + (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}(X _ {i}^{\prime}\widehat{\beta} - h _ {ii}Y _ {i})$ ${} = \widehat{\beta} - (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}[(1 - h _ {ii})Y _ {i} - X _ {i}^{\prime}\widehat{\beta} + h _ {ii}Y _ {i}]$ ${} = \widehat{\beta} - (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta})$ ${} = \widehat{\beta} - (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}\widehat{e} _ {i}$. Consequently, $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {(-i)} = (Y _ {i} - X _ {i}^{\prime}\widehat{\beta}) + (1 - h _ {ii})^{-1}(X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i})\widehat{e} _ {i} = \widehat{e} _ {i} + h _ {ii}(1 - h _ {ii})^{-1}\widehat{e} _ {i} = (1 - h _ {ii})^{-1}\widehat{e} _ {i}$, proving (3.44), and substituting $(1 - h _ {ii})^{-1}\widehat{e} _ {i} = \widetilde{e} _ {i}$ into the formula for $\widehat{\beta} _ {(-i)}$ proves (3.43). (In the printed proof's closing step, subtracting both sides of $X _ {i}^{\prime}\widehat{\beta} _ {(-i)} = X _ {i}^{\prime}\widehat{\beta} - h _ {ii}\widetilde{e} _ {i}$ from $Y _ {i}$ gives $\widetilde{e} _ {i} = \widehat{e} _ {i} + h _ {ii}\widetilde{e} _ {i}$, i.e., $(1 - h _ {ii})\widetilde{e} _ {i} = \widehat{e} _ {i}$, which divides by $1 - h _ {ii} \gt 0$.)

**Note.** The end of Section 3.20 rewrites the deleted-sample normal equations, premultiplies by the omitted regressor and solves for its prediction error. Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1107-1119; proof lines 1148-1172; manuscript p. 83.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Sherman, Jack and Winifred J. Morrison (1950): “Adjustment of an inverse matrix corresponding to a change in one element of a given matrix,” *The Annals of Mathematical Statistics*, 21, 124-127. · [DOI 10.1214/aoms/1177729893](https://doi.org/10.1214/aoms/1177729893)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1450-L1489). Also: [`theorem_3_7_looCoef_eq_olsCoef_deleted`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1491-L1509), [`theorem_3_7_posDef_deleted_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1511-L1561)
