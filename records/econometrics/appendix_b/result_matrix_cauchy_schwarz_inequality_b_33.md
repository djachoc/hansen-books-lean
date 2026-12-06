[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Matrix Cauchy-Schwarz Inequality B.33)

**Depends on:** none

**Regime.** random vectors X in R^m and Y in R^ell; second moments left implicit

**Delivers.** Loewner-order matrix Cauchy-Schwarz inequality E[YX'] (E[XX'])^- E[XY'] <= E[YY']

**Statement.**
**Matrix Cauchy-Schwarz Inequality**. Tripathi (1999). For any random $X \in ℝ^{m}$ and $Y \in ℝ^{\ell}$,

$$
    𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-} 𝔼\left[X Y^{\prime}\right] \leq 𝔼\left[Y Y^{\prime}\right] . \qquad (\text{B.33})
$$

**Proof.**
**Proof of Matrix Cauchy-Schwarz Inequality (B.33)**. Define $e=Y-𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-} X$. Note that $𝔼\left[e e^{\prime}\right] \geq 0$ is positive semi-definite. We can calculate that

$$
    𝔼\left[e e^{\prime}\right]=𝔼\left[Y Y^{\prime}\right]-\left(𝔼\left[Y X^{\prime}\right]\right)\left(𝔼\left[X X^{\prime}\right]\right)^{-} 𝔼\left[X Y^{\prime}\right] .
$$

Since the left-hand-side is positive semi-definite, so is the right-hand-side. This means

$$
    𝔼\left[Y Y^{\prime}\right] \geq 𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-} 𝔼\left[X Y^{\prime}\right]
$$

as stated.

**Note (addendum).** Mathematical completion (moment hypotheses, nullspace inclusion, and generalized-inverse invariance): Assume $k, \ell \ge 1$ and $X \in ℝ^{k}$, $Y \in ℝ^{\ell}$ are Borel-measurable random vectors with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert Y\Vert^{2} \lt \infty$, so $\boldsymbol{\Sigma} _ {XX} := 𝔼[XX^{\prime}] \in ℝ^{k \times k}$, $\boldsymbol{\Sigma} _ {YX} := 𝔼[YX^{\prime}] = \boldsymbol{\Sigma} _ {XY}^{\prime} \in ℝ^{\ell \times k}$, and $\boldsymbol{\Sigma} _ {YY} := 𝔼[YY^{\prime}] \in ℝ^{\ell \times \ell}$ are finite by `Result (Cauchy-Schwarz Inequality B.32)` (without second moments $𝔼[YY^{\prime}]$ need not exist; cf. Tripathi (1999) and Horn and Johnson (2012, Theorem 7.7.9)). Two algebraic steps omitted in the printed expansion of $𝔼[ee^{\prime}]$ for $e = Y - \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}X$ verify (B.33) for *any* generalized inverse $\boldsymbol{\Sigma} _ {XX}^{-}$ satisfying $\boldsymbol{\Sigma} _ {XX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX} = \boldsymbol{\Sigma} _ {XX}$ (including the Moore–Penrose inverse of `Definition (A.6 Moore-Penrose generalized inverse)`, where `Theorem A.4` part 7 additionally gives $(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime} = \boldsymbol{\Sigma} _ {XX}^{-}$ and $\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX}\boldsymbol{\Sigma} _ {XX}^{-} = \boldsymbol{\Sigma} _ {XX}^{-}$): first, for any $𝒗 \in ℝ^{k}$ with $\boldsymbol{\Sigma} _ {XX}𝒗 = 𝟎$, $𝔼[(𝒗^{\prime}X)^{2}] = 𝒗^{\prime}\boldsymbol{\Sigma} _ {XX}𝒗 = 0$ implies $𝒗^{\prime}X = 0$ $ℙ$-a.s. and hence $\boldsymbol{\Sigma} _ {YX}𝒗 = 𝔼[Y(X^{\prime}𝒗)] = 𝟎$, proving $\ker(\boldsymbol{\Sigma} _ {XX}) \subseteq \ker(\boldsymbol{\Sigma} _ {YX})$. Since $\boldsymbol{\Sigma} _ {XX}(𝑰 _ {k} - \boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX}) = 𝟎$, every column of $𝑰 _ {k} - \boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX}$ lies in $\ker(\boldsymbol{\Sigma} _ {XX}) \subseteq \ker(\boldsymbol{\Sigma} _ {YX})$, so $\boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX} = \boldsymbol{\Sigma} _ {YX}$ (and by transposition $\boldsymbol{\Sigma} _ {XX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {XY}$). Second, expanding $𝔼[ee^{\prime}] = \boldsymbol{\Sigma} _ {YY} - \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XY} - \boldsymbol{\Sigma} _ {YX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY} + \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}(\boldsymbol{\Sigma} _ {XX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY}) = \boldsymbol{\Sigma} _ {YY} - \boldsymbol{\Sigma} _ {YX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY}$ and noting $\boldsymbol{\Sigma} _ {YX}(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY} = (\boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XX})(\boldsymbol{\Sigma} _ {XX}^{-})^{\prime}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XY}$ shows that $\boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XY}$ is symmetric, invariant to the choice of generalized inverse $\boldsymbol{\Sigma} _ {XX}^{-}$ (for two generalized inverses $𝑮 _ {1}, 𝑮 _ {2}$, the first step gives $\boldsymbol{\Sigma} _ {YX}𝑮 _ {1}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {YX}𝑮 _ {2}\boldsymbol{\Sigma} _ {XX}𝑮 _ {1}\boldsymbol{\Sigma} _ {XX}𝑮 _ {2}^{\prime}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {YX}𝑮 _ {2}\boldsymbol{\Sigma} _ {XX}𝑮 _ {2}^{\prime}\boldsymbol{\Sigma} _ {XY} = \boldsymbol{\Sigma} _ {YX}𝑮 _ {2}\boldsymbol{\Sigma} _ {XY}$), and satisfies $\boldsymbol{\Sigma} _ {YY} - \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}\boldsymbol{\Sigma} _ {XY} = 𝔼[ee^{\prime}] \ge 0$ in Loewner order, with equality iff $Y = \boldsymbol{\Sigma} _ {YX}\boldsymbol{\Sigma} _ {XX}^{-}X$ $ℙ$-a.s.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 217-221; proof lines 546-558; manuscript p. 982.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Tripathi, Gautam (1999): “A matrix extension of the Cauchy-Schwarz inequality,” *Economics Letters*, 63, 1-3. · [DOI 10.1016/s0165-1765(99)00014-2](https://doi.org/10.1016/s0165-1765%2899%2900014-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1831-L1887). Also: [`result_matrix_cauchy_schwarz_inequality_ginv_invariant`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1889-L1956)
