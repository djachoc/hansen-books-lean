[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.3 CLS under an exclusion restriction)

**Depends on:** Result (8.2 closed-form CLS estimator), Definition (8.1 exclusion restriction)

**Regime.** Deterministic least squares with a zero restriction on the second coefficient block and invertible sample cross-products. No moment condition.

**Delivers.** The first block equals the OLS regression on the retained regressors and the excluded block is zero.

**Statement.**
While (8.8) is a general formula for CLS, in most cases the estimator can be found by applying least squares to a reparameterized equation. To illustrate let us return to the first example presented at the beginning of the chapter – a simple exclusion restriction. Recall that the unconstrained model is

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e, \qquad (8.10)
$$

the exclusion restriction is $\beta _ {2}=0$, and the constrained equation is

$$
    Y=X _ {1}^{\prime} \beta _ {1}+e . \qquad (8.11)
$$

In this setting the CLS estimator is OLS of $Y$ on $X _ {1}$. (See Exercise 8.1.) We can write this as

$$
    \widetilde{\beta} _ {1}=\left(\sum _ {i=1}^{n} X _ {1 i} X _ {1 i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {1 i} Y _ {i}\right) . \qquad (8.12)
$$

The CLS estimator of the entire vector $\beta^{\prime}=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)$ is

$$
    \widetilde{\beta}=\binom{\widetilde{\beta} _ {1}}{0} . \qquad (8.13)
$$

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.8)
$$

$$
    𝑹=\binom{0}{𝑰 _ {k _ {2}}}, \qquad (8.2)
$$

$$
    \widehat{𝑸} _ {X X}^{-1}=\left[\begin{array}{ll}
    \widehat{𝑸} _ {11} & \widehat{𝑸} _ {12} \cr
    \widehat{𝑸} _ {21} & \widehat{𝑸} _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{cc}
    \widehat{𝑸}^{11} & \widehat{𝑸}^{12} \cr
    \widehat{𝑸}^{21} & \widehat{𝑸}^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    \widehat{𝑸} _ {11 \cdot 2}^{-1} & -\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \cr
    -\widehat{𝑸} _ {22 \cdot 1}^{-1} \widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} & \widehat{𝑸} _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (3.39)
$$

**Proof.**
It is not immediately obvious but (8.8) and (8.13) are algebraically identical. To see this the first component of (8.8) with (8.2) is

$$
    \widetilde{\beta} _ {1}=\left(\begin{array}{ll}
    𝑰 _ {k _ {2}} & 0
    \end{array}\right)\left[\widehat{\beta}-\widehat{𝑸} _ {X X}^{-1}\binom{0}{𝑰 _ {k _ {2}}}\left[\left(\begin{array}{ll}
    0 & 𝑰 _ {k _ {2}}
    \end{array}\right) \widehat{𝑸} _ {X X}^{-1}\binom{0}{𝑰 _ {k _ {2}}}\right]^{-1}\left(\begin{array}{ll}
    0 & 𝑰 _ {k _ {2}}
    \end{array}\right) \widehat{\beta}\right] .
$$

Using (3.39) this equals

$$
    \begin{aligned}
    \widetilde{\beta} _ {1} & =\widehat{\beta} _ {1}-\widehat{𝑸}^{12}\left(\widehat{𝑸}^{22}\right)^{-1} \widehat{\beta} _ {2} \cr
    & =\widehat{\beta} _ {1}+\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {22 \cdot 1} \widehat{\beta} _ {2} \cr
    & =\widehat{𝑸} _ {11 \cdot 2}^{-1}\left(\widehat{𝑸} _ {1 Y}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {2 Y}\right) \cr
    & +\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {22 \cdot 1} \widehat{𝑸} _ {22 \cdot 1}^{-1}\left(\widehat{𝑸} _ {2 y}-\widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y}\right) \cr
    & =\widehat{𝑸} _ {11 \cdot 2}^{-1}\left(\widehat{𝑸} _ {1 Y}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y}\right) \cr
    & =\widehat{𝑸} _ {11 \cdot 2}^{-1}\left(\widehat{𝑸} _ {11}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {21}\right) \widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y} \cr
    & =\widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y}
    \end{aligned}
$$

which is (8.13) as originally claimed.

**Note (printed slip).** The first block selector prints I with subscript k₂ where the retained block has size k₁.

**Note (addendum).** Mathematical completion: Distinguish the direct minimization regime from the block-formula regime: (1) *Direct minimization* (completing the argument deferred to `Exercise 8.1`): restricting $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime}$ to $B = \lbrace(\beta _ {1}^{\prime}, 0^{\prime})^{\prime} : \beta _ {1} \in ℝ^{k _ {1}}\rbrace$ reduces the objective to $\mathop{\mathrm{SSE}}\nolimits(\beta _ {1}, 0) = \Vert 𝒀 - 𝑿 _ {1}\beta _ {1}\Vert^{2} = \Vert 𝒀 - 𝑿 _ {1}\widetilde{\beta} _ {1}\Vert^{2} + (\beta _ {1} - \widetilde{\beta} _ {1})^{\prime}(𝑿 _ {1}^{\prime}𝑿 _ {1})(\beta _ {1} - \widetilde{\beta} _ {1})$, which requires only $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ ($n \ge k _ {1}$, $\widehat{𝑸} _ {11} \gt 0$, even if $𝑿 _ {2}$ is collinear) to uniquely yield (8.12)–(8.13). (2) *Equivalence with (8.8)*: the block derivation requires full design rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k = k _ {1} + k _ {2}$ ($\widehat{𝑸} _ {XX} \gt 0$), which guarantees $\widehat{𝑸} _ {11} \gt 0$, $\widehat{𝑸} _ {22} \gt 0$, and positive definite Schur complements $\widehat{𝑸} _ {11 \cdot 2} \gt 0$ and $\widehat{𝑸} _ {22 \cdot 1} \gt 0$ (Horn and Johnson (2012, Result (Eq. 7.7.5))). In lines 3–4 of the display (where $\widehat{𝑸} _ {2y}$ prints lowercase $y$ for $\widehat{𝑸} _ {2Y}$), the partitioned OLS subvectors $\widehat{\beta} _ {1} = \widehat{𝑸} _ {11 \cdot 2}^{-1}(\widehat{𝑸} _ {1Y} - \widehat{𝑸} _ {12}\widehat{𝑸} _ {22}^{-1}\widehat{𝑸} _ {2Y})$ and $\widehat{\beta} _ {2} = \widehat{𝑸} _ {22 \cdot 1}^{-1}(\widehat{𝑸} _ {2Y} - \widehat{𝑸} _ {21}\widehat{𝑸} _ {11}^{-1}\widehat{𝑸} _ {1Y})$ come from $\widehat{\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY}$ and (3.39) (`Theorem 3.4`); for the omitted second block of (8.8), premultiplying (8.9) by $(0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})$ gives $\widetilde{\beta} _ {2} = \widehat{\beta} _ {2} - \widehat{𝑸}^{22}(\widehat{𝑸}^{22})^{-1}\widehat{\beta} _ {2} = 0$, confirming (8.13) in full.

**Note.** Section 8.3 expands the first block of the general CLS formula and simplifies it using the partitioned inverse identity (3.39). Exercise 8.1 asks for the direct minimization argument. Section 8.3 Exclusion Restriction. Source passage: Ch_08/Ch_08.md, lines 130-152; proof lines 154-180; manuscript p. 199.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L282-L383)
