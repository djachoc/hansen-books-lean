[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.22 regression coefficient sub-vectors)

**Depends on:** Definition (2.22 partitioned linear projection), Theorem 2.9

**Regime.** Population linear projection with a partitioned regressor vector, inherited: Assumption 2.1.

**Delivers.** Formulas for the two coefficient sub-vectors using blocks of the moment matrix.

**Statement.**
We have shown that $\beta _ {1}=𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {1 Y \cdot 2}$ and $\beta _ {2}=𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {2 Y \cdot 1}$.

**Referenced equations:**

$$
    \left[\begin{array}{ll}
    𝑨 _ {11} & 𝑨 _ {12} \cr
    𝑨 _ {21} & 𝑨 _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{ll}
    𝑨^{11} & 𝑨^{12} \cr
    𝑨^{21} & 𝑨^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    𝑨 _ {11 \cdot 2}^{-1} & -𝑨 _ {11 \cdot 2}^{-1} 𝑨 _ {12} 𝑨 _ {22}^{-1} \cr
    -𝑨 _ {22 \cdot 1}^{-1} 𝑨 _ {21} 𝑨 _ {11}^{-1} & 𝑨 _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (\text{A.3})
$$

**Proof.**
By the partitioned matrix inversion formula (A.3)

$$
    𝑸 _ {X X}^{-1}=\left[\begin{array}{ll}
    𝑸 _ {11} & 𝑸 _ {12} \cr
    𝑸 _ {21} & 𝑸 _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{ll}
    𝑸^{11} & 𝑸^{12} \cr
    𝑸^{21} & 𝑸^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    𝑸 _ {11 \cdot 2}^{-1} & -𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1} \cr
    -𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {21} 𝑸 _ {11}^{-1} & 𝑸 _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (2.43)
$$

where $𝑸 _ {11 \cdot 2} \stackrel{\text { def }}{=} 𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}$ and $𝑸 _ {22 \cdot 1} \stackrel{\text { def }}{=} 𝑸 _ {22}-𝑸 _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {12}$. Thus

$$
    \begin{aligned}
    \beta & =\binom{\beta _ {1}}{\beta _ {2}} \cr
    & =\left[\begin{array}{cc}
    𝑸 _ {11 \cdot 2}^{-1} & -𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1} \cr
    -𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {21} 𝑸 _ {11}^{-1} & 𝑸 _ {22 \cdot 1}^{-1}
    \end{array}\right]\left[\begin{array}{c}
    𝑸 _ {1 Y} \cr
    𝑸 _ {2 Y}
    \end{array}\right] \cr
    & =\binom{𝑸 _ {11 \cdot 2}^{-1}\left(𝑸 _ {1 y}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {2 Y}\right)}{𝑸 _ {22 \cdot 1}^{-1}\left(𝑸 _ {2 y}-𝑸 _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {1 Y}\right)} \cr
    & =\binom{𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {1 Y \cdot 2}}{𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {2 Y \cdot 1}} .
    \end{aligned}
$$

**Note (printed slip).** In the third row of the display for β the leading terms are printed with a lower-case subscript, Q\_{1y} and Q\_{2y}. Read Q\_{1Y} and Q\_{2Y}, as in the rows above and below.

**Note (addendum).** Mathematical completion (automatic positive definiteness of principal blocks and Schur complements): Complementing the printed-slip note ($𝑸 _ {1Y}$ and $𝑸 _ {2Y}$), verify that under `Assumption 2.1` ($𝑸 _ {XX} \gt 0$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼[Y^{2}] \lt \infty$), *all four* matrices $𝑸 _ {11} \in ℝ^{k _ {1} \times k _ {1}}$, $𝑸 _ {22} \in ℝ^{k _ {2} \times k _ {2}}$, $𝑸 _ {11 \cdot 2} = 𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21}$, and $𝑸 _ {22 \cdot 1} = 𝑸 _ {22} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {12}$ are symmetric strictly positive definite and hence nonsingular, legitimizing (2.43) via `Result (A.6 partitioned matrix inverse)` (Horn and Johnson (2012, Theorem 7.7.7)): for any $c _ {1} \in ℝ^{k _ {1}} \setminus \lbrace0\rbrace$, $(c _ {1}^{\prime}, 0^{\prime})𝑸 _ {XX}(c _ {1}^{\prime}, 0^{\prime})^{\prime} = c _ {1}^{\prime}𝑸 _ {11}c _ {1} \gt 0$, so $𝑸 _ {11} \gt 0$, and symmetrically $𝑸 _ {22} \gt 0$; next, for any $c _ {1} \in ℝ^{k _ {1}} \setminus \lbrace0\rbrace$, setting $c _ {2} := -𝑸 _ {22}^{-1}𝑸 _ {21}c _ {1}$ gives $(c _ {1}^{\prime}, c _ {2}^{\prime})^{\prime} \ne 0$ and $0 \lt (c _ {1}^{\prime}, c _ {2}^{\prime})𝑸 _ {XX}(c _ {1}^{\prime}, c _ {2}^{\prime})^{\prime} = c _ {1}^{\prime}(𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21})c _ {1} = c _ {1}^{\prime}𝑸 _ {11 \cdot 2}c _ {1}$, proving $𝑸 _ {11 \cdot 2} \gt 0$ (and symmetrically $𝑸 _ {22 \cdot 1} \gt 0$). Also record explicitly the partial cross-moment definitions introduced implicitly in the last line: $𝑸 _ {1Y \cdot 2} := 𝑸 _ {1Y} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {2Y} \in ℝ^{k _ {1}}$ and $𝑸 _ {2Y \cdot 1} := 𝑸 _ {2Y} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {1Y} \in ℝ^{k _ {2}}$.

**Note.** Section 2.22 applies the partitioned inverse and multiplies by the partitioned cross-moment vector. Section 2.22 defines the partial cross-moments in the last two rows of the displayed matrix multiplication. Section 2.22 Regression Sub-Vectors. Source passage: Ch_02/Ch_02.md, lines 1382-1382; proof lines 1352-1381; manuscript p. 42.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L638-L707). Also: [`result_2_22_regression_coefficient_sub_vectors_blpCoef`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1079-L1110)
