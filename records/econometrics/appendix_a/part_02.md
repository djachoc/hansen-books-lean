[Econometrics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 2 of 6

### Result (A.6 partitioned matrix inverse)

**Depends on:** Definition (A.1 partitioned matrix), Definition (A.6 matrix rank nonsingularity and inverse)

**Regime.** Deterministic; nonsingular 2 x 2 block-partitioned matrix with invertible diagonal blocks A\_{11}, A\_{22} and invertible Schur complements A\_{11.2}, A\_{22.1}.

**Delivers.** Block-partitioned matrix inversion formula (A.3).

**Statement.**
The following fact about inverting partitioned matrices is quite useful.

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

where $𝑨 _ {11 \cdot 2}=𝑨 _ {11}-𝑨 _ {12} 𝑨 _ {22}^{-1} 𝑨 _ {21}$ and $𝑨 _ {22 \cdot 1}=𝑨 _ {22}-𝑨 _ {21} 𝑨 _ {11}^{-1} 𝑨 _ {12}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact block-invertibility hypotheses and omitted proof of (A.3)): Let $𝑨 = \bigl[\substack{𝑨 _ {11}\cr 𝑨 _ {21}}\mkern4mu \substack{𝑨 _ {12}\cr 𝑨 _ {22}}\bigr] \in ℝ^{(k _ {1}+k _ {2}) \times (k _ {1}+k _ {2})}$ with square diagonal blocks $𝑨 _ {11} \in ℝ^{k _ {1} \times k _ {1}}$ and $𝑨 _ {22} \in ℝ^{k _ {2} \times k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$; Horn and Johnson (2012, Section 0.7.3)). Because the printed expression (A.3) invokes $𝑨 _ {11}^{-1}$, $𝑨 _ {22}^{-1}$, $𝑨 _ {11\cdot 2}^{-1}$, and $𝑨 _ {22\cdot 1}^{-1}$ simultaneously, it requires $𝑨 _ {11}$, $𝑨 _ {22}$, and $𝑨$ (hence both Schur complements $𝑨 _ {22\cdot 1}$ and $𝑨 _ {11\cdot 2}$) to be nonsingular: nonsingularity of $𝑨$ alone does not imply nonsingularity of $𝑨 _ {11}$ or $𝑨 _ {22}$ (counterexample: $𝑨 = \bigl[\substack{0\cr 1}\mkern4mu \substack{1\cr 0}\bigr]$ has $𝑨^{-1} = 𝑨$ while $A _ {11} = A _ {22} = 0$ are singular; by contrast, if $𝑨 \gt 0$, then $𝑨 _ {11} \gt 0, 𝑨 _ {22} \gt 0, 𝑨 _ {11\cdot 2} \gt 0, 𝑨 _ {22\cdot 1} \gt 0$ all hold automatically). *Proof*: First assume $𝑨 _ {11}$ and $𝑨 _ {22\cdot 1} := 𝑨 _ {22} - 𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12}$ are nonsingular. Partitioned multiplication verifies the exact LDU factorization $𝑨 = \bigl[\substack{𝑰 _ {k _ {1}}\cr 𝑨 _ {21}𝑨 _ {11}^{-1}}\mkern4mu \substack{𝟎\cr 𝑰 _ {k _ {2}}}\bigr]\bigl[\substack{𝑨 _ {11}\cr 𝟎}\mkern4mu \substack{𝟎\cr 𝑨 _ {22\cdot 1}}\bigr]\bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎}\mkern4mu \substack{𝑨 _ {11}^{-1}𝑨 _ {12}\cr 𝑰 _ {k _ {2}}}\bigr]$. Since $\bigl[\substack{𝑰 _ {k _ {1}}\cr 𝑿}\mkern4mu \substack{𝟎\cr 𝑰 _ {k _ {2}}}\bigr]^{-1} = \bigl[\substack{𝑰 _ {k _ {1}}\cr -𝑿}\mkern4mu \substack{𝟎\cr 𝑰 _ {k _ {2}}}\bigr]$ and $\bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎}\mkern4mu \substack{𝒀\cr 𝑰 _ {k _ {2}}}\bigr]^{-1} = \bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎}\mkern4mu \substack{-𝒀\cr 𝑰 _ {k _ {2}}}\bigr]$, inverting in reverse order (`Result (A.6 basic properties of matrix inverses)`) gives $𝑨^{-1} = \bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎}\mkern4mu \substack{-𝑨 _ {11}^{-1}𝑨 _ {12}\cr 𝑰 _ {k _ {2}}}\bigr]\bigl[\substack{𝑨 _ {11}^{-1}\cr 𝟎}\mkern4mu \substack{𝟎\cr 𝑨 _ {22\cdot 1}^{-1}}\bigr]\bigl[\substack{𝑰 _ {k _ {1}}\cr -𝑨 _ {21}𝑨 _ {11}^{-1}}\mkern4mu \substack{𝟎\cr 𝑰 _ {k _ {2}}}\bigr] = \bigl[\substack{𝑨 _ {11}^{-1} + 𝑨 _ {11}^{-1}𝑨 _ {12}𝑨 _ {22\cdot 1}^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}\cr -𝑨 _ {22\cdot 1}^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}}\mkern4mu \substack{-𝑨 _ {11}^{-1}𝑨 _ {12}𝑨 _ {22\cdot 1}^{-1}\cr 𝑨 _ {22\cdot 1}^{-1}}\bigr]$, establishing $𝑨^{21} = -𝑨 _ {22\cdot 1}^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}$ and $𝑨^{22} = 𝑨 _ {22\cdot 1}^{-1}$ without needing $𝑨 _ {22}^{-1}$. When $𝑨 _ {22}$ and $𝑨 _ {11\cdot 2} := 𝑨 _ {11} - 𝑨 _ {12}𝑨 _ {22}^{-1}𝑨 _ {21}$ are also nonsingular, the symmetric UDL factorization $𝑨 = \bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎}\mkern4mu \substack{𝑨 _ {12}𝑨 _ {22}^{-1}\cr 𝑰 _ {k _ {2}}}\bigr]\bigl[\substack{𝑨 _ {11\cdot 2}\cr 𝟎}\mkern4mu \substack{𝟎\cr 𝑨 _ {22}}\bigr]\bigl[\substack{𝑰 _ {k _ {1}}\cr 𝑨 _ {22}^{-1}𝑨 _ {21}}\mkern4mu \substack{𝟎\cr 𝑰 _ {k _ {2}}}\bigr]$ similarly yields $𝑨^{11} = 𝑨 _ {11\cdot 2}^{-1}$ and $𝑨^{12} = -𝑨 _ {11\cdot 2}^{-1}𝑨 _ {12}𝑨 _ {22}^{-1}$, completing (A.3) by uniqueness of $𝑨^{-1}$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 309-324; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L449-L476). Also: [`result_A_6_partitioned_matrix_inverse_posDef`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L478-L489)

---

### Result (A.6 alternative partitioned inverse expressions)

**Depends on:** Result (A.6 Woodbury matrix identity), Result (A.6 partitioned matrix inverse)

**Regime.** Deterministic; nonsingular 2 x 2 block-partitioned matrix with invertible diagonal blocks and invertible Schur complements.

**Delivers.** Alternative Woodbury-based representations for the inverse blocks A^{11}, A^{22}, A^{12}, and A^{21}.

**Statement.**
There are alternative algebraic representations for the components. For example, using the Woodbury matrix identity you can show the following alternative expressions

$$
    \begin{aligned}
    & 𝑨^{11}=𝑨 _ {11}^{-1}+𝑨 _ {11}^{-1} 𝑨 _ {12} 𝑨 _ {22 \cdot 1}^{-1} 𝑨 _ {21} 𝑨 _ {11}^{-1} \cr
    & 𝑨^{22}=𝑨 _ {22}^{-1}+𝑨 _ {22}^{-1} 𝑨 _ {21} 𝑨 _ {11 \cdot 2}^{-1} 𝑨 _ {12} 𝑨 _ {22}^{-1} \cr
    & 𝑨^{12}=-𝑨 _ {11}^{-1} 𝑨 _ {12} 𝑨 _ {22 \cdot 1}^{-1} \cr
    & 𝑨^{21}=-𝑨 _ {22}^{-1} 𝑨 _ {21} 𝑨 _ {11 \cdot 2}^{-1} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of alternative partitioned inverse blocks): Note that the first and third formulas ($𝑨^{11} = 𝑨 _ {11}^{-1} + 𝑨 _ {11}^{-1}𝑨 _ {12}𝑨 _ {22\cdot 1}^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}$ and $𝑨^{12} = -𝑨 _ {11}^{-1}𝑨 _ {12}𝑨 _ {22\cdot 1}^{-1}$) require only $𝑨 _ {11}$ and $𝑨 _ {22\cdot 1}$ nonsingular (even if $𝑨 _ {22}$ is singular, as shown by the LDU factorization in `Result (A.6 partitioned matrix inverse)`), whereas the second and fourth formulas require only $𝑨 _ {22}$ and $𝑨 _ {11\cdot 2}$ nonsingular; when all four matrices are nonsingular, equivalence with (A.3) also follows algebraically via `Result (A.6 Woodbury matrix identity)` (Horn and Johnson (2012, Section 0.7.3)). *Proof*: Applying `Result (A.6 Woodbury matrix identity)` to $𝑨 _ {11\cdot 2}^{-1} = (𝑨 _ {11} + 𝑨 _ {12}(-𝑨 _ {22}^{-1})𝑨 _ {21})^{-1}$ gives inner matrix $-𝑨 _ {22}^{-1} + (-𝑨 _ {22}^{-1})𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12}(-𝑨 _ {22}^{-1}) = -𝑨 _ {22}^{-1}(𝑨 _ {22} - 𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12})𝑨 _ {22}^{-1} = -𝑨 _ {22}^{-1}𝑨 _ {22\cdot 1}𝑨 _ {22}^{-1}$, so $(-𝑨 _ {22}^{-1})(-𝑨 _ {22}^{-1}𝑨 _ {22\cdot 1}𝑨 _ {22}^{-1})^{-1}(-𝑨 _ {22}^{-1}) = -𝑨 _ {22\cdot 1}^{-1}$, yielding $𝑨^{11} = 𝑨 _ {11\cdot 2}^{-1} = 𝑨 _ {11}^{-1} + 𝑨 _ {11}^{-1}𝑨 _ {12}𝑨 _ {22\cdot 1}^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}$; interchanging indices ${1 \leftrightarrow 2}$ gives $𝑨^{22} = 𝑨 _ {22\cdot 1}^{-1} = 𝑨 _ {22}^{-1} + 𝑨 _ {22}^{-1}𝑨 _ {21}𝑨 _ {11\cdot 2}^{-1}𝑨 _ {12}𝑨 _ {22}^{-1}$. For the off-diagonal blocks, expanding both sides verifies the push-through identity $𝑨 _ {11\cdot 2}𝑨 _ {11}^{-1}𝑨 _ {12} = 𝑨 _ {12} - 𝑨 _ {12}𝑨 _ {22}^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12} = 𝑨 _ {12}𝑨 _ {22}^{-1}𝑨 _ {22\cdot 1}$; pre-multiplying by $-𝑨 _ {11\cdot 2}^{-1}$ and post-multiplying by $𝑨 _ {22\cdot 1}^{-1}$ gives $-𝑨 _ {11}^{-1}𝑨 _ {12}𝑨 _ {22\cdot 1}^{-1} = -𝑨 _ {11\cdot 2}^{-1}𝑨 _ {12}𝑨 _ {22}^{-1} = 𝑨^{12}$, and swapping ${1 \leftrightarrow 2}$ gives $𝑨^{21} = -𝑨 _ {22}^{-1}𝑨 _ {21}𝑨 _ {11\cdot 2}^{-1}$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 325-334; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L491-L529). Also: [`result_A_6_alternative_partitioned_inverse_expressions_isUnit`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L531-L558)

---

### Definition (A.6 Moore-Penrose generalized inverse)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.4 matrix multiplication)

**Statement.**
Even if a matrix $𝑨$ does not possess an inverse we define the **Moore-Penrose generalized inverse** $𝑨^{-}$ as the matrix which satisfies

$$
    \begin{gathered}
    𝑨 𝑨^{-} 𝑨=𝑨 \cr
    𝑨^{-} 𝑨 𝑨^{-}=𝑨^{-} \cr
    𝑨 𝑨^{-} \text { is symmetric } \cr
    𝑨^{-} 𝑨 \text { is symmetric. }
    \end{gathered}
$$

For any matrix $𝑨$, the Moore-Penrose generalized inverse $𝑨^{-}$ exists and is unique.

**Note (addendum).** Mathematical completion (omitted proof of existence and uniqueness of $𝑨^{-}$): Let $𝑨 \in ℝ^{k \times r}$, so $𝑨^{-} \in ℝ^{r \times k}$ (over $ℂ$, replace transpose by conjugate transpose). Distinguish a general ${1}$-inverse satisfying only $𝑨𝑮𝑨 = 𝑨$—which is non-unique whenever $\mathop{\mathrm{rank}}\nolimits(𝑨) \lt \max(k, r)$ (e.g., $𝑨 = \bigl[\substack{1\cr 0}\mkern4mu \substack{0\cr 0}\bigr]$ has $𝑮 = \bigl[\substack{1\cr c}\mkern4mu \substack{b\cr d}\bigr]$ satisfying $𝑨𝑮𝑨 = 𝑨$ for all $b, c, d \in ℝ$)—from the unique Moore–Penrose inverse $𝑨^{-}$ (Penrose (1955, Theorem 1); Magnus and Neudecker (2019, Theorem 2.4)). *Uniqueness*: Suppose $𝑩, 𝑪 \in ℝ^{r \times k}$ both satisfy (1) $𝑨𝑿𝑨 = 𝑨$, (2) $𝑿𝑨𝑿 = 𝑿$, (3) $(𝑨𝑿)^{\prime} = 𝑨𝑿$, and (4) $(𝑿𝑨)^{\prime} = 𝑿𝑨$. Using (1) and (3), $𝑨𝑩 = (𝑨𝑩)^{\prime} = 𝑩^{\prime}𝑨^{\prime} = 𝑩^{\prime}(𝑨𝑪𝑨)^{\prime} = 𝑩^{\prime}𝑨^{\prime}𝑪^{\prime}𝑨^{\prime} = (𝑨𝑩)^{\prime}(𝑨𝑪)^{\prime} = 𝑨𝑩𝑨𝑪 = 𝑨𝑪$; using (1) and (4), $𝑩𝑨 = (𝑩𝑨)^{\prime} = 𝑨^{\prime}𝑩^{\prime} = (𝑨𝑪𝑨)^{\prime}𝑩^{\prime} = 𝑨^{\prime}𝑪^{\prime}𝑨^{\prime}𝑩^{\prime} = (𝑪𝑨)^{\prime}(𝑩𝑨)^{\prime} = 𝑪𝑨𝑩𝑨 = 𝑪𝑨$; hence (2) gives $𝑩 = 𝑩𝑨𝑩 = 𝑩𝑨𝑪 = 𝑪𝑨𝑪 = 𝑪$. *Existence*: If $𝑨 = 𝟎$, $𝑨^{-} = 𝟎$ satisfies (1)–(4). If $m := \mathop{\mathrm{rank}}\nolimits(𝑨) \ge 1$, let $𝑭 \in ℝ^{k \times m}$ have columns forming a basis of $\mathop{\mathrm{col}}\nolimits(𝑨)$, so $𝑨 = 𝑭𝑮$ for a unique $𝑮 \in ℝ^{m \times r}$, where $\mathop{\mathrm{rank}}\nolimits(𝑭) = \mathop{\mathrm{rank}}\nolimits(𝑮) = m$ implies $𝑭^{\prime}𝑭 \in ℝ^{m \times m}$ and $𝑮𝑮^{\prime} \in ℝ^{m \times m}$ are nonsingular (`Definition (A.6 matrix rank nonsingularity and inverse)`). Setting $𝑨^{-} := 𝑮^{\prime}(𝑮𝑮^{\prime})^{-1}(𝑭^{\prime}𝑭)^{-1}𝑭^{\prime}$ gives symmetric products $𝑨𝑨^{-} = 𝑭(𝑭^{\prime}𝑭)^{-1}𝑭^{\prime}$ and $𝑨^{-}𝑨 = 𝑮^{\prime}(𝑮𝑮^{\prime})^{-1}𝑮$ satisfying $𝑨𝑨^{-}𝑨 = 𝑭𝑮 = 𝑨$ and $𝑨^{-}𝑨𝑨^{-} = 𝑨^{-}$ (reducing to $𝑨^{-} = (𝑨^{\prime}𝑨)^{-1}𝑨^{\prime}$ when $\mathop{\mathrm{rank}}\nolimits(𝑨) = r$ and $𝑨^{-} = 𝑨^{\prime}(𝑨𝑨^{\prime})^{-1}$ when $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$; Magnus and Neudecker (2019, Theorem 2.5)).

**Note.** The final sentence of the passage states without proof that for any matrix $𝑨$, the Moore-Penrose generalized inverse $𝑨^{-}$ exists and is unique. Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 336-347; manuscript p. 962.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Penrose, Roger (1955): “A generalized inverse for matrices,” *Mathematical Proceedings of the Cambridge Philosophical Society*, 51, 406-413. · [DOI 10.1017/s0305004100030401](https://doi.org/10.1017/s0305004100030401)

---

### Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices)

**Depends on:** Definition (A.4 scalar product vector inner product and orthogonality), Definition (A.4 orthogonal and orthonormal matrices), Definition (A.6 matrix rank nonsingularity and inverse)

**Statement.**
We say that two $k \times 1$ vectors $𝒉 _ {1}$ and $𝒉 _ {2}$ are **orthogonal** if $𝒉 _ {1}^{\prime} 𝒉 _ {2}=0$. This means that they are perpendicular.

We say that a $k \times 1$ vector $𝒉$ is a **unit vector** if $𝒉^{\prime} 𝒉=1$. This means that it has unit length in $ℝ^{k}$.

We say that two $k \times 1$ vectors $𝒉 _ {1}$ and $𝒉 _ {2}$ are **orthonormal** if they are orthogonal unit vectors.

We say that the $k \times m _ {1}$ and $k \times m _ {2}$ matrices $𝑯 _ {1}$ and $𝑯 _ {2}$ are **orthogonal** if $𝑯 _ {1}^{\prime} 𝑯 _ {2}=0$.

We say that the $k \times m$ $(k \geq m)$ matrix $𝑯$ is **orthonormal** if $𝑯^{\prime} 𝑯=𝑰 _ {m}$. This means that the columns of $𝑯$ are orthonormal. Some call $𝑯$ an orthogonal matrix.

Typically an orthonormal matrix is written as $𝑯$.

If $𝑯$ is a $k \times k$ orthogonal matrix then it has full rank $k, 𝑯^{\prime} 𝑯=𝑰 _ {k}, 𝑯 𝑯^{\prime}=𝑰 _ {k}$, and $𝑯^{-1}=𝑯^{\prime}$.

**Note (addendum).** Mathematical completion: Verification of the closing claim for square $𝑯 \in ℝ^{k \times k}$ satisfying $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ (`Matrix.mem_orthogonalGroup_iff` in `Mathlib`): if $𝑯𝒄 = 𝟎$, then $𝒄 = 𝑰 _ {k}𝒄 = 𝑯^{\prime}𝑯𝒄 = 𝟎$, so $\ker(𝑯) = \lbrace 𝟎\rbrace$ and $\mathop{\mathrm{rank}}\nolimits(𝑯) = k$; hence $𝑯^{-1}$ exists (`Definition (A.6 matrix rank nonsingularity and inverse)`), right-multiplying $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ by $𝑯^{-1}$ gives $𝑯^{-1} = 𝑯^{\prime}$, and $𝑯𝑯^{\prime} = 𝑯𝑯^{-1} = 𝑰 _ {k}$ (whereas for rectangular $k \times m$ $𝑯$ with $k \gt m$, $𝑯^{\prime}𝑯 = 𝑰 _ {m}$ implies $\mathop{\mathrm{rank}}\nolimits(𝑯) = m$, not $𝑯𝑯^{\prime} = 𝑰 _ {k}$).

**Note.** Section A.7 Orthogonal and Orthonormal Matrices. Source passage: Appendix_A/Appendix_A.md, lines 369-381; manuscript p. 963.

---

### Definition (A.8 determinant)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices)

**Statement.**
The **determinant** is a measure of the volume of a square matrix. It is written as $\mathop{\mathrm{det}}\nolimits 𝑨$ or $\vert 𝑨\vert$. In this textbook we use $\mathop{\mathrm{det}}\nolimits 𝑨$ for clarity.

While the determinant is widely used, its precise definition is rarely needed. However, we present the definition here for completeness. Let $𝑨=\left(a _ {i j}\right)$ be a $k \times k$ matrix. Let $\pi=\left(j _ {1}, \ldots, j _ {k}\right)$ denote a permutation of $(1, \ldots, k)$. There are $k!$ such permutations. There is a unique count of the number of inversions of the indices of such permutations (relative to the natural order ( $1, \ldots, k$ ), and let $\varepsilon _ {\pi}=+1$ if this count is even and $\varepsilon _ {\pi}=-1$ if the count is odd. Then the determinant of $𝑨$ is defined as

$$
    \mathop{\mathrm{det}}\nolimits 𝑨=\sum _ {\pi} \varepsilon _ {\pi} a _ {1 j _ {1}} a _ {2 j _ {2}} \cdots a _ {k j _ {k}} .
$$

**Note (addendum).** Mathematical completion: Formally, for $\pi = (j _ {1}, \dots, j _ {k})$ in the symmetric group $S _ {k}$ of bijections on $\lbrace1, \dots, k\rbrace$ (`Equiv.Perm (Fin k)` in `Mathlib`, `Matrix.det_apply`), the inversion count is $\mathop{\mathrm{inv}}\nolimits(\pi) := \vert\lbrace(u, v) : 1 \le u \lt v \le k,\mkern5mu \pi(u) \gt \pi(v)\rbrace\vert$, and the permutation sign $\varepsilon _ {\pi} := (-1)^{\mathop{\mathrm{inv}}\nolimits(\pi)} \in \lbrace+1, -1\rbrace = \prod _ {1 \le u \lt v \le k} \frac{\pi(v) - \pi(u)}{v - u}$ is a group homomorphism $\varepsilon _ {\pi \circ \sigma} = \varepsilon _ {\pi}\varepsilon _ {\sigma}$ satisfying $\varepsilon _ {\pi^{-1}} = \varepsilon _ {\pi}$ and $\varepsilon _ {\pi \circ (u\thinspace v)} = -\varepsilon _ {\pi}$ for every transposition $(u\thinspace v)$ ($u \ne v$). Geometrically, $\mathop{\mathrm{det}}\nolimits 𝑨 \in ℝ$ is the *signed* volume scaling factor of $𝑨$ on $ℝ^{k}$, while the unsigned $k$-dimensional Lebesgue volume of $𝑨([0, 1]^{k})$ is $\vert\mathop{\mathrm{det}}\nolimits 𝑨\vert$.

**Note.** Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 385-391; manuscript p. 963.

---

### Definition (A.8 minor cofactor and Laplace expansion)

**Depends on:** Definition (A.8 determinant)

**Statement.**
For a square matrix $𝑨$ the **minor** $M _ {i j}$ of the $i j^{t h}$ element $a _ {i j}$ is the determinant of the matrix obtained by removing the $i^{t h}$ row and $j^{t h}$ column of $𝑨$. The **cofactor** of the $i j^{t h}$ element is $C _ {i j}=(-1)^{i+j} M _ {i j}$. An important representation known as **Laplace's expansion** relates the determinant of $𝑨$ to its cofactors:

$$
    \mathop{\mathrm{det}}\nolimits 𝑨=\sum _ {j=1}^{k} a _ {i j} C _ {i j} .
$$

This holds for all $i=1,,.., k$. This is often presented as a method for computation of a determinant.

**Note (addendum).** Mathematical completion (omitted proof of Laplace's cofactor expansion and alien-cofactor orthogonality): Assume $k \ge 2$ (for $k = 1$, set $M _ {11} := 1$ and $C _ {11} := 1$ so $\mathop{\mathrm{det}}\nolimits[a _ {11}] = a _ {11}C _ {11}$; Horn and Johnson (2012, Section 0.3.1) and Magnus and Neudecker (2019, Section 1.9)). *Proof*: Fix row $i \in \lbrace1, \dots, k\rbrace$ and partition $S _ {k} = \bigsqcup _ {j=1}^{k} \lbrace\pi \in S _ {k} : \pi(i) = j\rbrace$. Every $\pi \in S _ {k}$ with $\pi(i) = j$ corresponds bijectively to a permutation $\sigma \in S _ {k-1}$ mapping the ordered $(k - 1)$-tuple $(1, \dots, \hat{\imath}, \dots, k)$ to $(1, \dots, \hat{\jmath}, \dots, k)$; shifting row $i$ past rows $1, \dots, i - 1$ and value $j$ past $1, \dots, j - 1$ changes the inversion parity by $(i - 1) + (j - 1) \equiv i + j \pmod{2}$, so $\varepsilon _ {\pi} = (-1)^{i+j}\varepsilon _ {\sigma}$ and $\sum _ {\pi : \pi(i)=j} \varepsilon _ {\pi}\prod _ {m=1}^{k} a _ {m,\pi(m)} = a _ {ij}(-1)^{i+j}M _ {ij} = a _ {ij}C _ {ij}$, whose sum over $j = 1, \dots, k$ yields $\mathop{\mathrm{det}}\nolimits 𝑨 = \sum _ {j=1}^{k} a _ {ij}C _ {ij}$ (and symmetrically along column $j$, $\mathop{\mathrm{det}}\nolimits 𝑨 = \sum _ {i=1}^{k} a _ {ij}C _ {ij}$). Moreover, for $\ell \ne i$, $\sum _ {j=1}^{k} a _ {ij}C _ {\ell j}$ is the $\text{row-}\ell$ cofactor expansion of the matrix $\tilde{𝑨}$ formed by replacing row $\ell$ of $𝑨$ with row $i$; because rows $i$ and $\ell$ of $\tilde{𝑨}$ coincide, pairing $\pi \in S _ {k}$ with $\pi^{\prime} := \pi \circ (i\thinspace\ell)$ cancels $\varepsilon _ {\pi^{\prime}} = -\varepsilon _ {\pi}$ in `Definition (A.8 determinant)`, giving $\sum _ {j=1}^{k} a _ {ij}C _ {\ell j} = (\mathop{\mathrm{det}}\nolimits 𝑨)\mathbb{1}\lbrace i = \ell\rbrace$.

**Note.** Defines minors $M _ {i j}$ and cofactors $C _ {i j}=(-1)^{i+j}M _ {i j}$ and states Laplace's cofactor expansion $\mathop{\mathrm{det}}\nolimits 𝑨=\sum _ {j=1}^{k}a _ {ij}C _ {ij}$ along any row $i$. Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 402-408; manuscript p. 963.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Theorem A.1

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.4 matrix multiplication), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.8 determinant), Definition (A.8 minor cofactor and Laplace expansion)

**Regime.** Deterministic; square matrices (k x k unless dimensions are stated explicitly, nonsingular where inverted).

**Delivers.** Twelve algebraic identities and characterizations for determinants, block determinants, nonsingularity, and cofactor matrix inversion.

**Statement.**
**Theorem A.1** Properties of the determinant

1. $\mathop{\mathrm{det}}\nolimits(𝑨)=\mathop{\mathrm{det}}\nolimits\left(𝑨^{\prime}\right)$
2. $\mathop{\mathrm{det}}\nolimits(c 𝑨)=c^{k} \mathop{\mathrm{det}}\nolimits 𝑨$
3. $\mathop{\mathrm{det}}\nolimits(𝑨𝑩)=\mathop{\mathrm{det}}\nolimits(𝑩 𝑨)=(\mathop{\mathrm{det}}\nolimits 𝑨)(\mathop{\mathrm{det}}\nolimits 𝑩)$
4. $\mathop{\mathrm{det}}\nolimits\left(𝑨^{-1}\right)=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}$
5.

$$
    \mathop{\mathrm{det}}\nolimits\left[\begin{array}{ll}𝑨 & 𝑩 \cr 𝑪 & 𝑫\end{array}\right]=(\mathop{\mathrm{det}}\nolimits 𝑫) \mathop{\mathrm{det}}\nolimits\left(𝑨-𝑩 𝑫^{-1} 𝑪\right)
$$

if $\mathop{\mathrm{det}}\nolimits 𝑫 \neq 0$

6.

$$
    \mathop{\mathrm{det}}\nolimits\left[\begin{array}{ll}𝑨 & 𝑩 \cr 𝟎 & 𝑫\end{array}\right]=\mathop{\mathrm{det}}\nolimits(𝑨)(\mathop{\mathrm{det}}\nolimits 𝑫)
$$

and

$$
    \mathop{\mathrm{det}}\nolimits\left[\begin{array}{ll}𝑨 & 𝟎 \cr 𝑪 & 𝑫\end{array}\right]=\mathop{\mathrm{det}}\nolimits(𝑨)(\mathop{\mathrm{det}}\nolimits 𝑫)
$$

7. If $𝑨$ is $p \times q$ and $𝑩$ is $q \times p$ then $\mathop{\mathrm{det}}\nolimits\left(𝑰 _ {p}+𝑨 𝑩\right)=\mathop{\mathrm{det}}\nolimits\left(𝑰 _ {q}+𝑩 𝑨\right)$
8. If $𝑨$ and $𝑫$ are invertible then $\mathop{\mathrm{det}}\nolimits\left(𝑨-𝑩 𝑫^{-1} 𝑪\right)=\frac{\mathop{\mathrm{det}}\nolimits(𝑨)}{\mathop{\mathrm{det}}\nolimits(𝑫)} \mathop{\mathrm{det}}\nolimits\left(𝑫-𝑪𝑨^{-1} 𝑩\right)$
9. $\mathop{\mathrm{det}}\nolimits 𝑨 \neq 0$ if and only if $𝑨$ is nonsingular
10. If $𝑨$ is triangular (upper or lower), then $\mathop{\mathrm{det}}\nolimits 𝑨=\prod _ {i=1}^{k} a _ {i i}$
11. If $𝑨$ is orthonormal, then $\mathop{\mathrm{det}}\nolimits 𝑨= \pm 1$
12. $𝑨^{-1}=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1} 𝑪$ where $𝑪=\left(C _ {i j}\right)$ is the matrix of cofactors

**Proof.** Not proved in source.

**Note (addendum).** Part 12 prints $𝑨^{-1}=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪$ where $𝑪=(C _ {i j})$ is the matrix of cofactors, omitting the transpose on $𝑪$. Because $\sum _ {j=1}^{k} a _ {ij} C _ {kj} = (\mathop{\mathrm{det}}\nolimits 𝑨)\thinspace\mathbb{1}\lbrace i=k\rbrace$, the inverse equals $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪^{\prime}$ rather than $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪$ whenever $𝑨$ is non-symmetric.

**Note (addendum).** Mathematical completion (exact conformability hypotheses and omitted proofs of all 12 determinant properties): Unless otherwise stated, $𝑨, 𝑩 \in ℝ^{k \times k}$ ($k \ge 1$); in item 3 both $𝑨$ and $𝑩$ must be square $k \times k$ (for $𝑨 = (1, 0)$ and $𝑩 = (1, 0)^{\prime}$, $\mathop{\mathrm{det}}\nolimits(𝑨𝑩) = 1 \ne 0 = \mathop{\mathrm{det}}\nolimits(𝑩𝑨)$ and $\mathop{\mathrm{det}}\nolimits 𝑨$ is undefined); in items 4 and 12 $𝑨$ must be nonsingular; in items 5, 6, and 8 the diagonal blocks $𝑨 \in ℝ^{p \times p}$ and $𝑫 \in ℝ^{q \times q}$ must be square (Horn and Johnson (2012, Section 0.3) and Horn and Johnson (2012, Section 0.8.5)). *Proofs*: (1) Reindexing $\prod _ {m=1}^{k} a _ {\pi(m),m} = \prod _ {r=1}^{k} a _ {r,\pi^{-1}(r)}$ via $r = \pi(m)$ and using the bijection $\pi \mapsto \pi^{-1}$ on $S _ {k}$ with $\varepsilon _ {\pi^{-1}} = \varepsilon _ {\pi}$ gives $\mathop{\mathrm{det}}\nolimits(𝑨^{\prime}) = \mathop{\mathrm{det}}\nolimits(𝑨)$. (2) Factoring $c$ from each of the $k$ entries in $\prod _ {m=1}^{k} (ca _ {m,\pi(m)}) = c^{k}\prod _ {m=1}^{k} a _ {m,\pi(m)}$ gives $\mathop{\mathrm{det}}\nolimits(c𝑨) = c^{k}\mathop{\mathrm{det}}\nolimits 𝑨$. (10) If $𝑨$ is upper (resp. lower) triangular, $\prod _ {m=1}^{k} a _ {m,\pi(m)} = 0$ whenever $\pi(m) \lt m$ (resp. $\pi(m) \gt m$) for some $m$; since $\sum _ {m=1}^{k}(\pi(m) - m) = 0$, $\pi(m) \ge m$ (resp. $\le m$) for all $m$ forces $\pi = \mathrm{id}$, leaving $\varepsilon _ {\mathrm{id}}\prod _ {i=1}^{k} a _ {ii} = \prod _ {i=1}^{k} a _ {ii}$ (in particular $\mathop{\mathrm{det}}\nolimits 𝑰 _ {k} = 1$). (3) Expanding $(𝑨𝑩) _ {mr} = \sum _ {\ell _ {m}=1}^{k} a _ {m,\ell _ {m}}b _ {\ell _ {m},r}$ in `Definition (A.8 determinant)` gives $\mathop{\mathrm{det}}\nolimits(𝑨𝑩) = \sum _ {\ell _ {1},\dots,\ell _ {k}=1}^{k} a _ {1,\ell _ {1}}\cdots a _ {k,\ell _ {k}}(\sum _ {\pi \in S _ {k}} \varepsilon _ {\pi} b _ {\ell _ {1},\pi(1)}\cdots b _ {\ell _ {k},\pi(k)})$; the inner sum vanishes whenever $(\ell _ {1}, \dots, \ell _ {k})$ repeats an index (transposition pairing) and equals $\varepsilon _ {\sigma}\mathop{\mathrm{det}}\nolimits 𝑩$ when $\sigma = (\ell _ {1}, \dots, \ell _ {k}) \in S _ {k}$ (substituting $\pi = \tau \circ \sigma$, $\varepsilon _ {\pi} = \varepsilon _ {\tau}\varepsilon _ {\sigma}$), yielding $\mathop{\mathrm{det}}\nolimits(𝑨𝑩) = (\mathop{\mathrm{det}}\nolimits 𝑨)(\mathop{\mathrm{det}}\nolimits 𝑩) = \mathop{\mathrm{det}}\nolimits(𝑩𝑨)$. (4) Applying (3) and (10) to $𝑨𝑨^{-1} = 𝑰 _ {k}$ gives $(\mathop{\mathrm{det}}\nolimits 𝑨)(\mathop{\mathrm{det}}\nolimits 𝑨^{-1}) = 1$, so $\mathop{\mathrm{det}}\nolimits 𝑨 \ne 0$ and $\mathop{\mathrm{det}}\nolimits(𝑨^{-1}) = (\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}$. (9 & 12) From `Definition (A.8 minor cofactor and Laplace expansion)`, $\sum _ {j=1}^{k} a _ {ij}C _ {\ell j} = (\mathop{\mathrm{det}}\nolimits 𝑨)\mathbb{1}\lbrace i = \ell\rbrace$ means $𝑨𝑪^{\prime} = (\mathop{\mathrm{det}}\nolimits 𝑨)𝑰 _ {k}$ (and $𝑪^{\prime}𝑨 = (\mathop{\mathrm{det}}\nolimits 𝑨)𝑰 _ {k}$ via $𝑨^{\prime}$), where $𝑪^{\prime} = \mathop{\mathrm{adj}}\nolimits(𝑨)$ is the *transposed* cofactor matrix (see addendum on item 12); thus $\mathop{\mathrm{det}}\nolimits 𝑨 \ne 0$ implies $𝑨$ is nonsingular with corrected inverse $𝑨^{-1} = (\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪^{\prime}$, while nonsingularity of $𝑨$ implies $\mathop{\mathrm{det}}\nolimits 𝑨 \ne 0$ by (4), proving (9). (6) For $𝑴 = \bigl[\substack{𝑨\cr 𝟎}\mkern4mu \substack{𝑩\cr 𝑫}\bigr]$, any $\pi \in S _ {p+q}$ with non-zero product must map $\lbrace p+1, \dots, p+q\rbrace$ into itself, decomposing $\pi = (\sigma, \tau) \in S _ {p} \times S _ {q}$ with $\varepsilon _ {\pi} = \varepsilon _ {\sigma}\varepsilon _ {\tau}$ and factoring $\mathop{\mathrm{det}}\nolimits 𝑴 = (\mathop{\mathrm{det}}\nolimits 𝑨)(\mathop{\mathrm{det}}\nolimits 𝑫)$ (and (1) gives the lower-block-triangular case). (5 & 8) When $\mathop{\mathrm{det}}\nolimits 𝑫 \ne 0$, $𝑫^{-1}$ exists by (9), and applying (3), (6), and (10) to $\bigl[\substack{𝑨\cr 𝑪}\mkern4mu \substack{𝑩\cr 𝑫}\bigr] = \bigl[\substack{𝑰 _ {p}\cr 𝟎}\mkern4mu \substack{𝑩𝑫^{-1}\cr 𝑰 _ {q}}\bigr]\bigl[\substack{𝑨 - 𝑩𝑫^{-1}𝑪\cr 𝟎}\mkern4mu \substack{𝟎\cr 𝑫}\bigr]\bigl[\substack{𝑰 _ {p}\cr 𝑫^{-1}𝑪}\mkern4mu \substack{𝟎\cr 𝑰 _ {q}}\bigr]$ yields (5); equating (5) with the symmetric LDU reduction $(\mathop{\mathrm{det}}\nolimits 𝑨)\mathop{\mathrm{det}}\nolimits(𝑫 - 𝑪𝑨^{-1}𝑩)$ when $𝑨$ is also invertible gives (8). (7) Applying (5) and its $(1, 1)$-block counterpart to $\bigl[\substack{𝑰 _ {p}\cr 𝑩}\mkern4mu \substack{-𝑨\cr 𝑰 _ {q}}\bigr]$ equates $\mathop{\mathrm{det}}\nolimits(𝑰 _ {p} + 𝑨𝑩) = \mathop{\mathrm{det}}\nolimits(𝑰 _ {q} + 𝑩𝑨)$ (Sylvester's determinant identity). (11) For $k \times k$ orthonormal $𝑨$ ($𝑨^{\prime}𝑨 = 𝑰 _ {k}$), (1), (3), and (10) give $(\mathop{\mathrm{det}}\nolimits 𝑨)^{2} = \mathop{\mathrm{det}}\nolimits(𝑨^{\prime}𝑨) = 1$, so $\mathop{\mathrm{det}}\nolimits 𝑨 = \pm 1$.

**Note.** Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 410-423; manuscript p. 963-964.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L616-L708)

---

### Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Depends on:** Definition (A.1 identity matrix), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant)

**Statement.**
The **characteristic equation** of a $k \times k$ square matrix $𝑨$ is

$$
    \mathop{\mathrm{det}}\nolimits\left(\lambda 𝑰 _ {k}-𝑨\right)=0 .
$$

The left side is a polynomial of degree $k$ in $\lambda$ so has exactly $k$ roots, which are not necessarily distinct and may be real or complex. They are called the **latent roots**, **characteristic roots**, or **eigenvalues** of $𝑨$. If $\lambda$ is an eigenvalue of $𝑨$ then $\lambda 𝑰 _ {k}-𝑨$ is singular so there exists a non-zero vector $𝒉$ such that $\left(\lambda 𝑰 _ {k}-𝑨\right) 𝒉=0$ or

$$
    𝑨 𝒉=𝒉 \lambda .
$$

The vector $𝒉$ is called a **latent vector**, **characteristic vector**, or **eigenvector** of $𝑨$ corresponding to $\lambda$. They are typically normalized so that $𝒉^{\prime} 𝒉=1$ and thus $\lambda=𝒉^{\prime} 𝑨 𝒉$.

Set $𝑯=\left[𝒉 _ {1} \cdots 𝒉 _ {k}\right]$ and $\Lambda=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {1}, \ldots, \lambda _ {k}\right\rbrace$. A matrix expression is

$$
    𝑨𝑯=𝑯 \Lambda
$$

**Note (addendum).** Mathematical completion: Three Lean-4 clarifications (`Matrix.charpoly` in `Mathlib`; Horn and Johnson (2012, Section 1.2)): (1) *Exact degree* $k$: In `Definition (A.8 determinant)` applied to $\lambda 𝑰 _ {k} - 𝑨$, the identity permutation $\pi = \mathrm{id}$ contributes $\prod _ {i=1}^{k}(\lambda - a _ {ii}) = \lambda^{k} - (\sum _ {i=1}^{k} a _ {ii})\lambda^{k-1} + \cdots$, whereas every $\pi \ne \mathrm{id}$ moves at least two indices and thus contains at most $k - 2$ diagonal factors, so $p _ {𝑨}(\lambda) := \mathop{\mathrm{det}}\nolimits(\lambda 𝑰 _ {k} - 𝑨)$ is a monic polynomial of exact degree $k$. (2) *Complex roots and normalization*: Over $ℂ$, the Fundamental Theorem of Algebra guarantees $p _ {𝑨}(\lambda) = \prod _ {i=1}^{k}(\lambda - \lambda _ {i})$ has $k$ roots counted with algebraic multiplicity, and by item 9 of `Theorem A.1` each root $\lambda$ makes $\lambda 𝑰 _ {k} - 𝑨$ singular over $ℂ$ so $\ker(\lambda 𝑰 _ {k} - 𝑨) \ne \lbrace 𝟎\rbrace$; when $\lambda \in ℂ \setminus ℝ$ (e.g., $𝑨 = \bigl[\substack{0\cr 1}\mkern4mu \substack{-1\cr 0}\bigr]$ has $\lambda = \pm\mathrm{i}$ and $𝒉 = (1, \mp\mathrm{i})^{\prime}$), eigenvector normalization must use $𝒉^{\ast}𝒉 = 1$ ($\lambda = 𝒉^{\ast}𝑨𝒉$) rather than $𝒉^{\prime}𝒉 = 1$ (since $(1, -\mathrm{i})^{\prime}(1, -\mathrm{i}) = 0$). (3) *Matrix relation* $𝑨𝑯 = \boldsymbol{H\Lambda}$: Choosing $𝑯 = [𝒉 _ {1} \cdots 𝒉 _ {k}]$ with *linearly independent* columns requires $𝑨$ to be non-defective (diagonalizable); for defective matrices such as $𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$ ($\lambda _ {1} = \lambda _ {2} = 0$, $\dim\ker(𝑨) = 1$), $𝑨𝑯 = \boldsymbol{H\Lambda}$ holds only with repeated columns in singular $𝑯$.

**Note.** Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 427-445; manuscript p. 964.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

[Previous part](part_01.md) · [Next part](part_03.md)
