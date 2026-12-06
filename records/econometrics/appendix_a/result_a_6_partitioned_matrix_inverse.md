[Econometrics: records](../README.md) / [`appendix_a`](README.md)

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
