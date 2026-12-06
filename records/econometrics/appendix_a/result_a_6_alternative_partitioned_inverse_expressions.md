[Econometrics: records](../README.md) / [`appendix_a`](README.md)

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
