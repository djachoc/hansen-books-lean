[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.4 partitioned sandwich covariance)

**Depends on:** Definition (7.3 asymptotic covariance matrix and sandwich form), Exercise 7.5, Definition (7.2 OLS sample moments)

**Regime.** Linear projection, partitioned regressors and nonsingular blocks in the displayed inverses.

**Delivers.** Algebraic formulas for the blocks of the asymptotic covariance matrix.

**Statement.**
In general you can show that (Exercise 7.5)

$$
    𝑽 _ {\boldsymbol{\beta}}=\left[\begin{array}{ll}
    𝑽 _ {11} & 𝑽 _ {12} \cr
    𝑽 _ {21} & 𝑽 _ {22}
    \end{array}\right] \qquad (7.13)
$$

where

$$
    \begin{aligned}
    & 𝑽 _ {11}=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝑽 _ {21}=𝑸 _ {22 \cdot 1}^{-1}\left(\Omega _ {21}-𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {11}-\Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.15)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝑽 _ {22}=𝑸 _ {22 \cdot 1}^{-1}\left(\Omega _ {22}-𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {12}-\Omega _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {12}+𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {11} 𝑸 _ {11}^{-1} 𝑸 _ {12}\right) 𝑸 _ {22 \cdot 1}^{-1} . \qquad (7.16)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "In general you can show that (Exercise 7.5)"

**Note (addendum).** Mathematical completion (omitted proof of (7.13)–(7.16) and Frisch–Waugh–Lovell representation): Assume conformal partitions of symmetric $𝑸 _ {XX} \gt 0$ and symmetric ${\Omega \ge 0}$ on $ℝ^{k _ {1}+k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$). From $𝑸 _ {22 \cdot 1}𝑸 _ {22}^{-1}𝑸 _ {21} = (𝑸 _ {22} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {12})𝑸 _ {22}^{-1}𝑸 _ {21} = 𝑸 _ {21}𝑸 _ {11}^{-1}(𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21}) = 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {11 \cdot 2}$, left-multiplying by $𝑸 _ {22 \cdot 1}^{-1}$ and right-multiplying by $𝑸 _ {11 \cdot 2}^{-1}$ gives the push-through identity $𝑸 _ {22}^{-1}𝑸 _ {21}𝑸 _ {11 \cdot 2}^{-1} = 𝑸 _ {22 \cdot 1}^{-1}𝑸 _ {21}𝑸 _ {11}^{-1}$ (confirming symmetry $(𝑸^{12})' = 𝑸^{21}$ in (2.43)). Hence the two block rows of $𝑸 _ {X X}^{-1}$ factor as $𝑳 _ {1} := 𝑸 _ {11 \cdot 2}^{-1}[𝑰 _ {k _ {1}}, -𝑸 _ {12}𝑸 _ {22}^{-1}]$ and $𝑳 _ {2} := 𝑸 _ {22 \cdot 1}^{-1}[-𝑸 _ {21}𝑸 _ {11}^{-1}, 𝑰 _ {k _ {2}}]$, while the two block columns of $𝑸 _ {X X}^{-1}$ equal $𝑳 _ {1}'$ and $𝑳 _ {2}'$. Computing $𝑽 _ {ab} = 𝑳 _ {a}\Omega 𝑳 _ {b}'$ directly yields $𝑽 _ {11} = 𝑸 _ {11 \cdot 2}^{-1}[𝑰 _ {k _ {1}}, -𝑸 _ {12}𝑸 _ {22}^{-1}]\bigl[\substack{\Omega _ {11}\cr \Omega _ {21}}\mkern4mu \substack{\Omega _ {12}\cr \Omega _ {22}}\bigr]\bigl[\substack{𝑰 _ {k _ {1}}\cr -𝑸 _ {22}^{-1}𝑸 _ {21}}\bigr]𝑸 _ {11 \cdot 2}^{-1} = 𝑸 _ {11 \cdot 2}^{-1}(\Omega _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}\Omega _ {21} - \Omega _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} + 𝑸 _ {12}𝑸 _ {22}^{-1}\Omega _ {22}𝑸 _ {22}^{-1}𝑸 _ {21})𝑸 _ {11 \cdot 2}^{-1}$ in (7.14), $𝑽 _ {21} = 𝑳 _ {2}\Omega 𝑳 _ {1}' = 𝑸 _ {22 \cdot 1}^{-1}(\Omega _ {21} - 𝑸 _ {21}𝑸 _ {11}^{-1}\Omega _ {11} - \Omega _ {22}𝑸 _ {22}^{-1}𝑸 _ {21} + 𝑸 _ {21}𝑸 _ {11}^{-1}\Omega _ {12}𝑸 _ {22}^{-1}𝑸 _ {21})𝑸 _ {11 \cdot 2}^{-1}$ in (7.15) (with $𝑽 _ {12} = 𝑽 _ {21}'$), and $𝑽 _ {22} = 𝑳 _ {2}\Omega 𝑳 _ {2}'$ in (7.16). Moreover, contrary to the remark that (7.14)–(7.16) lack a simple interpretation, defining the population Frisch–Waugh–Lovell residualized regressors $\widetilde{X} _ {1} := X _ {1} - 𝑸 _ {12}𝑸 _ {22}^{-1}X _ {2}$ and $\widetilde{X} _ {2} := X _ {2} - 𝑸 _ {21}𝑸 _ {11}^{-1}X _ {1}$ (`Theorem 2.10`, `Theorem 3.5`) gives $𝔼[\widetilde{X} _ {a}\widetilde{X} _ {a}'] = 𝑸 _ {aa \cdot \bar{a}}$ and collapses (7.14)–(7.16) to $𝑽 _ {ab} = 𝑸 _ {aa \cdot \bar{a}}^{-1}𝔼[\widetilde{X} _ {a}\widetilde{X} _ {b}'e^{2}]𝑸 _ {bb \cdot \bar{b}}^{-1}$ ($a, b \in \lbrace1, 2\rbrace$, where $\bar{a} := 3 - a$ and $\bar{b} := 3 - b$ are the complementary indices), the exact asymptotic sandwich variance of FWL partialed-out regression.

**Note.** The book defers the proof to Exercise 7.5, which is marked UNVERIFIED (an exercise posed without a solution). Section 7.4 defines the component moment matrices before (7.13). Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 349-376; manuscript p. 170.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1629-L1685)
