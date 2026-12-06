[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.11 Moore-Penrose generalized inverse of a symmetric idempotent matrix)

**Depends on:** Definition (A.6 Moore-Penrose generalized inverse), Definition (A.11 idempotent matrix)

**Regime.** Deterministic; k x k symmetric idempotent matrix A with rank r < k.

**Delivers.** Identity A^{-} = A for the Moore-Penrose generalized inverse of a symmetric idempotent matrix.

**Statement.**
If $𝑨$ is idempotent and symmetric with rank $r\lt k$ then it does not possess an inverse, but its Moore-Penrose generalized inverse takes the simple form $𝑨^{-}=𝑨$.

**Proof.**
This can be verified by checking the conditions for the Moore-Penrose generalized inverse , for example $𝑨 𝑨^{-} 𝑨=𝑨 𝑨 𝑨=𝑨$.

**Note (addendum).** Mathematical completion: Checking all four conditions of `Definition (A.6 Moore-Penrose generalized inverse)` for $𝑨 = 𝑨^{\prime} = 𝑨^{2} \in ℝ^{k \times k}$ (which also holds at $r = k$, where $𝑨 = 𝑰 _ {k}$ and $𝑨^{-} = 𝑨^{-1} = 𝑰 _ {k}$; Magnus and Neudecker (2019, Theorem 2.5)): setting $𝑿 := 𝑨$ gives (1) $𝑨𝑿𝑨 = 𝑨^{3} = 𝑨$, (2) $𝑿𝑨𝑿 = 𝑨^{3} = 𝑨 = 𝑿$, (3) $(𝑨𝑿)^{\prime} = (𝑨^{2})^{\prime} = 𝑨^{\prime} = 𝑨 = 𝑨𝑿$, and (4) $(𝑿𝑨)^{\prime} = 𝑨 = 𝑿𝑨$, so $𝑨^{-} = 𝑨$ by uniqueness. Symmetry cannot be dropped: for the non-symmetric idempotent $𝑨 = \bigl[\substack{1\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$, $𝑿 = 𝑨$ violates $(𝑨𝑿)^{\prime} = 𝑨𝑿$ since $𝑨^{\prime} \ne 𝑨$, and instead $𝑨^{-} = \bigl[\substack{1/2\cr 1/2}\mkern4mu \substack{0\cr 0}\bigr] \ne 𝑨$.

**Note.** The sentence immediately following the claim verifies the Moore-Penrose conditions. Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 522-522; proof lines 523-523; manuscript p. 966.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1318-L1330)
