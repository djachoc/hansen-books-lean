[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.13 rotational non-identification of factor loadings and factors)

**Depends on:** Definition (11.13 factor model)

**Regime.** Multiple factor model X = Lambda F + u with E[F F'] = I_r and any r x r orthogonal matrix G (G G' = G' G = I_r).

**Delivers.** Observational equivalence of (Lambda, F) and rotated pair (Lambda G, G' F).

**Statement.**
The factor loadings $\Lambda$ and factors $F$ are not separately identified.

**Proof.**
To see this, notice that if you replace $(\Lambda, F)$ with $\Lambda^{\ast}=\Lambda 𝑮$ and $F^{\ast}=𝑮^{\prime} F$ where $𝑮$ is $r \times r$ and orthonormal then the regression model is identical.

**Note (addendum).** Mathematical completion: For any orthogonal matrix $𝑮 \in O(r)$ ($𝑮^{\prime}𝑮 = 𝑮𝑮^{\prime} = 𝑰 _ {r}$; note that even for $r = 1$, $O(1) = \lbrace\pm 1\rbrace$ gives sign non-identification $(-\lambda, -F)$, while for $r \ge 2$, $\dim O(r) = r(r - 1)/2 \ge 1$ gives a continuum of rotations), setting $\Lambda^{\ast} := \Lambda 𝑮$ and $F^{\ast} := 𝑮^{\prime}F$ preserves *all* defining conditions of `Definition (11.13 factor model)` simultaneously: $\Lambda^{\ast}F^{\ast} + u = \Lambda 𝑮𝑮^{\prime}F + u = \Lambda F + u = X$, $𝔼[F^{\ast}] = 𝑮^{\prime}𝔼[F] = 0$, $𝔼[F^{\ast}F^{\ast\prime}] = 𝑮^{\prime}𝔼[FF^{\prime}]𝑮 = 𝑮^{\prime}𝑰 _ {r}𝑮 = 𝑰 _ {r}$, $𝔼[F^{\ast}u^{\prime}] = 𝑮^{\prime}𝔼[Fu^{\prime}] = 0$, $\Lambda^{\ast}\Lambda^{\ast\prime} + \Psi = \Lambda 𝑮𝑮^{\prime}\Lambda^{\prime} + \Psi = \Sigma$, and if $F \sim \mathrm{N} _ {r}(0, 𝑰 _ {r})$ then $F^{\ast} \sim \mathrm{N} _ {r}(0, 𝑰 _ {r})$ (`Theorem 5.2`). Eliminating rotational ambiguity requires $r(r - 1)/2$ constraints plus $r$ column-sign conventions (such as $\Lambda^{\prime}\Psi^{-1}\Lambda$ diagonal with strictly descending positive diagonal entries, or $\Lambda _ {1:r, 1:r}$ lower triangular with strictly positive diagonal), after first ensuring $(\Lambda\Lambda^{\prime}, \Psi)$ is identified from $\Sigma$ (e.g. via the row-deletion rank condition of Anderson and Rubin (1956)).

**Note.** The immediately following sentence verifies that Lambda^* F^* = (Lambda G)(G' F) = Lambda F while preserving orthonormality. Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 921-921; proof lines 922-922; manuscript p. 324.

**Note (references).** (1) Anderson, Theodore W. and Herman Rubin (1956): “Statistical inference in factor analysis,” in Jerzy Neyman (editor) *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, Volume 5, 111-150, University of California Press. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L2283-L2312). Also: [`result_11_13_rotational_non_identification_factor_normalization`](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L2314-L2367)
