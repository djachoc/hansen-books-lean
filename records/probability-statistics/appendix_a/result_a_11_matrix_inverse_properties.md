[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.11 matrix inverse properties)

**Depends on:** Definition (A.11 transpose), Definition (A.11 conformable matrices and matrix product), Definition (A.11 nonsingular matrix), Definition (A.11 matrix inverse)

**Regime.** deterministic; non-singular k x k matrices A and C

**Delivers.** transpose-inverse commutation and reverse-order product inverse identities

**Statement.**
For non-singular $𝑨$ and $𝑪$, some useful properties include

$$
    \begin{aligned}
    \left(𝑨^{-1}\right)^{\prime} & =\left(𝑨^{\prime}\right)^{-1} \cr
    (𝑨𝑪)^{-1} & =𝑪^{-1} 𝑨^{-1} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of matrix inverse properties): Assume $𝑨, 𝑪 \in ℝ^{k \times k}$ are nonsingular square matrices of the same dimension $k \ge 1$ (`Matrix.transpose_nonsing_inv` and `Matrix.mul_inv_rev` in `Mathlib`; Horn and Johnson (2012, Section 0.5) and companion `hansen_2022_econometrics :: Result (A.6 basic properties of matrix inverses)`). *Proof* via uniqueness of the inverse (`Definition (A.11 matrix inverse)`) and associativity/transposition (`Definition (A.11 conformable matrices and matrix product)`): (1) Transposing $𝑨𝑨^{-1} = 𝑰 _ {k} = 𝑨^{-1}𝑨$ gives $(𝑨^{-1})^{\prime}𝑨^{\prime} = 𝑰 _ {k}^{\prime} = 𝑰 _ {k} = 𝑨^{\prime}(𝑨^{-1})^{\prime}$; hence $𝑨^{\prime}𝒄 = 𝟎 \implies 𝒄 = (𝑨^{-1})^{\prime}𝑨^{\prime}𝒄 = 𝟎$, so $𝑨^{\prime}$ is nonsingular (`Definition (A.11 nonsingular matrix)`) with unique inverse $(𝑨^{\prime})^{-1} = (𝑨^{-1})^{\prime}$ (in particular, if $𝑨 = 𝑨^{\prime}$ is symmetric, then $𝑨^{-1}$ is symmetric). (2) Associativity gives $(𝑨𝑪)(𝑪^{-1}𝑨^{-1}) = 𝑨(𝑪𝑪^{-1})𝑨^{-1} = 𝑰 _ {k}$ and $(𝑪^{-1}𝑨^{-1})(𝑨𝑪) = 𝑪^{-1}(𝑨^{-1}𝑨)𝑪 = 𝑰 _ {k}$; hence $𝑨𝑪𝒙 = 𝟎 \implies 𝒙 = 𝑪^{-1}𝑨^{-1}𝑨𝑪𝒙 = 𝟎$, so $𝑨𝑪$ is nonsingular with unique inverse $(𝑨𝑪)^{-1} = 𝑪^{-1}𝑨^{-1}$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 460-467; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L41-L47)
