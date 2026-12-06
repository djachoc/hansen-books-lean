[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.11 matrix inverse)

**Depends on:** Definition (A.11 identity matrix), Definition (A.11 conformable matrices and matrix product), Definition (A.11 nonsingular matrix)

**Statement.**
If a square $k \times k$ matrix $𝑨$ is nonsingular then there exists a unique $k \times k$ matrix $𝑨^{-1}$ called the **inverse** of $𝑨$ which satisfies

$$
    𝑨 𝑨^{-1}=𝑨^{-1} 𝑨=𝑰 _ {k} .
$$

**Note (addendum).** Mathematical completion: Existence and uniqueness of a two-sided inverse from trivial kernel ($\ker(𝑨) = \lbrace 𝟎\rbrace$ in `Definition (A.11 nonsingular matrix)`, equivalently $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$; `Matrix.inv` with `Matrix.mul_nonsing_inv` and `Matrix.nonsing_inv_mul` in `Mathlib`, Horn and Johnson (2012, Section 0.5), and companion `hansen_2022_econometrics :: Definition (A.6 matrix rank nonsingularity and inverse)`) is a finite-dimensional theorem (on infinite-dimensional $\ell^{2}(ℕ)$, the right shift has trivial kernel without being surjective): because $𝒙 \mapsto {𝑨𝒙}$ is linear from $ℝ^{k}$ to $ℝ^{k}$ with $\dim \ker(𝑨) = 0$, the Rank–Nullity Theorem gives $\dim \mathop{\mathrm{im}}\nolimits(𝑨) = k - 0 = k$, so $𝒙 \mapsto {𝑨𝒙}$ is surjective; solving $𝑨𝒃 _ {j} = 𝒆 _ {j}$ for the $k$ standard basis vectors and setting $𝑩 := [𝒃 _ {1} \cdots 𝒃 _ {k}] \in ℝ^{k \times k}$ yields $𝑨𝑩 = 𝑰 _ {k}$. Then $𝑨(𝑩𝑨 - 𝑰 _ {k}) = (𝑨𝑩)𝑨 - 𝑨 = 𝟎$, and $\ker(𝑨) = \lbrace 𝟎\rbrace$ column-by-column forces $𝑩𝑨 = 𝑰 _ {k}$; if $\widetilde{𝑩}𝑨 = 𝑰 _ {k}$ as well, then $\widetilde{𝑩} = \widetilde{𝑩}(𝑨𝑩) = (\widetilde{𝑩}𝑨)𝑩 = 𝑩$, proving uniqueness of $𝑨^{-1} := 𝑩$. For a ${2 \times 2}$ block matrix $𝑴 = \bigl[\substack{𝑨 _ {11}\cr 𝑨 _ {21}}\mkern4mu \substack{𝑨 _ {12}\cr 𝑨 _ {22}}\bigr]$ with nonsingular pivot $𝑨 _ {11}$ and nonsingular Schur complement $𝑺 := 𝑨 _ {22} - 𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12}$, direct block multiplication verifies the **partitioned inverse** $𝑴^{-1} = \bigl[\substack{𝑨 _ {11}^{-1} + 𝑨 _ {11}^{-1}𝑨 _ {12}𝑺^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}\cr -𝑺^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}}\mkern4mu \substack{-𝑨 _ {11}^{-1}𝑨 _ {12}𝑺^{-1}\cr 𝑺^{-1}}\bigr]$ (Horn and Johnson (2012, Section 0.7.3); `hansen_2022_econometrics :: Result (A.6 partitioned matrix inverse)`, used in conditional normal distributions `Theorem 5.14`) and the **Sherman–Morrison–Woodbury identity** $(𝑨 + 𝑼𝑪𝑽^{\prime})^{-1} = 𝑨^{-1} - 𝑨^{-1}𝑼(𝑪^{-1} + 𝑽^{\prime}𝑨^{-1}𝑼)^{-1}𝑽^{\prime}𝑨^{-1}$ whenever $𝑨 \in ℝ^{k \times k}$, $𝑪 \in ℝ^{m \times m}$, and $𝑪^{-1} + 𝑽^{\prime}𝑨^{-1}𝑼 \in ℝ^{m \times m}$ are nonsingular (Horn and Johnson (2012, Section 0.7.4); `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)` and `hansen_2022_econometrics :: Result (A.6 Sherman-Morrison formula)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 454-458; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
