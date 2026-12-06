[Econometrics: records](../README.md) / [`ch02`](README.md)

### Assumption 2.1

**Depends on:** none

**Regime.** Population linear projection with finite second moments and a positive definite regressor second-moment matrix.

**Statement.**
**Assumption 2.1**

1. $𝔼\left[Y^{2}\right]\lt\infty$.
2. $𝔼\Vert X\Vert^{2}\lt\infty$.
3. $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is positive definite.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, require $Y : \Omega \to ℝ$ and $X : \Omega \to ℝ^{k}$ ($k \ge 1$) to be Borel-measurable with $Y \in L^{2}(ℙ)$ ($𝔼[Y^{2}] \lt \infty$), $X \in L^{2}(\Omega; ℝ^{k})$ ($𝔼\Vert X\Vert^{2} = \sum _ {j=1}^{k} 𝔼[X _ {j}^{2}] \lt \infty$ by linearity of expectation, since $\Vert X\Vert^{2} = \sum _ {j=1}^{k} X _ {j}^{2}$; `hansen_2022_probabilitystatistics :: Theorem 4.23` is the first-moment analogue), and symmetric matrix $𝑸 _ {XX} = 𝔼[XX^{\prime}] \in ℝ^{k \times k}$ positive definite (`Matrix.PosDef` in `Mathlib`). Note the imprecise sentence after the box saying part 3 is equivalent to "the columns of the matrix $𝑸 _ {X X}$ are linearly independent and that the matrix is invertible": for a general square matrix, invertibility is strictly weaker than positive definiteness, *but* because $𝑸 _ {X X}$ is already symmetric positive semidefinite ($c^{\prime}𝑸 _ {XX}c = 𝔼[(c^{\prime}X)^{2}] \ge 0$), all five conditions are equivalent (Horn and Johnson (2012, Corollary 7.1.7 and Observation 7.1.6)): (i) $𝑸 _ {XX} \gt 0$; (ii) $\lambda _ {\min}(𝑸 _ {XX}) \gt 0$; (iii) $\det(𝑸 _ {XX}) \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {XX}) = k$, i.e. columns of $𝑸 _ {X X}$ are linearly independent); (iv) $c^{\prime}X = 0$ $ℙ$-almost surely implies $c = 0$ (linear independence of $X _ {1}, \ldots, X _ {k}$ in $L^{2}(ℙ){}$); and (v) $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ is not contained in any proper linear hyperplane of $ℝ^{k}$.

**Note.** Section 2.18 uses the Euclidean norm for X. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 947-951; manuscript p. 34.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L81-L89)
