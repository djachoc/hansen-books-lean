[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.19

**Depends on:** Definition 4.17

**Statement.**
**Definition 4.19** When $F(x)$ is continuous and differentiable its **joint density** $f(x)$ equals

$$
    f(x)=\frac{\partial^{m}}{\partial x _ {1} \cdots \partial x _ {m}} F(x) .
$$

**Note (addendum).** Mathematical completion: Existence of a joint density $f \in L^{1}(ℝ^{m})$ ($f \ge 0$, $\int _ {ℝ^{m}} f(x)\thinspace dx = 1$) requires absolute continuity $ℙ _ {X} \ll \lambda _ {m}$ (`MeasureTheory.Measure.AbsolutelyContinuous` in `Mathlib`; Bass (2024, Theorem 13.4)), i.e., $F(x) = \int _ {-\infty}^{x _ {1}}\cdots\int _ {-\infty}^{x _ {m}} f(u _ {1}, \ldots, u _ {m})\thinspace du _ {m}\cdots du _ {1}$ for all $x \in ℝ^{m}$ (Magnus and Neudecker (2019, Definition (Eq. 12.3))); the displayed $m$-th order mixed partial derivative holds wherever $F \in C^{m}$ near $x$ (with differentiation order immaterial by Clairaut's theorem; Rudin (1976, Theorem 9.41)) and $\lambda _ {m}$-almost everywhere for general $f \in L^{1}(ℝ^{m})$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1175-1179; manuscript p. 102.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
