[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.19

**Depends on:** Definition (4.18 Euclidean norm), Theorem 4.17, Theorem 4.11

**Regime.** Deterministic pair of real vectors of the same finite dimension.

**Delivers.** Upper bound on the absolute inner product by the product of Euclidean norms.

**Statement.**
**Theorem 4.19** **Schwarz Inequality**. For any $m$-vectors $x$ and $y$

$$
    \left\vert x^{\prime} y\right\vert \leq\Vert x\Vert\Vert y\Vert . \qquad (4.6)
$$

**Referenced equations:**

$$
    \vert a b\vert=\sqrt{a^{2}} \sqrt{b^{2}} \leq \frac{a^{2}+b^{2}}{2} . \qquad (4.1)
$$

**Proof.**
Without loss of generality assume $\Vert x\Vert=1$ and $\Vert y\Vert=1$ so our goal is to show that $\left\vert x^{\prime} y\right\vert \leq 1$. By Theorem 4.17 and then applying (4.1) to $\left\vert x _ {i} y _ {i}\right\vert=\left\vert x _ {i}\right\vert\left\vert y _ {i}\right\vert$ we find

$$
    \left\vert x^{\prime} y\right\vert=\left\vert\sum _ {i=1}^{m} x _ {i} y _ {i}\right\vert \leq \sum _ {i=1}^{m}\left\vert x _ {i} y _ {i}\right\vert \leq \frac{1}{2} \sum _ {i=1}^{m} x _ {i}^{2}+\frac{1}{2} \sum _ {i=1}^{m} y _ {i}^{2}=1 .
$$

the final equality since $\Vert x\Vert=1$ and $\Vert y\Vert=1$. This is (4.6).

**Note (addendum).** Mathematical completion: Normalizing $\tilde{x} = x/\Vert x\Vert$ and $\tilde{y} = y/\Vert y\Vert$ to $\Vert\tilde{x}\Vert = \Vert\tilde{y}\Vert = 1$ (`abs_real_inner_le_norm` in `Mathlib`; Bass (2024, Theorem 19.2), Horn and Johnson (2012, Theorem 5.1.4), Magnus and Neudecker (2019, Theorem 11.1), `hansen_2022_econometrics :: Result (Schwarz Inequality B.12)`) requires $x \ne 0$ and $y \ne 0$; if $x = 0$ or $y = 0$, both $\vert x^{\prime}y\vert$ and $\Vert x\Vert\thinspace\Vert y\Vert$ equal ${0}$ so (4.6) holds directly. By Lagrange's identity $\Vert x\Vert^{2}\Vert y\Vert^{2} - (x^{\prime}y)^{2} = \sum _ {1 \le i \lt j \le m} (x _ {i}y _ {j} - x _ {j}y _ {i})^{2} \ge 0$, equality $\vert x^{\prime}y\vert = \Vert x\Vert\thinspace\Vert y\Vert$ holds if and only if $x$ and $y$ are linearly dependent ($x = 0$ or $y = \lambda x$ for some $\lambda \in ℝ$, with signed equality $x^{\prime}y = \Vert x\Vert\thinspace\Vert y\Vert$ iff $x = 0$ or $y = \lambda x$ with ${\lambda \ge 0}$).

**Note.** The proof uses the scalar inequality (4.1) from the proof of Theorem 4.11. Section 4.19 Triangle Inequalities. Source passage: Ch_04/Ch_04.md, lines 1131-1135; proof lines 1137-1143; manuscript p. 101.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L51-L55). Also: [`theorem_4_19_sum`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L57-L66)
