[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.20

**Depends on:** Definition (4.18 Euclidean norm), Theorem 4.19

**Regime.** Deterministic pair of real vectors of the same finite dimension.

**Delivers.** Triangle inequality for the Euclidean norm.

**Statement.**
**Theorem 4.20** For any $m$-vectors $x$ and $y$

$$
    \Vert x+y\Vert \leq\Vert x\Vert+\Vert y\Vert . \qquad (4.7)
$$

**Referenced equations:**

$$
    \left\vert x^{\prime} y\right\vert \leq\Vert x\Vert\Vert y\Vert . \qquad (4.6)
$$

**Proof.**
We apply (4.6)

$$
    \begin{aligned}
    \Vert x+y\Vert^{2} & =x^{\prime} x+2 x^{\prime} y+y^{\prime} y \cr
    & \leq\Vert x\Vert^{2}+2\Vert x\Vert\Vert y\Vert+\Vert y\Vert^{2} \cr
    & =(\Vert x\Vert+\Vert y\Vert)^{2} .
    \end{aligned}
$$

Taking the square root of the two sides completes the proof.

**Note (addendum).** Mathematical completion: The inequality step (`norm_add_le` in `Mathlib`; Bass (2024, Proposition 19.3), Horn and Johnson (2012, Definition 5.1.1), `hansen_2022_econometrics :: Result (Triangle Inequality B.14)`) uses $x^{\prime}y \le \vert x^{\prime}y\vert \le \Vert x\Vert\thinspace\Vert y\Vert$ from `Theorem 4.19`, and taking square roots preserves order because $\Vert x + y\Vert \ge 0$, $\Vert x\Vert + \Vert y\Vert \ge 0$, and $t \mapsto \sqrt{t}$ is strictly increasing on $[0, \infty)$ (likewise giving the reverse triangle inequality $\vert\Vert x\Vert - \Vert y\Vert\vert \le \Vert x - y\Vert$; Horn and Johnson (2012, Lemma 5.1.2)). Equality $\Vert x + y\Vert = \Vert x\Vert + \Vert y\Vert$ holds if and only if $x^{\prime}y = \Vert x\Vert\thinspace\Vert y\Vert$, i.e., $x = 0$ or $y = \lambda x$ for some ${\lambda \ge 0}$.

**Note.** Section 4.19 Triangle Inequalities. Source passage: Ch_04/Ch_04.md, lines 1145-1149; proof lines 1151-1161; manuscript p. 101.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L68-L72)
