[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.12

**Depends on:** none

**Statement.**
**Definition A.12** A function $f(x)$ is **continuous** at $x=c$ if for all ${\epsilon\gt0}$ there is some ${\delta\gt0}$ such that $\Vert x-c\Vert \leq \delta$ implies $\Vert f(x)-f(c)\Vert \leq \epsilon$.

**Note (addendum).** Mathematical completion: For a function $f : D \to ℝ^{m}$ on a subset $D \subseteq ℝ^{k}$ and a point $c \in D$ (with $\Vert\cdot\Vert$ denoting the Euclidean norm on $ℝ^{k}$ and $ℝ^{m}$, reducing to $\vert\cdot\vert$ when $k = m = 1$; `ContinuousWithinAt f D c` in `Mathlib`, Magnus and Neudecker (2019, Definition 5.1) and Rudin (1976, Definition 4.5)), the implication must be quantified over $x \in D$ satisfying $\Vert x - c\Vert \le \delta$; this subspace restriction is essential when $c$ is a boundary point of $D$, such as $c \in \lbrace a, b\rbrace$ for continuity on a closed interval $D = [a, b]$ in `Theorem A.14` and `Theorem A.16` (where continuity on compact $D$ implies boundedness, attainment of extrema, and uniform continuity; Bass (2024, Proposition 1.2) and Davidson (1994, Theorem 2.19)). Replacing the weak inequalities $\Vert x - c\Vert \le \delta$ and $\Vert f(x) - f(c)\Vert \le \epsilon$ by strict inequalities $\lt$ yields an equivalent definition.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 124-124; manuscript p. 374.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (4) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
