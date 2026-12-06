[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.18

**Depends on:** Definition (4.18 Euclidean norm)

**Regime.** Deterministic real vector of finite dimension.

**Delivers.** Upper bound on the Euclidean norm by the sum of absolute components.

**Statement.**
**Theorem 4.18** For any vector $x=\left(x _ {1}, \ldots, x _ {m}\right)^{\prime}$

$$
    \Vert x\Vert \leq \sum _ {i=1}^{m}\left\vert x _ {i}\right\vert . \qquad (4.5)
$$

**Proof.**
Without loss of generality assume $\sum _ {i=1}^{m}\left\vert x _ {i}\right\vert=1$. This implies $\left\vert x _ {i}\right\vert \leq 1$ and thus $x _ {i}^{2} \leq\left\vert x _ {i}\right\vert$. Hence

$$
    \Vert x\Vert^{2}=\sum _ {i=1}^{m} x _ {i}^{2} \leq \sum _ {i=1}^{m}\left\vert x _ {i}\right\vert=1 .
$$

Taking the square root of the two sides completes the proof.

**Note (addendum).** Mathematical completion: Normalizing to $\sum _ {i=1}^{m} \vert x _ {i}\vert = 1$ via $\tilde{x} = x / (\sum _ {i=1}^{m} \vert x _ {i}\vert)$ requires $\sum _ {i=1}^{m} \vert x _ {i}\vert \gt 0$ ($x \ne 0$, using positive homogeneity $\Vert\tilde{x}\Vert = \Vert x\Vert / \sum _ {i=1}^{m} \vert x _ {i}\vert$); when $x = 0 \in ℝ^{m}$, $\Vert0\Vert = 0 \le 0$ holds trivially (cf. `Theorem 2.15` at $t = 1, s = 2$ and `hansen_2022_econometrics :: Result (Norm Equivalence B.20)`). Equivalently without normalization, $(\sum _ {i=1}^{m} \vert x _ {i}\vert)^{2} - \Vert x\Vert^{2} = 2\sum _ {1 \le i \lt j \le m} \vert x _ {i}\vert\thinspace\vert x _ {j}\vert \ge 0$, which shows equality in (4.5) holds if and only if at most one coordinate $x _ {i}$ is nonzero; combining with `Theorem 4.19` applied to $(\vert x _ {1}\vert, \ldots, \vert x _ {m}\vert)^{\prime}$ and $(1, \ldots, 1)^{\prime}$ gives the two-sided $\ell _ {1}\text{-}\ell _ {2}$ norm equivalence $m^{-1/2}\sum _ {i=1}^{m} \vert x _ {i}\vert \le \Vert x\Vert \le \sum _ {i=1}^{m} \vert x _ {i}\vert$ (with lower equality iff $\vert x _ {1}\vert = \cdots = \vert x _ {m}\vert$).

**Note.** Section 4.19 Triangle Inequalities. Source passage: Ch_04/Ch_04.md, lines 1117-1121; proof lines 1123-1129; manuscript p. 101.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L40-L49)
