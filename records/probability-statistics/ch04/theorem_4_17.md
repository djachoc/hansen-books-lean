[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.17

**Depends on:** none

**Regime.** Deterministic finite sequence of real numbers.

**Delivers.** Scalar triangle inequality for a finite sum.

**Statement.**
**Theorem 4.17** For any real numbers $x _ {j}$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (4.4)
$$

**Proof.**
Take the case $m=2$. Observe that

$$
    \begin{aligned}
    & -\left\vert x _ {1}\right\vert \leq x _ {1} \leq\left\vert x _ {1}\right\vert \cr
    & -\left\vert x _ {2}\right\vert \leq x _ {2} \leq\left\vert x _ {2}\right\vert .
    \end{aligned}
$$

Adding, we find

$$
    -\left\vert x _ {1}\right\vert-\left\vert x _ {2}\right\vert \leq x _ {1}+x _ {2} \leq\left\vert x _ {1}\right\vert+\left\vert x _ {2}\right\vert
$$

which is (4.4) for $m=2$. For $m\gt2$, we apply (4.4) $m-1$ times.

**Note (addendum).** Mathematical completion: Holds for every integer $m \ge 1$ (`abs_sum_le_sum_abs` in `Mathlib`; `hansen_2022_econometrics :: Result (Triangle Inequality B.1)` and `hansen_2022_econometrics :: Result (Triangle Inequality B.9)`): $m = 1$ is $\vert x _ {1}\vert \le \vert x _ {1}\vert$, and the inductive step from $k$ to $k + 1$ applies the proved $m = 2$ inequality to $s _ {k} := \sum _ {j=1}^{k} x _ {j}$ and $x _ {k+1}$ via $\vert s _ {k} + x _ {k+1}\vert \le \vert s _ {k}\vert + \vert x _ {k+1}\vert \le \sum _ {j=1}^{k+1} \vert x _ {j}\vert$. Since $(\vert a\vert + \vert b\vert)^{2} - \vert a + b\vert^{2} = 2(\vert ab\vert - ab)$, equality in (4.4) holds if and only if all nonzero coordinates $x _ {j}$ share the same sign, i.e., $x _ {i}x _ {j} \ge 0$ for all $i, j \in \lbrace1, \ldots, m\rbrace$.

**Note.** Section 4.19 Triangle Inequalities. Source passage: Ch_04/Ch_04.md, lines 1094-1098; proof lines 1100-1115; manuscript p. 101.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L28-L32). Also: [`theorem_4_17_fin`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L34-L38)
