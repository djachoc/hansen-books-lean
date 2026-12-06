[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Triangle Inequality B.1)

**Depends on:** none

**Regime.** deterministic; arbitrary real numbers x_1, ..., x_m

**Delivers.** triangle inequality for finite sums of real numbers

**Statement.**
**Triangle Inequality**. For any real numbers $x _ {j}$,

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

**Proof.**
**Proof of Triangle Inequality (B.1)**. Take the case $m=2$. Observe that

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

which is (B.1) for $m=2$. For $m\gt2$, we apply (B.1) $m-1$ times.

**Note (addendum).** Mathematical completion: Assume an integer $m \ge 1$ and $x _ {1}, \dots, x _ {m} \in ℝ$ (`Finset.abs_sum_le_sum_abs` in `Mathlib`). The base case $m = 1$ holds with equality ($\vert x _ {1}\vert = \vert x _ {1}\vert$), the printed proof establishes $m = 2$ via $-\vert x _ {1}\vert - \vert x _ {2}\vert \le x _ {1} + x _ {2} \le \vert x _ {1}\vert + \vert x _ {2}\vert$ and $\vert u\vert \le c \iff -c \le u \le c$ ($c \ge 0$), and the inductive step from $m = k$ to $m = k + 1$ applies the $m = 2$ case to $u = \sum _ {j=1}^{k} x _ {j}$ and $v = x _ {k+1}$: $\vert\sum _ {j=1}^{k+1} x _ {j}\vert \le \vert\sum _ {j=1}^{k} x _ {j}\vert + \vert x _ {k+1}\vert \le \sum _ {j=1}^{k+1} \vert x _ {j}\vert$. Equality holds in (B.1) if and only if all nonzero summands share the same sign, i.e., $x _ {i}x _ {j} \ge 0$ for all $1 \le i, j \le m$; one also has the reverse triangle inequality $\vert\vert x _ {1}\vert - \vert x _ {2}\vert\vert \le \vert x _ {1} - x _ {2}\vert$ (`abs_abs_sub_abs_le_abs_sub`).

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 9-13; proof lines 360-375; manuscript p. 979.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L38-L42). Also: [`result_triangle_inequality_b_1_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L44-L76), [`result_triangle_inequality_b_1_eq_iff_mul_nonneg`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L78-L94)
