[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Norm Monotonicity B.8)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.15

**Regime.** deterministic; exponents 0 < t <= s; arbitrary real numbers x_1, ..., x_m

**Delivers.** monotonicity (decreasing in s) of finite-sum ell_s quasi-norms and norms

**Statement.**
**Norm Monotonicity**. If $0\lt t \leq s$, and any real numbers $x _ {j}$,

$$
    \left\vert\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{s}\right\vert^{1 / s} \leq\left\vert\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{t}\right\vert^{1 / t} . \qquad (\text{B.8})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.15."

**Note (addendum).** Mathematical completion (omitted proof of $\ell _ {p}$ monotonicity): Assume $m \ge 1$, $x _ {1}, \dots, x _ {m} \in ℝ$, and $0 \lt t \le s \lt \infty$ (the outer absolute value bars in (B.8) are redundant since $\sum _ {j=1}^{m} \vert x _ {j}\vert^{p} \ge 0$; note also that $\Vert 𝒙\Vert _ {p} := (\sum _ {j=1}^{m} \vert x _ {j}\vert^{p})^{1/p}$ is a true norm only for $p \ge 1$ and a quasi-norm for $0 \lt p \lt 1$; cf. `hansen_2022_probabilitystatistics :: Theorem 2.15`). *Proof*: Set $r := t/s \in (0, 1]$ and $y _ {j} := \vert x _ {j}\vert^{s} \ge 0$ for $j = 1, \dots, m$. Applying `Result (Loève's cr Inequality B.5)` (display (B.5)) to $y _ {1}, \dots, y _ {m}$ with exponent $r \in (0, 1]$ yields $(\sum _ {j=1}^{m} \vert x _ {j}\vert^{s})^{t/s} = (\sum _ {j=1}^{m} y _ {j})^{r} \le \sum _ {j=1}^{m} y _ {j}^{r} = \sum _ {j=1}^{m} \vert x _ {j}\vert^{t}$. Raising both nonnegative sides to the power $1/t \gt 0$ gives $(\sum _ {j=1}^{m} \vert x _ {j}\vert^{s})^{1/s} \le (\sum _ {j=1}^{m} \vert x _ {j}\vert^{t})^{1/t}$, proving (B.8) (and taking $s \to \infty$ gives $\max _ {1 \le j \le m} \vert x _ {j}\vert \le (\sum _ {j=1}^{m} \vert x _ {j}\vert^{t})^{1/t}$). When $0 \lt t \lt s$, equality holds in (B.8) if and only if at most one coordinate $x _ {j}$ is nonzero. In contrast to probability spaces (`Result (Lyapunov's Inequality B.35)`), the inequality reverses for averages: $(m^{-1}\sum _ {j=1}^{m} \vert x _ {j}\vert^{t})^{1/t} \le (m^{-1}\sum _ {j=1}^{m} \vert x _ {j}\vert^{s})^{1/s}$.

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 55-59; manuscript p. 980.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L208-L214). Also: [`result_norm_monotonicity_b_8_rpow_sum_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L216-L263), [`result_norm_monotonicity_b_8_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L265-L291)
