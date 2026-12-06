[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.15

**Depends on:** Theorem 2.14

**Regime.** Deterministic real inputs and exponents satisfying 0 < t ≤ s.

**Delivers.** Monotonicity of finite sums of absolute powers raised to their reciprocal powers.

**Statement.**
**Theorem 2.15** **Norm Monotonicity**. If $0\lt t \leq s$, for any real numbers $x _ {j}$

$$
    \left\vert\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{s}\right\vert^{1 / s} \leq\left\vert\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{t}\right\vert^{1 / t} . \qquad (2.7)
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (2.4)
$$

**Proof.**
Set $y _ {j}=\left\vert x _ {j}\right\vert^{s}$ and $r=t / s \leq 1$. The $c _ {r}$ inequality (2.4) implies $\left\vert\sum _ {j=1}^{m} y _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert y _ {j}\right\vert^{r}$ or

$$
    \left\vert\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{s}\right\vert^{t / s} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{t} .
$$

Raising both sides to the power ${1} / t$ yields (2.7).

**Note (addendum).** Mathematical completion: Applying Theorem 2.14 (with $0 \lt r := t/s \le 1$ and $c _ {r} = 1$) to $y _ {j} := \vert x _ {j}\vert^{s} \ge 0$ gives $(\sum _ {j=1}^{m}\vert x _ {j}\vert^{s})^{t/s} \le \sum _ {j=1}^{m}\vert x _ {j}\vert^{t}$, and raising both nonnegative sides to $1/t \gt 0$ yields (2.7) for all $0 \lt t \le s$ and $m \ge 1$ without dividing by $\sum _ {j=1}^{m}\vert x _ {j}\vert^{s}$ (companion `hansen_2022_econometrics :: Result (Norm Monotonicity B.8)`). Note on terminology: $\Vert x\Vert _ {p} := (\sum _ {j=1}^{m}\vert x _ {j}\vert^{p})^{1/p}$ (written with redundant outer absolute-value bars around a nonnegative sum in (2.7)) is a genuine norm on $ℝ^{m}$ only for $p \ge 1$ (`hansen_2022_econometrics :: Result (Minkowski's Inequality B.13)`), whereas for $0 \lt p \lt 1$ it is only a *quasi-norm* violating the triangle inequality (e.g., for $m = 2$ and $p = 1/2$, $\Vert(1, 0) + (0, 1)\Vert _ {1/2} = 4 \gt 2 = \Vert(1, 0)\Vert _ {1/2} + \Vert(0, 1)\Vert _ {1/2}$).

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 972-976; proof lines 978-984; manuscript p. 45.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L224-L245)
