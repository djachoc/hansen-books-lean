[Econometrics: records](../README.md) / [`appendix_b`](../appendix_b.md) / part 1 of 5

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

---

### Result (Jensen's Inequality B.2)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.12

**Regime.** deterministic; convex (or concave) function g: R -> R; non-negative weights a_j summing to 1; real numbers x_j

**Delivers.** discrete Jensen's inequality for weighted and unweighted averages of real numbers

**Statement.**
**Jensen's Inequality**. If $g(\cdot): ℝ \rightarrow ℝ$ is convex, then for any non-negative weights $a _ {j}$ such that $\sum _ {j=1}^{m} a _ {j}=1$, and any real numbers $x _ {j}$,

$$
    g\left(\sum _ {j=1}^{m} a _ {j} x _ {j}\right) \leq \sum _ {j=1}^{m} a _ {j} g\left(x _ {j}\right) . \qquad (\text{B.2})
$$

In particular, setting $a _ {j}=1 / m$, then

$$
    g\left(\frac{1}{m} \sum _ {j=1}^{m} x _ {j}\right) \leq \frac{1}{m} \sum _ {j=1}^{m} g\left(x _ {j}\right) . \qquad (\text{B.3})
$$

If $g(\cdot): ℝ \rightarrow ℝ$ is concave then the inequalities in (B.2) and (B.3) are reversed.

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.12."

**Note (addendum).** Mathematical completion (omitted proof of discrete Jensen's inequality): Assume $m \ge 1$, real numbers $x _ {1}, \dots, x _ {m} \in I$ lying in a convex interval $I \subseteq ℝ$, weights $a _ {1}, \dots, a _ {m} \ge 0$ with $\sum _ {j=1}^{m} a _ {j} = 1$, and $g : I \to ℝ$ convex (`ConvexOn.map_sum_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.12`). *Proof* (by induction on $m$): For $m = 1$, $a _ {1} = 1$ gives $g(x _ {1}) \le g(x _ {1})$. For $m = 2$, the definition of convexity on $I$ with $a _ {2} = 1 - a _ {1} \in [0, 1]$ directly gives $g(a _ {1}x _ {1} + a _ {2}x _ {2}) \le a _ {1}g(x _ {1}) + a _ {2}g(x _ {2})$. Suppose (B.2) holds for $m - 1 \ge 2$ points, and consider $m$ points. If $a _ {m} = 1$, then $a _ {1} = \dots = a _ {m-1} = 0$ and both sides equal $g(x _ {m})$. If $a _ {m} \lt 1$, set $s := 1 - a _ {m} = \sum _ {j=1}^{m-1} a _ {j} \in (0, 1]$ and $\tilde{a} _ {j} := a _ {j}/s \ge 0$ ($1 \le j \le m - 1$), so $\sum _ {j=1}^{m-1} \tilde{a} _ {j} = 1$ and $\bar{y} := \sum _ {j=1}^{m-1} \tilde{a} _ {j}x _ {j} \in I$ by convexity of $I$. Applying the two-point case to $(s, a _ {m})$ at $(\bar{y}, x _ {m})$ and then the $(m - 1)$-point induction hypothesis to $(\tilde{a} _ {j}, x _ {j}) _ {j=1}^{m-1}$ yields $g(\sum _ {j=1}^{m} a _ {j}x _ {j}) = g(s\bar{y} + a _ {m}x _ {m}) \le s g(\bar{y}) + a _ {m}g(x _ {m}) \le s\sum _ {j=1}^{m-1} \tilde{a} _ {j}g(x _ {j}) + a _ {m}g(x _ {m}) = \sum _ {j=1}^{m} a _ {j}g(x _ {j})$, proving (B.2). Specializing to $a _ {j} = 1/m$ yields (B.3), and if $g$ is concave on $I$, then $-g$ is convex, so (B.2) for $-g$ reverses both inequalities. If $g$ is strictly convex on $I$, equality holds in (B.2) if and only if $x _ {j}$ is constant across $\lbrace j : a _ {j} \gt 0\rbrace$. Convexity cannot be dropped: for $g(x) = x^{3}$ on $ℝ$, $x _ {1} = -2, x _ {2} = 1$, and $a _ {1} = a _ {2} = 1/2$, $g(-1/2) = -1/8 \gt -7/2 = \frac{1}{2}g(-2) + \frac{1}{2}g(1)$.

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 15-27; manuscript p. 979.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L136-L144). Also: [`result_jensen_s_inequality_b_strict_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L146-L156)

---

### Result (Geometric Mean Inequality B.4)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.13

**Regime.** deterministic; non-negative weights a_j summing to 1; non-negative real numbers x_j

**Delivers.** weighted arithmetic-geometric mean inequality

**Statement.**
**Geometric Mean Inequality**. For any non-negative real weights $a _ {j}$ such that $\sum _ {j=1}^{m} a _ {j}=1$, and any non-negative real numbers $x _ {j}$,

$$
    x _ {1}^{a _ {1}} x _ {2}^{a _ {2}} \cdots x _ {m}^{a _ {m}} \leq \sum _ {j=1}^{m} a _ {j} x _ {j} . \qquad (\text{B.4})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.13."

**Note (addendum).** Mathematical completion (omitted proof of weighted AM-GM inequality): Assume $m \ge 1$, $x _ {1}, \dots, x _ {m} \ge 0$, and $a _ {1}, \dots, a _ {m} \ge 0$ with $\sum _ {j=1}^{m} a _ {j} = 1$, adopting the standard convention $0^{0} := 1$ whenever $x _ {j} = 0$ and $a _ {j} = 0$ (`Real.geom_mean_le_arith_mean_weighted` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.13`). *Proof*: Let $J _ {+} := \lbrace j \in \lbrace1, \dots, m\rbrace : a _ {j} \gt 0\rbrace$, which is nonempty since $\sum _ {j=1}^{m} a _ {j} = 1$, and note that $\prod _ {j=1}^{m} x _ {j}^{a _ {j}} = \prod _ {j \in J _ {+}} x _ {j}^{a _ {j}}$ and $\sum _ {j=1}^{m} a _ {j}x _ {j} = \sum _ {j \in J _ {+}} a _ {j}x _ {j}$. If $x _ {j _ {0}} = 0$ for some $j _ {0} \in J _ {+}$, then $x _ {j _ {0}}^{a _ {j _ {0}}} = 0$, so $\prod _ {j \in J _ {+}} x _ {j}^{a _ {j}} = 0 \le \sum _ {j \in J _ {+}} a _ {j}x _ {j}$. Otherwise $x _ {j} \gt 0$ for all $j \in J _ {+}$; since $g(u) := -\log u$ is strictly convex on $I = (0, \infty)$ ($g^{\prime\prime}(u) = u^{-2} \gt 0$), applying `Result (Jensen's Inequality B.2)` to $\lbrace x _ {j} : j \in J _ {+}\rbrace$ with weights $\lbrace a _ {j} : j \in J _ {+}\rbrace$ gives $-\log(\sum _ {j \in J _ {+}} a _ {j}x _ {j}) \le \sum _ {j \in J _ {+}} a _ {j}(-\log x _ {j}) = -\log(\prod _ {j \in J _ {+}} x _ {j}^{a _ {j}})$, and exponentiating via strict monotonicity of $\exp$ yields $\prod _ {j=1}^{m} x _ {j}^{a _ {j}} \le \sum _ {j=1}^{m} a _ {j}x _ {j}$. When $x _ {j} \gt 0$ for all $j \in J _ {+}$, strict convexity of $-\log$ implies equality in (B.4) if and only if $x _ {j}$ takes a single common value across all $j \in J _ {+}$ (and if some $j \in J _ {+}$ has $x _ {j} = 0$, equality holds iff $x _ {j} = 0$ for every $j \in J _ {+}$). Nonnegativity $x _ {j} \ge 0$ is essential: for $x _ {1} = -1, x _ {2} = 1$ and $a _ {1} = a _ {2} = 1/2$, $(-1)^{1/2}$ is not real.

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 29-33; manuscript p. 979.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L158-L164). Also: [`result_geometric_mean_inequality_b_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L166-L173)

---

### Result (Loève's cr Inequality B.5)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.14

**Regime.** deterministic; arbitrary real numbers x_1, ..., x_m; exponent r > 0 (0 < r <= 1 in (B.5) and r >= 1 in (B.6))

**Delivers.** power-of-sum inequality for m real numbers and its two-term C_r specialization

**Statement.**
**Loève's** $c _ {r}$ **Inequality**. For any real numbers $x _ {j}$, and any $0\lt r \leq 1$,

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (\text{B.5})
$$

and if $r \geq 1$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq m^{r-1} \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} . \qquad (\text{B.6})
$$

For the important special case $m=2$ we can combine these two inequalities as

$$
    \vert a+b\vert^{r} \leq C _ {r}\left(\vert a\vert^{r}+\vert b\vert^{r}\right) \qquad (\text{B.7})
$$

where $C _ {r}=\max \left[1,2^{r-1}\right]$.

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.14."

**Note (addendum).** Mathematical completion (omitted proof of Loève's $c _ {r}$ inequality): Assume an integer $m \ge 1$ and real numbers $x _ {1}, \dots, x _ {m} \in ℝ$ (with $0^{r} = 0$ for $r \gt 0$; cf. `hansen_2022_probabilitystatistics :: Theorem 2.14` and Davidson (1994, Theorem 9.28)). *Proof*: By `Result (Triangle Inequality B.1)` and monotonicity of $u \mapsto u^{r}$ on $[0, \infty)$ for $r \gt 0$, $\vert\sum _ {j=1}^{m} x _ {j}\vert^{r} \le S^{r}$ where $S := \sum _ {j=1}^{m} \vert x _ {j}\vert \ge 0$. (i) Suppose $0 \lt r \le 1$. If $S = 0$, both sides of (B.5) equal ${0}$. If $S \gt 0$, set $b _ {j} := \vert x _ {j}\vert/S \in [0, 1]$; since $1 - r \ge 0$ implies $b _ {j} = b _ {j}^{r}b _ {j}^{1-r} \le b _ {j}^{r}$ for every $b _ {j} \in [0, 1]$, summing over $j = 1, \dots, m$ yields $1 = \sum _ {j=1}^{m} b _ {j} \le \sum _ {j=1}^{m} b _ {j}^{r} = S^{-r}\sum _ {j=1}^{m} \vert x _ {j}\vert^{r}$, whence $\vert\sum _ {j=1}^{m} x _ {j}\vert^{r} \le S^{r} \le \sum _ {j=1}^{m} \vert x _ {j}\vert^{r}$, proving (B.5). (ii) Suppose $r \ge 1$. On $I = [0, \infty)$, $g(u) := u^{r}$ is convex ($g^{\prime\prime}(u) = r(r-1)u^{r-2} \ge 0$ for $u \gt 0$, continuous at ${0}$; note $u \mapsto u^{r}$ need not be convex on $ℝ$, so `Result (Jensen's Inequality B.2)` must be applied to $\vert x _ {j}\vert \ge 0$). Applying (B.3) to $\vert x _ {1}\vert, \dots, \vert x _ {m}\vert \in [0, \infty)$ gives $(m^{-1}\sum _ {j=1}^{m} \vert x _ {j}\vert)^{r} \le m^{-1}\sum _ {j=1}^{m} \vert x _ {j}\vert^{r}$, so $\vert\sum _ {j=1}^{m} x _ {j}\vert^{r} \le S^{r} \le m^{r-1}\sum _ {j=1}^{m} \vert x _ {j}\vert^{r}$, proving (B.6). Setting $m = 2$ in (B.5)–(B.6) yields $\vert a + b\vert^{r} \le C _ {r}(\vert a\vert^{r} + \vert b\vert^{r})$ with $C _ {r} = 1$ for $0 \lt r \le 1$ and $C _ {r} = 2^{r-1}$ for $r \gt 1$, i.e., $C _ {r} = \max[1, 2^{r-1}]$ in (B.7). The factor $m^{r-1}$ for $r \gt 1$ is sharp and cannot be replaced by ${1}$: at $x _ {1} = \dots = x _ {m} = 1$ and $r = 2$, $m^{2} \gt m$ for all $m \ge 2$.

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 35-53; manuscript p. 979-980.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L197-L206)

---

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

---

### Result (Triangle Inequality B.9)

**Depends on:** Result (Loève's cr Inequality B.5)

**Regime.** deterministic; vector a in R^m

**Delivers.** Euclidean norm bounded above by ell_1 sum of absolute coordinates

**Statement.**
**Triangle Inequality**. If $𝒂=\left(a _ {1}, \ldots, a _ {m}\right)^{\prime}$,

$$
    \Vert 𝒂\Vert \leq \sum _ {j=1}^{m}\left\vert a _ {j}\right\vert . \qquad (\text{B.9})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (\text{B.5})
$$

**Proof.**
**Proof of Triangle Inequality (B.9)**. Apply the $c _ {r}$ inequality (B.5) with $r=1 / 2$ to find

$$
    \Vert 𝒂\Vert=\left\vert\sum _ {j=1}^{m} \mkern0mu a _ {j}^{2}\right\vert^{1 / 2} \leq \sum _ {j=1}^{m}\left\vert a _ {j}\right\vert .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝒂 = (a _ {1}, \dots, a _ {m})^{\prime} \in ℝ^{m}$; (B.9) is the $t = 1, s = 2$ specialization $\Vert 𝒂\Vert _ {2} \le \Vert 𝒂\Vert _ {1}$ of `Result (Norm Monotonicity B.8)` (as opposed to the subadditive vector triangle inequality in `Result (Triangle Inequality B.14)`). Because $(\sum _ {j=1}^{m} \vert a _ {j}\vert)^{2} - \sum _ {j=1}^{m} a _ {j}^{2} = 2\sum _ {1 \le i \lt j \le m} \vert a _ {i}\vert\thinspace\vert a _ {j}\vert \ge 0$, equality holds in (B.9) if and only if $\vert a _ {i}\vert\thinspace\vert a _ {j}\vert = 0$ for all $i \ne j$, i.e., at most one coordinate of $𝒂$ is nonzero; the companion reverse bound $\Vert 𝒂\Vert _ {1} \le \sqrt{m}\thinspace\Vert 𝒂\Vert$ follows immediately from `Result (Schwarz Inequality B.12)` applied to $(\vert a _ {1}\vert, \dots, \vert a _ {m}\vert)^{\prime}$ and $(1, \dots, 1)^{\prime}$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 63-67; proof lines 385-391; manuscript p. 980.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L295-L300). Also: [`result_triangle_inequality_b_9_reverse`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L302-L313), [`result_triangle_inequality_b_9_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L315-L338)

---

### Result (c2 Inequality B.10)

**Depends on:** Result (Loève's cr Inequality B.5)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** squared Euclidean norm bound (a + b)'(a + b) <= 2 a'a + 2 b'b

**Statement.**
$c _ {2}$ **Inequality**. For any $m \times 1$ vectors $𝒂$ and $𝒃$,

$$
    (𝒂+𝒃)^{\prime}(𝒂+𝒃) \leq 2 𝒂^{\prime} 𝒂+2 𝒃^{\prime} 𝒃 . \qquad (\text{B.10})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq m^{r-1} \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} . \qquad (\text{B.6})
$$

**Proof.**
**Proof of** $c _ {2}$ **Inequality (B.10)**. By the $c _ {r}$ inequality (B.6) with $r=2,\left(a _ {j}+b _ {j}\right)^{2} \leq 2 a _ {j}^{2}+2 b _ {j}^{2}$. Thus

$$
    (𝒂+𝒃)^{\prime}(𝒂+𝒃)=\sum _ {j=1}^{m}\left(a _ {j}+b _ {j}\right)^{2} \leq 2 \sum _ {j=1}^{m} a _ {j}^{2}+2 \sum _ {j=1}^{m} b _ {j}^{2}=2 𝒂^{\prime} 𝒂+2 𝒃^{\prime} 𝒃 .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝒂, 𝒃 \in ℝ^{m}$. Beyond the printed coordinatewise reduction to (B.7) at $r = 2$, the exact parallelogram law $\Vert 𝒂 + 𝒃\Vert^{2} + \Vert 𝒂 - 𝒃\Vert^{2} = 2\Vert 𝒂\Vert^{2} + 2\Vert 𝒃\Vert^{2}$ holds in every real inner-product space (`parallelogram_law_with_norm` in `Mathlib`), giving $2\Vert 𝒂\Vert^{2} + 2\Vert 𝒃\Vert^{2} - \Vert 𝒂 + 𝒃\Vert^{2} = \Vert 𝒂 - 𝒃\Vert^{2} \ge 0$ directly and showing that equality holds in (B.10) if and only if $𝒂 = 𝒃$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 69-73; proof lines 393-399; manuscript p. 980.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L340-L346). Also: [`result_c2_inequality_b_10_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L356-L367)

---

### Result (Hölder's Inequality B.11)

**Depends on:** Result (Geometric Mean Inequality B.4), Result (Triangle Inequality B.1)

**Regime.** deterministic; conjugate exponents p > 1 and q > 1 with 1/p + 1/q = 1; m x 1 vectors a and b

**Delivers.** Hölder bound &#124;a'b&#124; <= &#124;&#124;a&#124;&#124;\_p &#124;&#124;b&#124;&#124;\_q for inner products of vectors

**Statement.**
**Hölder's Inequality**. If $p\gt1, q\gt1$, and ${1} / p+1 / q=1$, then for any $m \times 1$ vectors $𝒂$ and $𝒃$,

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q} . \qquad (\text{B.11})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

$$
    x _ {1}^{a _ {1}} x _ {2}^{a _ {2}} \cdots x _ {m}^{a _ {m}} \leq \sum _ {j=1}^{m} a _ {j} x _ {j} . \qquad (\text{B.4})
$$

**Proof.**
**Proof of Hölder's Inequality (B.11)**. Without loss of generality assume $\sum _ {j=1}^{m}\left\vert a _ {j}\right\vert^{p}=\Vert 𝒂\Vert _ {p}^{p}=1$ and $\sum _ {j=1}^{m}\left\vert b _ {j}\right\vert^{q}=\Vert 𝒃\Vert _ {q}^{q}=1$. By the geometric mean inequality (B.4)

$$
    \left\vert a _ {j} b _ {j}\right\vert \leq\left\vert a _ {j}\right\vert\left\vert b _ {j}\right\vert \leq \frac{\left\vert a _ {j}\right\vert^{p}}{p}+\frac{\left\vert b _ {j}\right\vert^{q}}{q} . \qquad (\text{B.53})
$$

By the Triangle inequality (B.1), (B.53), the assumptions $\sum _ {j=1}^{m}\left\vert a _ {j}\right\vert^{p}=1, \sum _ {j=1}^{m}\left\vert b _ {j}\right\vert^{q}=1$, and ${1} / p+1 / q=1$

$$
    \begin{aligned}
    \left\vert 𝒂^{\prime} 𝒃\right\vert & =\left\vert\sum _ {j=1}^{m} a _ {j} b _ {j}\right\vert \cr
    & \leq \sum _ {j=1}^{m}\left\vert a _ {j} b _ {j}\right\vert \cr
    & \leq \sum _ {j=1}^{m}\left(\frac{\left\vert a _ {j}\right\vert^{p}}{p}+\frac{\left\vert b _ {j}\right\vert^{q}}{q}\right) \cr
    & =\frac{1}{p}+\frac{1}{q}=1
    \end{aligned}
$$

which is (B.11).

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, $𝒂, 𝒃 \in ℝ^{m}$, and conjugate exponents $p, q \in (1, \infty)$ satisfying $\frac{1}{p} + \frac{1}{q} = 1$ (`Real.inner_le_Lp_mul_Lq` in `Mathlib`; Horn and Johnson (2012, Section 5.1)). In the printed proof, normalizing to $\Vert 𝒂\Vert _ {p} = \Vert 𝒃\Vert _ {q} = 1$ via $\tilde{𝒂} := 𝒂/\Vert 𝒂\Vert _ {p}$ and $\tilde{𝒃} := 𝒃/\Vert 𝒃\Vert _ {q}$ implicitly requires $\Vert 𝒂\Vert _ {p} \gt 0$ and $\Vert 𝒃\Vert _ {q} \gt 0$: if $𝒂 = 𝟎$ or $𝒃 = 𝟎$, then $a _ {j}b _ {j} = 0$ for all $j$, so all three expressions in (B.11) equal ${0}$ and hold trivially; when $\Vert 𝒂\Vert _ {p} \gt 0$ and $\Vert 𝒃\Vert _ {q} \gt 0$, Young's inequality $\vert\tilde{a} _ {j}\tilde{b} _ {j}\vert \le \vert\tilde{a} _ {j}\vert^{p}/p + \vert\tilde{b} _ {j}\vert^{q}/q$ summed over $j = 1, \dots, m$ gives $\sum _ {j=1}^{m} \vert\tilde{a} _ {j}\tilde{b} _ {j}\vert \le \frac{1}{p} + \frac{1}{q} = 1$, and multiplying by $\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q}$ yields (B.11). At the boundary pair $p = 1, q = \infty$ ($\Vert 𝒃\Vert _ {\infty} := \max _ {1 \le j \le m} \vert b _ {j}\vert$), $\vert 𝒂^{\prime}𝒃\vert \le \sum _ {j=1}^{m} \vert a _ {j}b _ {j}\vert \le \Vert 𝒂\Vert _ {1}\Vert 𝒃\Vert _ {\infty}$ also holds. For $p, q \in (1, \infty)$, equality holds in $\sum _ {j=1}^{m} \vert a _ {j}b _ {j}\vert \le \Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q}$ iff $(\vert a _ {1}\vert^{p}, \dots, \vert a _ {m}\vert^{p})$ and $(\vert b _ {1}\vert^{q}, \dots, \vert b _ {m}\vert^{q})$ are linearly dependent, and in $\vert 𝒂^{\prime}𝒃\vert \le \Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q}$ iff in addition $a _ {j}b _ {j}$ has constant sign across all $j$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 75-79; proof lines 401-418; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L369-L384). Also: [`result_h_lder_s_inequality_one_top`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L394-L405)

---

### Result (Schwarz Inequality B.12)

**Depends on:** Result (Hölder's Inequality B.11)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** Cauchy-Schwarz inner-product bound &#124;a'b&#124; <= &#124;&#124;a&#124;&#124; &#124;&#124;b&#124;&#124;

**Statement.**
**Schwarz Inequality**. For any $m \times 1$ vectors $𝒂$ and $𝒃$,

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert . \qquad (\text{B.12})
$$

**Referenced equations:**

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q} . \qquad (\text{B.11})
$$

**Proof.**
**Proof of Schwarz Inequality (B.12)**. This is a special case of Hölder's inequality (B.11) with $p=q=2$.

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq \sum _ {j=1}^{m}\left\vert a _ {j} b _ {j}\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝒂, 𝒃 \in ℝ^{m}$ (`abs_real_inner_le_norm` in `Mathlib`; Horn and Johnson (2012, Theorem 5.1.4)). Specializing the equality conditions of `Result (Hölder's Inequality B.11)` at $p = q = 2$ (or expanding $0 \le \Vert\Vert 𝒃\Vert 𝒂 \pm \Vert 𝒂\Vert 𝒃\Vert^{2}$), equality holds in $\sum _ {j=1}^{m} \vert a _ {j}b _ {j}\vert \le \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ if and only if $(\vert a _ {1}\vert, \dots, \vert a _ {m}\vert)^{\prime}$ and $(\vert b _ {1}\vert, \dots, \vert b _ {m}\vert)^{\prime}$ are linearly dependent, and equality holds in $\vert 𝒂^{\prime}𝒃\vert \le \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ if and only if $𝒂$ and $𝒃$ are linearly dependent in $ℝ^{m}$ ($𝒂 = 𝟎$ or $𝒃 = c𝒂$ for some $c \in ℝ$).

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 81-85; proof lines 420-426; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L407-L411). Also: [`result_schwarz_inequality_b_12_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L413-L418)

---

### Result (Minkowski's Inequality B.13)

**Depends on:** Result (Triangle Inequality B.1), Result (Hölder's Inequality B.11)

**Regime.** deterministic; m x 1 vectors a and b; exponent p >= 1

**Delivers.** triangle inequality for the vector ell_p norm &#124;&#124;a + b&#124;&#124;\_p <= &#124;&#124;a&#124;&#124;\_p + &#124;&#124;b&#124;&#124;\_p

**Statement.**
**Minkowski's Inequality**. For any $m \times 1$ vectors $𝒂$ and $𝒃$, and any $p \geq 1$,

$$
    \Vert 𝒂+𝒃\Vert _ {p} \leq\Vert 𝒂\Vert _ {p}+\Vert 𝒃\Vert _ {p} . \qquad (\text{B.13})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q} . \qquad (\text{B.11})
$$

**Proof.**
**Proof of Minkowski's Inequality (B.13)**. Set $q=p /(p-1)$ so that ${1} / p+1 / q=1$. Using the triangle inequality for real numbers (B.1) and two applications of Hölder's inequality (B.11)

$$
    \begin{aligned}
    \Vert 𝒂+𝒃\Vert _ {p}^{p} & =\sum _ {j=1}^{m}\left\vert a _ {j}+b _ {j}\right\vert^{p} \cr
    & =\sum _ {j=1}^{m}\left\vert a _ {j}+b _ {j}\right\vert\left\vert a _ {j}+b _ {j}\right\vert^{p-1} \cr
    & \leq \sum _ {j=1}^{m}\left\vert a _ {j}\right\vert\left\vert a _ {j}+b _ {j}\right\vert^{p-1}+\sum _ {j=1}^{m}\left\vert b _ {j}\right\vert\left\vert a _ {j}+b _ {j}\right\vert^{p-1} \cr
    & \leq\Vert 𝒂\Vert _ {p}\left(\sum _ {j=1}^{m}\left\vert a _ {j}+b _ {j}\right\vert^{(p-1) q}\right)^{1 / q}+\Vert 𝒃\Vert _ {p}\left(\sum _ {j=1}^{m}\left\vert a _ {j}+b _ {j}\right\vert^{(p-1) q}\right)^{1 / q} \cr
    & =\left(\Vert 𝒂\Vert _ {p}+\Vert 𝒃\Vert _ {p}\right)\Vert 𝒂+𝒃\Vert _ {p}^{p-1} .
    \end{aligned}
$$

Solving, we find (B.13).

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, $𝒂, 𝒃 \in ℝ^{m}$, and $1 \le p \lt \infty$ (`Real.Lp_add_le` in `Mathlib`; Horn and Johnson (2012, Eq. (B9))). Two edge cases in the printed proof require separate handling: (i) when $p = 1$, $q = p/(p-1)$ is undefined, and (B.13) instead follows directly by summing $\vert a _ {j} + b _ {j}\vert \le \vert a _ {j}\vert + \vert b _ {j}\vert$ (`Result (Triangle Inequality B.1)`) over $j = 1, \dots, m$; (ii) when $1 \lt p \lt \infty$, solving $\Vert 𝒂 + 𝒃\Vert _ {p}^{p} \le (\Vert 𝒂\Vert _ {p} + \Vert 𝒃\Vert _ {p})\Vert 𝒂 + 𝒃\Vert _ {p}^{p-1}$ divides by $\Vert 𝒂 + 𝒃\Vert _ {p}^{p-1}$, so one first observes that if $\Vert 𝒂 + 𝒃\Vert _ {p} = 0$ then $0 \le \Vert 𝒂\Vert _ {p} + \Vert 𝒃\Vert _ {p}$ is immediate, and otherwise $\Vert 𝒂 + 𝒃\Vert _ {p}^{p-1} \gt 0$ permits division (noting $(p - 1)q = p$ so $(\sum _ {j=1}^{m} \vert a _ {j} + b _ {j}\vert^{(p-1)q})^{1/q} = \Vert 𝒂 + 𝒃\Vert _ {p}^{p-1}$). The $p = \infty$ counterpart $\max _ {j}\vert a _ {j} + b _ {j}\vert \le \max _ {j}\vert a _ {j}\vert + \max _ {j}\vert b _ {j}\vert$ also holds, whereas $p \ge 1$ cannot be relaxed to $0 \lt p \lt 1$: for $m = 2$, $p = 1/2$, $𝒂 = (1, 0)^{\prime}$, and $𝒃 = (0, 1)^{\prime}$, $\Vert 𝒂 + 𝒃\Vert _ {1/2} = 4 \gt 2 = \Vert 𝒂\Vert _ {1/2} + \Vert 𝒃\Vert _ {1/2}$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 87-91; proof lines 428-440; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L420-L427). Also: [`result_minkowski_s_inequality_b_top`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L429-L436)

---

### Result (Triangle Inequality B.14)

**Depends on:** Result (Minkowski's Inequality B.13)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** triangle inequality for the Euclidean vector norm &#124;&#124;a + b&#124;&#124; <= &#124;&#124;a&#124;&#124; + &#124;&#124;b&#124;&#124;

**Statement.**
**Triangle Inequality**. For any $m \times 1$ vectors $𝒂$ and $𝒃$,

$$
    \Vert 𝒂+𝒃\Vert \leq\Vert 𝒂\Vert+\Vert 𝒃\Vert . \qquad (\text{B.14})
$$

**Referenced equations:**

$$
    \Vert 𝒂+𝒃\Vert _ {p} \leq\Vert 𝒂\Vert _ {p}+\Vert 𝒃\Vert _ {p} . \qquad (\text{B.13})
$$

**Proof.**
**Proof of Triangle Inequality (B.14)**. This is Minkowski's inequality (B.13) with $p=2$.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝒂, 𝒃 \in ℝ^{m}$ (`norm_add_le` in `Mathlib`; Horn and Johnson (2012, Lemma 5.1.2)). Since $\Vert 𝒂 + 𝒃\Vert^{2} = \Vert 𝒂\Vert^{2} + 2𝒂^{\prime}𝒃 + \Vert 𝒃\Vert^{2} \le (\Vert 𝒂\Vert + \Vert 𝒃\Vert)^{2}$, equality holds in (B.14) if and only if $𝒂^{\prime}𝒃 = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$, i.e., $𝒂 = 𝟎$ or $𝒃 = c𝒂$ for some nonnegative scalar $c \ge 0$; applying (B.14) to $(𝒂 - 𝒃) + 𝒃$ and $(𝒃 - 𝒂) + 𝒂$ also yields the reverse triangle inequality $\vert\Vert 𝒂\Vert - \Vert 𝒃\Vert\vert \le \Vert 𝒂 - 𝒃\Vert$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 93-97; proof lines 442-442; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L438-L442). Also: [`result_triangle_inequality_b_14_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L444-L459)

---

### Result (Schwarz Matrix Inequality B.15)

**Depends on:** Result (Schwarz Inequality B.12)

**Regime.** deterministic; m x k matrix A and k x m matrix B; Frobenius and spectral norms

**Delivers.** submultiplicativity &#124;&#124;AB&#124;&#124; <= &#124;&#124;A&#124;&#124; &#124;&#124;B&#124;&#124; for Frobenius and spectral matrix norms

**Statement.**
**Schwarz Matrix Inequality**. For any $m \times k$ and $k \times m$ matrices $𝑨$ and $𝑩$, and both the Frobenius and spectral norms,

$$
    \Vert 𝑨 𝑩\Vert \leq\Vert 𝑨\Vert\Vert 𝑩\Vert . \qquad (\text{B.15})
$$

**Referenced equations:**

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert . \qquad (\text{B.12})
$$

**Proof.**
**Proof of Schwarz Matrix Inequality (B.15)**. The inequality holds for the spectral norm because it is an induced norm. Now consider the Frobenius norm. Partition $𝑨^{\prime}=\left[𝒂 _ {1}, \ldots, 𝒂 _ {n}\right]$ and $𝑩=\left[𝒃 _ {1}, \ldots, 𝒃 _ {n}\right]$. Then by partitioned matrix multiplication, the definition of the Frobenius norm and the Schwarz inequality (B.12)

$$
    \begin{aligned}
    \Vert 𝑨 𝑩\Vert _ {F} & =\left\Vert\begin{array}{ccc}
    𝒂 _ {1}^{\prime} 𝒃 _ {1} & 𝒂 _ {1}^{\prime} 𝒃 _ {2} & \cdots \cr
    𝒂 _ {2}^{\prime} 𝒃 _ {1} & 𝒂 _ {2}^{\prime} 𝒃 _ {2} & \cdots \cr
    \vdots & \vdots & \ddots
    \end{array}\right\Vert _ {F} \cr
    & \leq\left\Vert\begin{array}{ccc}
    \left\Vert 𝒂 _ {1}\right\Vert\left\Vert 𝒃 _ {1}\right\Vert & \left\Vert 𝒂 _ {1}\right\Vert\left\Vert 𝒃 _ {2}\right\Vert & \cdots \cr
    \left\Vert 𝒂 _ {2}\right\Vert\left\Vert 𝒃 _ {1}\right\Vert & \left\Vert 𝒂 _ {2}\right\Vert\left\Vert 𝒃 _ {2}\right\Vert & \cdots \cr
    \vdots & \vdots & \ddots
    \end{array}\right\Vert _ {F} \cr
    & =\left(\sum _ {i=1}^{m} \mkern0mu \sum _ {j=1}^{m}\left\Vert 𝒂 _ {i}\right\Vert^{2}\left\Vert 𝒃 _ {j}\right\Vert^{2}\right)^{1 / 2} \cr
    & =\left(\sum _ {i=1}^{m}\left\Vert 𝒂 _ {i}\right\Vert^{2}\right)^{1 / 2}\left(\sum _ {i=1}^{m}\left\Vert 𝒃 _ {i}\right\Vert^{2}\right)^{1 / 2} \cr
    & =\left(\sum _ {i=1}^{k} \mkern0mu \sum _ {j=1}^{m} \mkern0mu 𝒂 _ {j i}^{2}\right)^{1 / 2}\left(\sum _ {i=1}^{m} \mkern0mu \sum _ {j=1}^{k}\left\Vert 𝒃 _ {j i}\right\Vert^{2}\right)^{1 / 2} \cr
    & =\Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F} .
    \end{aligned}
$$

**Note (printed slip).** The proof partitions $𝑨^{\prime} = [𝒂 _ 1, \ldots, 𝒂 _ n]$ and $𝑩 = [𝒃 _ 1, \ldots, 𝒃 _ n]$ with upper index $n$, whereas $𝑨$ is $m \times k$ and $𝑩$ is $k \times m$ so both partitions have $m$ columns (matching $\sum _ {i=1}^m \sum _ {j=1}^m$ below); in the second-to-last line of the display the scalar matrix entries are written $𝒂 _ {j i}^2$ and $\Vert 𝒃 _ {ji}\Vert^2$, for $a _ {j i}^2$ and $b _ {j i}^2$.

**Note (addendum).** Mathematical completion: Submultiplicativity (B.15) holds for all conformable rectangular matrices $𝑨 \in ℝ^{m \times k}$ and $𝑩 \in ℝ^{k \times n}$ ($m, k, n \ge 1$), under either the spectral norm $\Vert 𝑴\Vert = \Vert 𝑴\Vert _ {2} = \sup _ {\Vert 𝒙\Vert = 1} \Vert{𝑴𝒙}\Vert$ (`Definition (A.23 spectral norm)` and `Result (A.23 spectral norm induced by the Euclidean norm)`) or the Frobenius norm $\Vert 𝑴\Vert _ {F} := (\mathop{\mathrm{tr}}\nolimits(𝑴^{\prime}𝑴))^{1/2}$ (`Definition (A.23 Frobenius norm)`; Horn and Johnson (2012, Theorem 5.6.2) and Horn and Johnson (2012, Example 5.6.6)), whereas the printed proof restricts to $n = m$. For arbitrary $m, k, n \ge 1$: under the spectral norm, for any $𝒙 \in ℝ^{n}$ with $\Vert 𝒙\Vert = 1$, either $𝑩𝒙 = 𝟎$ so $\Vert{𝑨𝑩𝒙}\Vert = 0 \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert$, or $𝑩𝒙 \ne 𝟎$ so $\Vert{𝑨𝑩𝒙}\Vert = \Vert 𝑨(𝑩𝒙/\Vert{𝑩𝒙}\Vert)\Vert\thinspace\Vert{𝑩𝒙}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert$, and taking $\sup _ {\Vert 𝒙\Vert = 1}$ gives $\Vert{𝑨𝑩}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert$; under the Frobenius norm, partitioning $𝑨^{\prime} = [𝒂 _ {1}, \dots, 𝒂 _ {m}]$ ($k \times m$) and $𝑩 = [𝒃 _ {1}, \dots, 𝒃 _ {n}]$ ($k \times n$) and applying `Result (Schwarz Inequality B.12)` gives $\Vert{𝑨𝑩}\Vert _ {F}^{2} = \sum _ {i=1}^{m}\sum _ {j=1}^{n} (𝒂 _ {i}^{\prime}𝒃 _ {j})^{2} \le (\sum _ {i=1}^{m} \Vert 𝒂 _ {i}\Vert^{2})(\sum _ {j=1}^{n} \Vert 𝒃 _ {j}\Vert^{2}) = \Vert 𝑨\Vert _ {F}^{2}\Vert 𝑩\Vert _ {F}^{2}$.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 101-105; proof lines 444-465; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L847-L861)

---

### Result (Triangle Inequality B.16)

**Depends on:** Result (Triangle Inequality B.14)

**Regime.** deterministic; m x k matrices A and B; Frobenius and spectral norms

**Delivers.** triangle inequality &#124;&#124;A + B&#124;&#124; <= &#124;&#124;A&#124;&#124; + &#124;&#124;B&#124;&#124; for Frobenius and spectral matrix norms

**Statement.**
**Triangle Inequality**. For any $m \times k$ matrices $𝑨$ and $𝑩$, and both the Frobenius and spectral norms,

$$
    \Vert 𝑨+𝑩\Vert \leq\Vert 𝑨\Vert+\Vert 𝑩\Vert . \qquad (\text{B.16})
$$

**Referenced equations:**

$$
    \Vert 𝒂+𝒃\Vert \leq\Vert 𝒂\Vert+\Vert 𝒃\Vert . \qquad (\text{B.14})
$$

**Proof.**
**Proof of Triangle Inequality (B.16)**. The inequality holds for the spectral norm because it is an induced norm. Now consider the Frobenius norm. Let $𝒂=\mathop{\mathrm{vec}}\nolimits(𝑨)$ and $𝒃=\mathop{\mathrm{vec}}\nolimits(𝑩)$. Then by the definition of the Frobenius norm and the triangle inequality (B.14)

$$
    \Vert 𝑨+𝑩\Vert _ {F}=\Vert\mathop{\mathrm{vec}}\nolimits(𝑨+𝑩)\Vert _ {F}=\Vert 𝒂+𝒃\Vert \leq\Vert 𝒂\Vert+\Vert 𝒃\Vert=\Vert 𝑨\Vert _ {F}+\Vert 𝑩\Vert _ {F} .
$$

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $𝑨, 𝑩 \in ℝ^{m \times k}$, under either the spectral norm $\Vert\cdot\Vert$ or the Frobenius norm $\Vert\cdot\Vert _ {F}$ (Horn and Johnson (2012, Section 5.6)). For the Frobenius norm, in the printed proof $𝒂 = \mathop{\mathrm{vec}}\nolimits 𝑨 \in ℝ^{mk}$ and $𝒃 = \mathop{\mathrm{vec}}\nolimits 𝑩 \in ℝ^{mk}$ satisfy $\Vert 𝑨 + 𝑩\Vert _ {F} = \Vert 𝒂 + 𝒃\Vert \le \Vert 𝒂\Vert + \Vert 𝒃\Vert = \Vert 𝑨\Vert _ {F} + \Vert 𝑩\Vert _ {F}$ by `Result (Triangle Inequality B.14)` (reading Euclidean vector norm $\Vert 𝒂 + 𝒃\Vert$ in place of $\Vert 𝒂 + 𝒃\Vert _ {F}$). For the rectangular spectral norm, since $\lambda _ {\max}((𝑨 + 𝑩)^{\prime}(𝑨 + 𝑩))^{1/2} = \sup _ {\Vert 𝒙\Vert = 1} \Vert(𝑨 + 𝑩)𝒙\Vert$ (`Result (A.23 spectral norm induced by the Euclidean norm)`), `Result (Triangle Inequality B.14)` gives $\Vert(𝑨 + 𝑩)𝒙\Vert \le \Vert{𝑨𝒙}\Vert + \Vert{𝑩𝒙}\Vert \le \Vert 𝑨\Vert + \Vert 𝑩\Vert$ for every unit vector $𝒙 \in ℝ^{k}$, and taking the supremum over $\Vert 𝒙\Vert = 1$ yields $\Vert 𝑨 + 𝑩\Vert \le \Vert 𝑨\Vert + \Vert 𝑩\Vert$ directly without cross-terms.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 107-111; proof lines 467-473; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L863-L876)

---

[Next part](part_02.md)
