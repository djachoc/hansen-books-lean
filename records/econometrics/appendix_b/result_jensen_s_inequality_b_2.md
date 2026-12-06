[Econometrics: records](../README.md) / [`appendix_b`](README.md)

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
