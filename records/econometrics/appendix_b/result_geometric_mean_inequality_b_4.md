[Econometrics: records](../README.md) / [`appendix_b`](README.md)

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
