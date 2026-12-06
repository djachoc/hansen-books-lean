[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.13

**Depends on:** Theorem 2.12

**Regime.** Deterministic nonnegative real inputs and nonnegative real weights summing to one.

**Delivers.** Weighted geometric mean bounded above by weighted arithmetic mean.

**Statement.**
**Theorem 2.13** **Geometric Mean Inequality**. For any non-negative real weights $a _ {j}$ such that $\sum _ {j=1}^{m} a _ {j}=1$, and any non-negative real numbers $x _ {j}$

$$
    x _ {1}^{a _ {1}} x _ {2}^{a _ {2}} \cdots x _ {m}^{a _ {m}} \leq \sum _ {j=1}^{m} a _ {j} x _ {j} . \qquad (2.3)
$$

**Proof.**
Since the logarithm is strictly concave, by the discrete Jensen inequality

$$
    \log \left(x _ {1}^{a _ {1}} \mkern0mu x _ {2}^{a _ {2}} \cdots x _ {m}^{a _ {m}}\right)=\sum _ {j=1}^{m} a _ {j} \log x _ {j} \leq \log \left(\sum _ {j=1}^{m} a _ {j} x _ {j}\right) .
$$

Applying the exponential yields (2.3).

**Note (addendum).** Mathematical completion: Because the statement allows $a _ {j} = 0$ and $x _ {j} = 0$ simultaneously, the left-hand side of (2.3) requires the convention $0^{0} := 1$ (`Real.geom_mean_le_arith_mean_weighted` in Mathlib; see Magnus and Neudecker (2019, Theorem 11.3), companion `hansen_2022_econometrics :: Result (Geometric Mean Inequality B.4)`, and `hansen_2022_econometrics :: Definition (2.4 geometric means)`), and the logarithm proof cannot be applied directly when any $x _ {j} = 0$ since ${\log 0}$ is undefined. To complete the proof for all $a _ {j} \ge 0$ ($\sum _ {j=1}^{m}a _ {j} = 1$) and $x _ {j} \ge 0$: let $I _ {+} := \lbrace j \in \lbrace1, \ldots, m\rbrace : a _ {j} \gt 0\rbrace \ne \varnothing$; indices outside $I _ {+}$ contribute factor $x _ {j}^{0} = 1$ on the left and $0\cdot x _ {j} = 0$ on the right. If $x _ {j} = 0$ for some $j \in I _ {+}$, then $x _ {j}^{a _ {j}} = 0$ makes the left-hand side $0 \le \sum _ {k=1}^{m}a _ {k}x _ {k}$, holding trivially. Otherwise $x _ {j} \gt 0$ for all $j \in I _ {+}$; applying Theorem 2.12 on the open interval $(0, \infty)$ to the strictly convex function $g(u) = -\log u$ with weights $\lbrace a _ {j}\rbrace _ {j \in I _ {+}}$ gives $-\log(\sum _ {j \in I _ {+}}a _ {j}x _ {j}) \le -\sum _ {j \in I _ {+}}a _ {j}\log x _ {j}$, and negating and exponentiating yields (2.3) (with equality when $x _ {j} \gt 0$ for all $j \in I _ {+}$ iff all $x _ {j}$ for $j \in I _ {+}$ are equal).

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 924-928; proof lines 930-936; manuscript p. 44.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L164-L169)
