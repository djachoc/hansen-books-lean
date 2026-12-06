[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.12

**Depends on:** Definition 2.20, Definition 2.3, Definition 2.5, Theorem 2.9

**Regime.** Deterministic real inputs and nonnegative weights summing to one, with a convex real function.

**Delivers.** Jensen’s inequality for finite weighted sums.

**Statement.**
**Theorem 2.12** **Discrete Jensen's Inequality**. If $g(x): ℝ \rightarrow ℝ$ is convex, then for any non-negative weights $a _ {j}$ such that $\sum _ {j=1}^{m} a _ {j}=1$ and any real numbers $x _ {j}$

$$
    g\left(\sum _ {j=1}^{m} a _ {j} x _ {j}\right) \leq \sum _ {j=1}^{m} a _ {j} g\left(x _ {j}\right) . \qquad (2.2)
$$

**Proof.**
Let $X$ be a discrete random variable with distribution $ℙ\left[X=x _ {j}\right]=a _ {j}$. Jensen's inequality implies (2.2).

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ (implicit in $\sum _ {j=1}^{m}a _ {j} = 1$; `ConvexOn.map_sum_le` in Mathlib and companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.2)`). In the proof, writing $\text{'}ℙ[X = x _ {j}] = a _ {j}$' literally requires the numbers $x _ {1}, \ldots, x _ {m}$ to be distinct (and $a _ {j} \gt 0$ for support points in Definition 2.3): if $x _ {1} = x _ {2}$ with $a _ {1} \ne a _ {2}$, no random variable satisfies $ℙ[X = x _ {1}] = a _ {1}$ and $ℙ[X = x _ {2}] = a _ {2}$. To handle repeated $x _ {j}$ and zero weights $a _ {j} = 0$ cleanly, let $J$ take values in the index set $\lbrace1, \ldots, m\rbrace$ with $ℙ[J = j] = a _ {j}$ and define $X := x _ {J}$; then Definition 2.6 gives $𝔼[X] = \sum _ {j=1}^{m}a _ {j}x _ {j}$ and $𝔼[g(X)] = \sum _ {j=1}^{m}a _ {j}g(x _ {j})$, and Theorem 2.9 yields (2.2) (also valid when $g : I \to ℝ$ is convex on an interval $I \subset ℝ$ containing $\lbrace x _ {1}, \ldots, x _ {m}\rbrace$).

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 916-920; proof lines 922-922; manuscript p. 44.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L157-L162)
