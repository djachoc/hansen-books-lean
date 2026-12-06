[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.14

**Depends on:** Theorem 2.12

**Regime.** Deterministic real summands and exponent r greater than zero, split at one.

**Delivers.** Upper bounds on a power of an absolute sum, including the two-term bound.

**Statement.**
**Theorem 2.14** **Loève's** $c _ {r}$ **Inequality**. For any real numbers $x _ {j}$, if $0\lt r \leq 1$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (2.4)
$$

and if $r \geq 1$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq m^{r-1} \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} . \qquad (2.5)
$$

For the important special case $m=2$ we can combine these two inequalities as

$$
    \vert a+b\vert^{r} \leq C _ {r}\left(\vert a\vert^{r}+\vert b\vert^{r}\right) \qquad (2.6)
$$

where $C _ {r}=\max \left[1,2^{r-1}\right]$.

**Referenced equations:**

$$
    g\left(\sum _ {j=1}^{m} a _ {j} x _ {j}\right) \leq \sum _ {j=1}^{m} a _ {j} g\left(x _ {j}\right) . \qquad (2.2)
$$

**Proof.**
For $r \geq 1$ this is a rewriting of Jensen's inequality (2.2) with $g(u)=u^{r}$ and $a _ {j}=1 / m$. For $r\lt1$, define $b _ {j}=\left\vert x _ {j}\right\vert /\left(\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert\right)$. The facts that $0 \leq b _ {j} \leq 1$ and $r\lt1$ imply $b _ {j} \leq b _ {j}^{r}$ and thus

$$
    1=\sum _ {j=1}^{m} b _ {j} \leq \sum _ {j=1}^{m} b _ {j}^{r} .
$$

This implies

$$
    \left(\sum _ {j=1}^{m} x _ {j}\right)^{r} \leq\left(\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert\right)^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} .
$$

**Note (printed slip).** In the last display of the proof the first term is printed (Σ x_j)^r, a power of the signed sum. Read &#124;Σ x_j&#124;^r, the left side of (2.4).

**Note (addendum).** For r ≥ 1 the proof applies Jensen's inequality (2.2) with g(u) = u^r. For real numbers of either sign that choice does not give (2.5): u^r is not convex on the real line when r is an odd integer above 1, and it is undefined at negative u when r is fractional. Inequality (2.5) follows from (2.2) with the convex function g(u) = &#124;u&#124;^r and a_j = 1/m.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ (see Bass (2024, Lemma 15.2) for $m = 2$, Davidson (1994, Theorem 9.28) for the expectation version $𝔼\vert\sum _ {j=1}^{m}X _ {j}\vert^{r} \le c _ {r}\sum _ {j=1}^{m}𝔼\vert X _ {j}\vert^{r}$, and companion `hansen_2022_econometrics :: Result (Loève's cr Inequality B.5)`). Complementing the existing addendum on $r \ge 1$, the proof for $0 \lt r \le 1$ also omits two steps: (1) At $r = 1$, (2.4) is the finite triangle inequality $\vert\sum _ {j=1}^{m}x _ {j}\vert \le \sum _ {j=1}^{m}\vert x _ {j}\vert$ (`hansen_2022_econometrics :: Result (Triangle Inequality B.1)`, proved by induction from $\vert a + b\vert \le \vert a\vert + \vert b\vert$), which together with monotonicity of $u \mapsto u^{r}$ on $[0, \infty)$ justifies the first inequality $\vert\sum _ {j=1}^{m}x _ {j}\vert^{r} \le (\sum _ {j=1}^{m}\vert x _ {j}\vert)^{r}$ in the final display. (2) Forming $b _ {j} = \vert x _ {j}\vert/(\sum _ {k=1}^{m}\vert x _ {k}\vert)$ divides by zero when $x _ {1} = \cdots = x _ {m} = 0$; handle $S := \sum _ {k=1}^{m}\vert x _ {k}\vert = 0$ separately first (both sides of (2.4) equal ${0}$), and for $S \gt 0$ multiply $1 \le \sum _ {j=1}^{m}b _ {j}^{r}$ by $S^{r} \gt 0$ to obtain $S^{r} \le \sum _ {j=1}^{m}\vert x _ {j}\vert^{r}$.

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 938-956; proof lines 958-970; manuscript p. 44.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L199-L204). Also: [`theorem_2_14_le_one`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L171-L186), [`theorem_2_14_one_le`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L188-L197), [`theorem_2_14_two`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L206-L222)
