[Econometrics: records](../README.md) / [`appendix_b`](README.md)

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
