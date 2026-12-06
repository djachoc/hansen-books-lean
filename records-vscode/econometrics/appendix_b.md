<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — appendix_b.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 49 entries (1 Definition, 48 Result); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Result (Triangle Inequality B.1)

**Depends on:** none

**Regime.** deterministic; arbitrary real numbers x_1, ..., x_m

**Delivers.** triangle inequality for finite sums of real numbers

**Statement.**
**Triangle Inequality**. For any real numbers $x_{j}$,

$$
\left|\sum_{j=1}^{m} x_{j}\right| \leq \sum_{j=1}^{m}\left|x_{j}\right| . \tag{B.1}
$$

**Proof.**
**Proof of Triangle Inequality (B.1)**. Take the case $m=2$. Observe that

$$
\begin{aligned}
& -\left|x_{1}\right| \leq x_{1} \leq\left|x_{1}\right| \\
& -\left|x_{2}\right| \leq x_{2} \leq\left|x_{2}\right| .
\end{aligned}
$$

Adding, we find

$$
-\left|x_{1}\right|-\left|x_{2}\right| \leq x_{1}+x_{2} \leq\left|x_{1}\right|+\left|x_{2}\right|
$$

which is (B.1) for $m=2$. For $m>2$, we apply (B.1) $m-1$ times.

**Note (addendum).** Mathematical completion: Assume an integer $m \ge 1$ and $x_{1}, \dots, x_{m} \in \mathbb{R}$ (`Finset.abs_sum_le_sum_abs` in `Mathlib`). The base case $m = 1$ holds with equality ($|x_{1}| = |x_{1}|$), the printed proof establishes $m = 2$ via $-|x_{1}| - |x_{2}| \le x_{1} + x_{2} \le |x_{1}| + |x_{2}|$ and $|u| \le c \iff -c \le u \le c$ ($c \ge 0$), and the inductive step from $m = k$ to $m = k + 1$ applies the $m = 2$ case to $u = \sum_{j=1}^{k} x_{j}$ and $v = x_{k+1}$: $|\sum_{j=1}^{k+1} x_{j}| \le |\sum_{j=1}^{k} x_{j}| + |x_{k+1}| \le \sum_{j=1}^{k+1} |x_{j}|$. Equality holds in (B.1) if and only if all nonzero summands share the same sign, i.e., $x_{i}x_{j} \ge 0$ for all $1 \le i, j \le m$; one also has the reverse triangle inequality $||x_{1}| - |x_{2}|| \le |x_{1} - x_{2}|$ (`abs_abs_sub_abs_le_abs_sub`).

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 9-13; proof lines 360-375; manuscript p. 979.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L38-L42). Also: [`result_triangle_inequality_b_1_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L44-L76), [`result_triangle_inequality_b_1_eq_iff_mul_nonneg`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L78-L94)

---

### Result (Jensen's Inequality B.2)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.12

**Regime.** deterministic; convex (or concave) function g: R -> R; non-negative weights a_j summing to 1; real numbers x_j

**Delivers.** discrete Jensen's inequality for weighted and unweighted averages of real numbers

**Statement.**
**Jensen's Inequality**. If $g(\cdot): \mathbb{R} \rightarrow \mathbb{R}$ is convex, then for any non-negative weights $a_{j}$ such that $\sum_{j=1}^{m} a_{j}=1$, and any real numbers $x_{j}$,

$$
g\left(\sum_{j=1}^{m} a_{j} x_{j}\right) \leq \sum_{j=1}^{m} a_{j} g\left(x_{j}\right) . \tag{B.2}
$$

In particular, setting $a_{j}=1 / m$, then

$$
g\left(\frac{1}{m} \sum_{j=1}^{m} x_{j}\right) \leq \frac{1}{m} \sum_{j=1}^{m} g\left(x_{j}\right) . \tag{B.3}
$$

If $g(\cdot): \mathbb{R} \rightarrow \mathbb{R}$ is concave then the inequalities in (B.2) and (B.3) are reversed.

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.12."

**Note (addendum).** Mathematical completion (omitted proof of discrete Jensen's inequality): Assume $m \ge 1$, real numbers $x_{1}, \dots, x_{m} \in I$ lying in a convex interval $I \subseteq \mathbb{R}$, weights $a_{1}, \dots, a_{m} \ge 0$ with $\sum_{j=1}^{m} a_{j} = 1$, and $g : I \to \mathbb{R}$ convex (`ConvexOn.map_sum_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.12`). *Proof* (by induction on $m$): For $m = 1$, $a_{1} = 1$ gives $g(x_{1}) \le g(x_{1})$. For $m = 2$, the definition of convexity on $I$ with $a_{2} = 1 - a_{1} \in [0, 1]$ directly gives $g(a_{1}x_{1} + a_{2}x_{2}) \le a_{1}g(x_{1}) + a_{2}g(x_{2})$. Suppose (B.2) holds for $m - 1 \ge 2$ points, and consider $m$ points. If $a_{m} = 1$, then $a_{1} = \dots = a_{m-1} = 0$ and both sides equal $g(x_{m})$. If $a_{m} < 1$, set $s := 1 - a_{m} = \sum_{j=1}^{m-1} a_{j} \in (0, 1]$ and $\tilde{a}_{j} := a_{j}/s \ge 0$ ($1 \le j \le m - 1$), so $\sum_{j=1}^{m-1} \tilde{a}_{j} = 1$ and $\bar{y} := \sum_{j=1}^{m-1} \tilde{a}_{j}x_{j} \in I$ by convexity of $I$. Applying the two-point case to $(s, a_{m})$ at $(\bar{y}, x_{m})$ and then the $(m - 1)$-point induction hypothesis to $(\tilde{a}_{j}, x_{j})_{j=1}^{m-1}$ yields $g(\sum_{j=1}^{m} a_{j}x_{j}) = g(s\bar{y} + a_{m}x_{m}) \le s g(\bar{y}) + a_{m}g(x_{m}) \le s\sum_{j=1}^{m-1} \tilde{a}_{j}g(x_{j}) + a_{m}g(x_{m}) = \sum_{j=1}^{m} a_{j}g(x_{j})$, proving (B.2). Specializing to $a_{j} = 1/m$ yields (B.3), and if $g$ is concave on $I$, then $-g$ is convex, so (B.2) for $-g$ reverses both inequalities. If $g$ is strictly convex on $I$, equality holds in (B.2) if and only if $x_{j}$ is constant across $\{j : a_{j} > 0\}$. Convexity cannot be dropped: for $g(x) = x^{3}$ on $\mathbb{R}$, $x_{1} = -2, x_{2} = 1$, and $a_{1} = a_{2} = 1/2$, $g(-1/2) = -1/8 > -7/2 = \frac{1}{2}g(-2) + \frac{1}{2}g(1)$.

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 15-27; manuscript p. 979.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L136-L144). Also: [`result_jensen_s_inequality_b_strict_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L146-L156)

---

### Result (Geometric Mean Inequality B.4)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.13

**Regime.** deterministic; non-negative weights a_j summing to 1; non-negative real numbers x_j

**Delivers.** weighted arithmetic-geometric mean inequality

**Statement.**
**Geometric Mean Inequality**. For any non-negative real weights $a_{j}$ such that $\sum_{j=1}^{m} a_{j}=1$, and any non-negative real numbers $x_{j}$,

$$
x_{1}^{a_{1}} x_{2}^{a_{2}} \cdots x_{m}^{a_{m}} \leq \sum_{j=1}^{m} a_{j} x_{j} . \tag{B.4}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.13."

**Note (addendum).** Mathematical completion (omitted proof of weighted AM-GM inequality): Assume $m \ge 1$, $x_{1}, \dots, x_{m} \ge 0$, and $a_{1}, \dots, a_{m} \ge 0$ with $\sum_{j=1}^{m} a_{j} = 1$, adopting the standard convention $0^{0} := 1$ whenever $x_{j} = 0$ and $a_{j} = 0$ (`Real.geom_mean_le_arith_mean_weighted` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.13`). *Proof*: Let $J_{+} := \{j \in \{1, \dots, m\} : a_{j} > 0\}$, which is nonempty since $\sum_{j=1}^{m} a_{j} = 1$, and note that $\prod_{j=1}^{m} x_{j}^{a_{j}} = \prod_{j \in J_{+}} x_{j}^{a_{j}}$ and $\sum_{j=1}^{m} a_{j}x_{j} = \sum_{j \in J_{+}} a_{j}x_{j}$. If $x_{j_{0}} = 0$ for some $j_{0} \in J_{+}$, then $x_{j_{0}}^{a_{j_{0}}} = 0$, so $\prod_{j \in J_{+}} x_{j}^{a_{j}} = 0 \le \sum_{j \in J_{+}} a_{j}x_{j}$. Otherwise $x_{j} > 0$ for all $j \in J_{+}$; since $g(u) := -\log u$ is strictly convex on $I = (0, \infty)$ ($g^{\prime\prime}(u) = u^{-2} > 0$), applying `Result (Jensen's Inequality B.2)` to $\{x_{j} : j \in J_{+}\}$ with weights $\{a_{j} : j \in J_{+}\}$ gives $-\log(\sum_{j \in J_{+}} a_{j}x_{j}) \le \sum_{j \in J_{+}} a_{j}(-\log x_{j}) = -\log(\prod_{j \in J_{+}} x_{j}^{a_{j}})$, and exponentiating via strict monotonicity of $\exp$ yields $\prod_{j=1}^{m} x_{j}^{a_{j}} \le \sum_{j=1}^{m} a_{j}x_{j}$. When $x_{j} > 0$ for all $j \in J_{+}$, strict convexity of $-\log$ implies equality in (B.4) if and only if $x_{j}$ takes a single common value across all $j \in J_{+}$ (and if some $j \in J_{+}$ has $x_{j} = 0$, equality holds iff $x_{j} = 0$ for every $j \in J_{+}$). Nonnegativity $x_{j} \ge 0$ is essential: for $x_{1} = -1, x_{2} = 1$ and $a_{1} = a_{2} = 1/2$, $(-1)^{1/2}$ is not real.

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 29-33; manuscript p. 979.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L158-L164). Also: [`result_geometric_mean_inequality_b_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L166-L173)

---

### Result (Loève's cr Inequality B.5)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.14

**Regime.** deterministic; arbitrary real numbers x_1, ..., x_m; exponent r > 0 (0 < r <= 1 in (B.5) and r >= 1 in (B.6))

**Delivers.** power-of-sum inequality for m real numbers and its two-term C_r specialization

**Statement.**
**Loève's** $c_{r}$ **Inequality**. For any real numbers $x_{j}$, and any $0<r \leq 1$,

$$
\left|\sum_{j=1}^{m} x_{j}\right|^{r} \leq \sum_{j=1}^{m}\left|x_{j}\right|^{r} \tag{B.5}
$$

and if $r \geq 1$

$$
\left|\sum_{j=1}^{m} x_{j}\right|^{r} \leq m^{r-1} \sum_{j=1}^{m}\left|x_{j}\right|^{r} . \tag{B.6}
$$

For the important special case $m=2$ we can combine these two inequalities as

$$
|a+b|^{r} \leq C_{r}\left(|a|^{r}+|b|^{r}\right) \tag{B.7}
$$

where $C_{r}=\max \left[1,2^{r-1}\right]$.

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.14."

**Note (addendum).** Mathematical completion (omitted proof of Loève's $c_{r}$ inequality): Assume an integer $m \ge 1$ and real numbers $x_{1}, \dots, x_{m} \in \mathbb{R}$ (with $0^{r} = 0$ for $r > 0$; cf. `hansen_2022_probabilitystatistics :: Theorem 2.14` and Davidson (1994, Theorem 9.28)). *Proof*: By `Result (Triangle Inequality B.1)` and monotonicity of $u \mapsto u^{r}$ on $[0, \infty)$ for $r > 0$, $|\sum_{j=1}^{m} x_{j}|^{r} \le S^{r}$ where $S := \sum_{j=1}^{m} |x_{j}| \ge 0$. (i) Suppose $0 < r \le 1$. If $S = 0$, both sides of (B.5) equal $0$. If $S > 0$, set $b_{j} := |x_{j}|/S \in [0, 1]$; since $1 - r \ge 0$ implies $b_{j} = b_{j}^{r}b_{j}^{1-r} \le b_{j}^{r}$ for every $b_{j} \in [0, 1]$, summing over $j = 1, \dots, m$ yields $1 = \sum_{j=1}^{m} b_{j} \le \sum_{j=1}^{m} b_{j}^{r} = S^{-r}\sum_{j=1}^{m} |x_{j}|^{r}$, whence $|\sum_{j=1}^{m} x_{j}|^{r} \le S^{r} \le \sum_{j=1}^{m} |x_{j}|^{r}$, proving (B.5). (ii) Suppose $r \ge 1$. On $I = [0, \infty)$, $g(u) := u^{r}$ is convex ($g^{\prime\prime}(u) = r(r-1)u^{r-2} \ge 0$ for $u > 0$, continuous at $0$; note $u \mapsto u^{r}$ need not be convex on $\mathbb{R}$, so `Result (Jensen's Inequality B.2)` must be applied to $|x_{j}| \ge 0$). Applying (B.3) to $|x_{1}|, \dots, |x_{m}| \in [0, \infty)$ gives $(m^{-1}\sum_{j=1}^{m} |x_{j}|)^{r} \le m^{-1}\sum_{j=1}^{m} |x_{j}|^{r}$, so $|\sum_{j=1}^{m} x_{j}|^{r} \le S^{r} \le m^{r-1}\sum_{j=1}^{m} |x_{j}|^{r}$, proving (B.6). Setting $m = 2$ in (B.5)–(B.6) yields $|a + b|^{r} \le C_{r}(|a|^{r} + |b|^{r})$ with $C_{r} = 1$ for $0 < r \le 1$ and $C_{r} = 2^{r-1}$ for $r > 1$, i.e., $C_{r} = \max[1, 2^{r-1}]$ in (B.7). The factor $m^{r-1}$ for $r > 1$ is sharp and cannot be replaced by $1$: at $x_{1} = \dots = x_{m} = 1$ and $r = 2$, $m^{2} > m$ for all $m \ge 2$.

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 35-53; manuscript p. 979-980.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L197-L206)

---

### Result (Norm Monotonicity B.8)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.15

**Regime.** deterministic; exponents 0 < t <= s; arbitrary real numbers x_1, ..., x_m

**Delivers.** monotonicity (decreasing in s) of finite-sum ell_s quasi-norms and norms

**Statement.**
**Norm Monotonicity**. If $0<t \leq s$, and any real numbers $x_{j}$,

$$
\left|\sum_{j=1}^{m}\left|x_{j}\right|^{s}\right|^{1 / s} \leq\left|\sum_{j=1}^{m}\left|x_{j}\right|^{t}\right|^{1 / t} . \tag{B.8}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.15."

**Note (addendum).** Mathematical completion (omitted proof of $\ell_{p}$ monotonicity): Assume $m \ge 1$, $x_{1}, \dots, x_{m} \in \mathbb{R}$, and $0 < t \le s < \infty$ (the outer absolute value bars in (B.8) are redundant since $\sum_{j=1}^{m} |x_{j}|^{p} \ge 0$; note also that $\|\boldsymbol{x}\|_{p} := (\sum_{j=1}^{m} |x_{j}|^{p})^{1/p}$ is a true norm only for $p \ge 1$ and a quasi-norm for $0 < p < 1$; cf. `hansen_2022_probabilitystatistics :: Theorem 2.15`). *Proof*: Set $r := t/s \in (0, 1]$ and $y_{j} := |x_{j}|^{s} \ge 0$ for $j = 1, \dots, m$. Applying `Result (Loève's cr Inequality B.5)` (display (B.5)) to $y_{1}, \dots, y_{m}$ with exponent $r \in (0, 1]$ yields $(\sum_{j=1}^{m} |x_{j}|^{s})^{t/s} = (\sum_{j=1}^{m} y_{j})^{r} \le \sum_{j=1}^{m} y_{j}^{r} = \sum_{j=1}^{m} |x_{j}|^{t}$. Raising both nonnegative sides to the power $1/t > 0$ gives $(\sum_{j=1}^{m} |x_{j}|^{s})^{1/s} \le (\sum_{j=1}^{m} |x_{j}|^{t})^{1/t}$, proving (B.8) (and taking $s \to \infty$ gives $\max_{1 \le j \le m} |x_{j}| \le (\sum_{j=1}^{m} |x_{j}|^{t})^{1/t}$). When $0 < t < s$, equality holds in (B.8) if and only if at most one coordinate $x_{j}$ is nonzero. In contrast to probability spaces (`Result (Lyapunov's Inequality B.35)`), the inequality reverses for averages: $(m^{-1}\sum_{j=1}^{m} |x_{j}|^{t})^{1/t} \le (m^{-1}\sum_{j=1}^{m} |x_{j}|^{s})^{1/s}$.

**Note.** Section B.1 Inequalities for Real Numbers. Source passage: Appendix_B/Appendix_B.md, lines 55-59; manuscript p. 980.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L208-L214). Also: [`result_norm_monotonicity_b_8_rpow_sum_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L216-L263), [`result_norm_monotonicity_b_8_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L265-L291)

---

### Result (Triangle Inequality B.9)

**Depends on:** Result (Loève's cr Inequality B.5)

**Regime.** deterministic; vector a in R^m

**Delivers.** Euclidean norm bounded above by ell_1 sum of absolute coordinates

**Statement.**
**Triangle Inequality**. If $\boldsymbol{a}=\left(a_{1}, \ldots, a_{m}\right)^{\prime}$,

$$
\|\boldsymbol{a}\| \leq \sum_{j=1}^{m}\left|a_{j}\right| . \tag{B.9}
$$

**Referenced equations:**

$$
\left|\sum_{j=1}^{m} x_{j}\right|^{r} \leq \sum_{j=1}^{m}\left|x_{j}\right|^{r} \tag{B.5}
$$

**Proof.**
**Proof of Triangle Inequality (B.9)**. Apply the $c_{r}$ inequality (B.5) with $r=1 / 2$ to find

$$
\|\boldsymbol{a}\|=\left|\sum_{j=1}^{m} a_{j}^{2}\right|^{1 / 2} \leq \sum_{j=1}^{m}\left|a_{j}\right| .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $\boldsymbol{a} = (a_{1}, \dots, a_{m})^{\prime} \in \mathbb{R}^{m}$; (B.9) is the $t = 1, s = 2$ specialization $\|\boldsymbol{a}\|_{2} \le \|\boldsymbol{a}\|_{1}$ of `Result (Norm Monotonicity B.8)` (as opposed to the subadditive vector triangle inequality in `Result (Triangle Inequality B.14)`). Because $(\sum_{j=1}^{m} |a_{j}|)^{2} - \sum_{j=1}^{m} a_{j}^{2} = 2\sum_{1 \le i < j \le m} |a_{i}|\,|a_{j}| \ge 0$, equality holds in (B.9) if and only if $|a_{i}|\,|a_{j}| = 0$ for all $i \ne j$, i.e., at most one coordinate of $\boldsymbol{a}$ is nonzero; the companion reverse bound $\|\boldsymbol{a}\|_{1} \le \sqrt{m}\,\|\boldsymbol{a}\|$ follows immediately from `Result (Schwarz Inequality B.12)` applied to $(|a_{1}|, \dots, |a_{m}|)^{\prime}$ and $(1, \dots, 1)^{\prime}$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 63-67; proof lines 385-391; manuscript p. 980.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L295-L300). Also: [`result_triangle_inequality_b_9_reverse`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L302-L313), [`result_triangle_inequality_b_9_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L315-L338)

---

### Result (c2 Inequality B.10)

**Depends on:** Result (Loève's cr Inequality B.5)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** squared Euclidean norm bound (a + b)'(a + b) <= 2 a'a + 2 b'b

**Statement.**
$c_{2}$ **Inequality**. For any $m \times 1$ vectors $\boldsymbol{a}$ and $\boldsymbol{b}$,

$$
(\boldsymbol{a}+\boldsymbol{b})^{\prime}(\boldsymbol{a}+\boldsymbol{b}) \leq 2 \boldsymbol{a}^{\prime} \boldsymbol{a}+2 \boldsymbol{b}^{\prime} \boldsymbol{b} . \tag{B.10}
$$

**Referenced equations:**

$$
\left|\sum_{j=1}^{m} x_{j}\right|^{r} \leq m^{r-1} \sum_{j=1}^{m}\left|x_{j}\right|^{r} . \tag{B.6}
$$

**Proof.**
**Proof of** $c_{2}$ **Inequality (B.10)**. By the $c_{r}$ inequality (B.6) with $r=2,\left(a_{j}+b_{j}\right)^{2} \leq 2 a_{j}^{2}+2 b_{j}^{2}$. Thus

$$
(\boldsymbol{a}+\boldsymbol{b})^{\prime}(\boldsymbol{a}+\boldsymbol{b})=\sum_{j=1}^{m}\left(a_{j}+b_{j}\right)^{2} \leq 2 \sum_{j=1}^{m} a_{j}^{2}+2 \sum_{j=1}^{m} b_{j}^{2}=2 \boldsymbol{a}^{\prime} \boldsymbol{a}+2 \boldsymbol{b}^{\prime} \boldsymbol{b} .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $\boldsymbol{a}, \boldsymbol{b} \in \mathbb{R}^{m}$. Beyond the printed coordinatewise reduction to (B.7) at $r = 2$, the exact parallelogram law $\|\boldsymbol{a} + \boldsymbol{b}\|^{2} + \|\boldsymbol{a} - \boldsymbol{b}\|^{2} = 2\|\boldsymbol{a}\|^{2} + 2\|\boldsymbol{b}\|^{2}$ holds in every real inner-product space (`parallelogram_law_with_norm` in `Mathlib`), giving $2\|\boldsymbol{a}\|^{2} + 2\|\boldsymbol{b}\|^{2} - \|\boldsymbol{a} + \boldsymbol{b}\|^{2} = \|\boldsymbol{a} - \boldsymbol{b}\|^{2} \ge 0$ directly and showing that equality holds in (B.10) if and only if $\boldsymbol{a} = \boldsymbol{b}$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 69-73; proof lines 393-399; manuscript p. 980.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L340-L346). Also: [`result_c2_inequality_b_10_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L356-L367)

---

### Result (Hölder's Inequality B.11)

**Depends on:** Result (Geometric Mean Inequality B.4), Result (Triangle Inequality B.1)

**Regime.** deterministic; conjugate exponents p > 1 and q > 1 with 1/p + 1/q = 1; m x 1 vectors a and b

**Delivers.** Hölder bound |a'b| <= ||a||_p ||b||_q for inner products of vectors

**Statement.**
**Hölder's Inequality**. If $p>1, q>1$, and $1 / p+1 / q=1$, then for any $m \times 1$ vectors $\boldsymbol{a}$ and $\boldsymbol{b}$,

$$
\left|\boldsymbol{a}^{\prime} \boldsymbol{b}\right| \leq\|\boldsymbol{a}\|_{p}\|\boldsymbol{b}\|_{q} . \tag{B.11}
$$

**Referenced equations:**

$$
\left|\sum_{j=1}^{m} x_{j}\right| \leq \sum_{j=1}^{m}\left|x_{j}\right| . \tag{B.1}
$$

$$
x_{1}^{a_{1}} x_{2}^{a_{2}} \cdots x_{m}^{a_{m}} \leq \sum_{j=1}^{m} a_{j} x_{j} . \tag{B.4}
$$

**Proof.**
**Proof of Hölder's Inequality (B.11)**. Without loss of generality assume $\sum_{j=1}^{m}\left|a_{j}\right|^{p}=\|\boldsymbol{a}\|_{p}^{p}=1$ and $\sum_{j=1}^{m}\left|b_{j}\right|^{q}=\|\boldsymbol{b}\|_{q}^{q}=1$. By the geometric mean inequality (B.4)

$$
\left|a_{j} b_{j}\right| \leq\left|a_{j}\right|\left|b_{j}\right| \leq \frac{\left|a_{j}\right|^{p}}{p}+\frac{\left|b_{j}\right|^{q}}{q} . \tag{B.53}
$$

By the Triangle inequality (B.1), (B.53), the assumptions $\sum_{j=1}^{m}\left|a_{j}\right|^{p}=1, \sum_{j=1}^{m}\left|b_{j}\right|^{q}=1$, and $1 / p+1 / q=1$

$$
\begin{aligned}
\left|\boldsymbol{a}^{\prime} \boldsymbol{b}\right| & =\left|\sum_{j=1}^{m} a_{j} b_{j}\right| \\
& \leq \sum_{j=1}^{m}\left|a_{j} b_{j}\right| \\
& \leq \sum_{j=1}^{m}\left(\frac{\left|a_{j}\right|^{p}}{p}+\frac{\left|b_{j}\right|^{q}}{q}\right) \\
& =\frac{1}{p}+\frac{1}{q}=1
\end{aligned}
$$

which is (B.11).

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, $\boldsymbol{a}, \boldsymbol{b} \in \mathbb{R}^{m}$, and conjugate exponents $p, q \in (1, \infty)$ satisfying $\frac{1}{p} + \frac{1}{q} = 1$ (`Real.inner_le_Lp_mul_Lq` in `Mathlib`; Horn and Johnson (2012, Section 5.1)). In the printed proof, normalizing to $\|\boldsymbol{a}\|_{p} = \|\boldsymbol{b}\|_{q} = 1$ via $\tilde{\boldsymbol{a}} := \boldsymbol{a}/\|\boldsymbol{a}\|_{p}$ and $\tilde{\boldsymbol{b}} := \boldsymbol{b}/\|\boldsymbol{b}\|_{q}$ implicitly requires $\|\boldsymbol{a}\|_{p} > 0$ and $\|\boldsymbol{b}\|_{q} > 0$: if $\boldsymbol{a} = \boldsymbol{0}$ or $\boldsymbol{b} = \boldsymbol{0}$, then $a_{j}b_{j} = 0$ for all $j$, so all three expressions in (B.11) equal $0$ and hold trivially; when $\|\boldsymbol{a}\|_{p} > 0$ and $\|\boldsymbol{b}\|_{q} > 0$, Young's inequality $|\tilde{a}_{j}\tilde{b}_{j}| \le |\tilde{a}_{j}|^{p}/p + |\tilde{b}_{j}|^{q}/q$ summed over $j = 1, \dots, m$ gives $\sum_{j=1}^{m} |\tilde{a}_{j}\tilde{b}_{j}| \le \frac{1}{p} + \frac{1}{q} = 1$, and multiplying by $\|\boldsymbol{a}\|_{p}\|\boldsymbol{b}\|_{q}$ yields (B.11). At the boundary pair $p = 1, q = \infty$ ($\|\boldsymbol{b}\|_{\infty} := \max_{1 \le j \le m} |b_{j}|$), $|\boldsymbol{a}^{\prime}\boldsymbol{b}| \le \sum_{j=1}^{m} |a_{j}b_{j}| \le \|\boldsymbol{a}\|_{1}\|\boldsymbol{b}\|_{\infty}$ also holds. For $p, q \in (1, \infty)$, equality holds in $\sum_{j=1}^{m} |a_{j}b_{j}| \le \|\boldsymbol{a}\|_{p}\|\boldsymbol{b}\|_{q}$ iff $(|a_{1}|^{p}, \dots, |a_{m}|^{p})$ and $(|b_{1}|^{q}, \dots, |b_{m}|^{q})$ are linearly dependent, and in $|\boldsymbol{a}^{\prime}\boldsymbol{b}| \le \|\boldsymbol{a}\|_{p}\|\boldsymbol{b}\|_{q}$ iff in addition $a_{j}b_{j}$ has constant sign across all $j$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 75-79; proof lines 401-418; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L369-L384). Also: [`result_h_lder_s_inequality_one_top`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L394-L405)

---

### Result (Schwarz Inequality B.12)

**Depends on:** Result (Hölder's Inequality B.11)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** Cauchy-Schwarz inner-product bound |a'b| <= ||a|| ||b||

**Statement.**
**Schwarz Inequality**. For any $m \times 1$ vectors $\boldsymbol{a}$ and $\boldsymbol{b}$,

$$
\left|\boldsymbol{a}^{\prime} \boldsymbol{b}\right| \leq\|\boldsymbol{a}\|\|\boldsymbol{b}\| . \tag{B.12}
$$

**Referenced equations:**

$$
\left|\boldsymbol{a}^{\prime} \boldsymbol{b}\right| \leq\|\boldsymbol{a}\|_{p}\|\boldsymbol{b}\|_{q} . \tag{B.11}
$$

**Proof.**
**Proof of Schwarz Inequality (B.12)**. This is a special case of Hölder's inequality (B.11) with $p=q=2$.

$$
\left|\boldsymbol{a}^{\prime} \boldsymbol{b}\right| \leq \sum_{j=1}^{m}\left|a_{j} b_{j}\right| \leq\|\boldsymbol{a}\|\|\boldsymbol{b}\| .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $\boldsymbol{a}, \boldsymbol{b} \in \mathbb{R}^{m}$ (`abs_real_inner_le_norm` in `Mathlib`; Horn and Johnson (2012, Theorem 5.1.4)). Specializing the equality conditions of `Result (Hölder's Inequality B.11)` at $p = q = 2$ (or expanding $0 \le \|\|\boldsymbol{b}\|\boldsymbol{a} \pm \|\boldsymbol{a}\|\boldsymbol{b}\|^{2}$), equality holds in $\sum_{j=1}^{m} |a_{j}b_{j}| \le \|\boldsymbol{a}\|\,\|\boldsymbol{b}\|$ if and only if $(|a_{1}|, \dots, |a_{m}|)^{\prime}$ and $(|b_{1}|, \dots, |b_{m}|)^{\prime}$ are linearly dependent, and equality holds in $|\boldsymbol{a}^{\prime}\boldsymbol{b}| \le \|\boldsymbol{a}\|\,\|\boldsymbol{b}\|$ if and only if $\boldsymbol{a}$ and $\boldsymbol{b}$ are linearly dependent in $\mathbb{R}^{m}$ ($\boldsymbol{a} = \boldsymbol{0}$ or $\boldsymbol{b} = c\boldsymbol{a}$ for some $c \in \mathbb{R}$).

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 81-85; proof lines 420-426; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L407-L411). Also: [`result_schwarz_inequality_b_12_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L413-L418)

---

### Result (Minkowski's Inequality B.13)

**Depends on:** Result (Triangle Inequality B.1), Result (Hölder's Inequality B.11)

**Regime.** deterministic; m x 1 vectors a and b; exponent p >= 1

**Delivers.** triangle inequality for the vector ell_p norm ||a + b||_p <= ||a||_p + ||b||_p

**Statement.**
**Minkowski's Inequality**. For any $m \times 1$ vectors $\boldsymbol{a}$ and $\boldsymbol{b}$, and any $p \geq 1$,

$$
\|\boldsymbol{a}+\boldsymbol{b}\|_{p} \leq\|\boldsymbol{a}\|_{p}+\|\boldsymbol{b}\|_{p} . \tag{B.13}
$$

**Referenced equations:**

$$
\left|\sum_{j=1}^{m} x_{j}\right| \leq \sum_{j=1}^{m}\left|x_{j}\right| . \tag{B.1}
$$

$$
\left|\boldsymbol{a}^{\prime} \boldsymbol{b}\right| \leq\|\boldsymbol{a}\|_{p}\|\boldsymbol{b}\|_{q} . \tag{B.11}
$$

**Proof.**
**Proof of Minkowski's Inequality (B.13)**. Set $q=p /(p-1)$ so that $1 / p+1 / q=1$. Using the triangle inequality for real numbers (B.1) and two applications of Hölder's inequality (B.11)

$$
\begin{aligned}
\|\boldsymbol{a}+\boldsymbol{b}\|_{p}^{p} & =\sum_{j=1}^{m}\left|a_{j}+b_{j}\right|^{p} \\
& =\sum_{j=1}^{m}\left|a_{j}+b_{j}\right|\left|a_{j}+b_{j}\right|^{p-1} \\
& \leq \sum_{j=1}^{m}\left|a_{j}\right|\left|a_{j}+b_{j}\right|^{p-1}+\sum_{j=1}^{m}\left|b_{j}\right|\left|a_{j}+b_{j}\right|^{p-1} \\
& \leq\|\boldsymbol{a}\|_{p}\left(\sum_{j=1}^{m}\left|a_{j}+b_{j}\right|^{(p-1) q}\right)^{1 / q}+\|\boldsymbol{b}\|_{p}\left(\sum_{j=1}^{m}\left|a_{j}+b_{j}\right|^{(p-1) q}\right)^{1 / q} \\
& =\left(\|\boldsymbol{a}\|_{p}+\|\boldsymbol{b}\|_{p}\right)\|\boldsymbol{a}+\boldsymbol{b}\|_{p}^{p-1} .
\end{aligned}
$$

Solving, we find (B.13).

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, $\boldsymbol{a}, \boldsymbol{b} \in \mathbb{R}^{m}$, and $1 \le p < \infty$ (`Real.Lp_add_le` in `Mathlib`; Horn and Johnson (2012, Eq. (B9))). Two edge cases in the printed proof require separate handling: (i) when $p = 1$, $q = p/(p-1)$ is undefined, and (B.13) instead follows directly by summing $|a_{j} + b_{j}| \le |a_{j}| + |b_{j}|$ (`Result (Triangle Inequality B.1)`) over $j = 1, \dots, m$; (ii) when $1 < p < \infty$, solving $\|\boldsymbol{a} + \boldsymbol{b}\|_{p}^{p} \le (\|\boldsymbol{a}\|_{p} + \|\boldsymbol{b}\|_{p})\|\boldsymbol{a} + \boldsymbol{b}\|_{p}^{p-1}$ divides by $\|\boldsymbol{a} + \boldsymbol{b}\|_{p}^{p-1}$, so one first observes that if $\|\boldsymbol{a} + \boldsymbol{b}\|_{p} = 0$ then $0 \le \|\boldsymbol{a}\|_{p} + \|\boldsymbol{b}\|_{p}$ is immediate, and otherwise $\|\boldsymbol{a} + \boldsymbol{b}\|_{p}^{p-1} > 0$ permits division (noting $(p - 1)q = p$ so $(\sum_{j=1}^{m} |a_{j} + b_{j}|^{(p-1)q})^{1/q} = \|\boldsymbol{a} + \boldsymbol{b}\|_{p}^{p-1}$). The $p = \infty$ counterpart $\max_{j}|a_{j} + b_{j}| \le \max_{j}|a_{j}| + \max_{j}|b_{j}|$ also holds, whereas $p \ge 1$ cannot be relaxed to $0 < p < 1$: for $m = 2$, $p = 1/2$, $\boldsymbol{a} = (1, 0)^{\prime}$, and $\boldsymbol{b} = (0, 1)^{\prime}$, $\|\boldsymbol{a} + \boldsymbol{b}\|_{1/2} = 4 > 2 = \|\boldsymbol{a}\|_{1/2} + \|\boldsymbol{b}\|_{1/2}$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 87-91; proof lines 428-440; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L420-L427). Also: [`result_minkowski_s_inequality_b_top`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L429-L436)

---

### Result (Triangle Inequality B.14)

**Depends on:** Result (Minkowski's Inequality B.13)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** triangle inequality for the Euclidean vector norm ||a + b|| <= ||a|| + ||b||

**Statement.**
**Triangle Inequality**. For any $m \times 1$ vectors $\boldsymbol{a}$ and $\boldsymbol{b}$,

$$
\|\boldsymbol{a}+\boldsymbol{b}\| \leq\|\boldsymbol{a}\|+\|\boldsymbol{b}\| . \tag{B.14}
$$

**Referenced equations:**

$$
\|\boldsymbol{a}+\boldsymbol{b}\|_{p} \leq\|\boldsymbol{a}\|_{p}+\|\boldsymbol{b}\|_{p} . \tag{B.13}
$$

**Proof.**
**Proof of Triangle Inequality (B.14)**. This is Minkowski's inequality (B.13) with $p=2$.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $\boldsymbol{a}, \boldsymbol{b} \in \mathbb{R}^{m}$ (`norm_add_le` in `Mathlib`; Horn and Johnson (2012, Lemma 5.1.2)). Since $\|\boldsymbol{a} + \boldsymbol{b}\|^{2} = \|\boldsymbol{a}\|^{2} + 2\boldsymbol{a}^{\prime}\boldsymbol{b} + \|\boldsymbol{b}\|^{2} \le (\|\boldsymbol{a}\| + \|\boldsymbol{b}\|)^{2}$, equality holds in (B.14) if and only if $\boldsymbol{a}^{\prime}\boldsymbol{b} = \|\boldsymbol{a}\|\,\|\boldsymbol{b}\|$, i.e., $\boldsymbol{a} = \boldsymbol{0}$ or $\boldsymbol{b} = c\boldsymbol{a}$ for some nonnegative scalar $c \ge 0$; applying (B.14) to $(\boldsymbol{a} - \boldsymbol{b}) + \boldsymbol{b}$ and $(\boldsymbol{b} - \boldsymbol{a}) + \boldsymbol{a}$ also yields the reverse triangle inequality $|\|\boldsymbol{a}\| - \|\boldsymbol{b}\|| \le \|\boldsymbol{a} - \boldsymbol{b}\|$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 93-97; proof lines 442-442; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L438-L442). Also: [`result_triangle_inequality_b_14_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L444-L459)

---

### Result (Schwarz Matrix Inequality B.15)

**Depends on:** Result (Schwarz Inequality B.12)

**Regime.** deterministic; m x k matrix A and k x m matrix B; Frobenius and spectral norms

**Delivers.** submultiplicativity ||AB|| <= ||A|| ||B|| for Frobenius and spectral matrix norms

**Statement.**
**Schwarz Matrix Inequality**. For any $m \times k$ and $k \times m$ matrices $\boldsymbol{A}$ and $\boldsymbol{B}$, and both the Frobenius and spectral norms,

$$
\|\boldsymbol{A} \boldsymbol{B}\| \leq\|\boldsymbol{A}\|\|\boldsymbol{B}\| . \tag{B.15}
$$

**Referenced equations:**

$$
\left|\boldsymbol{a}^{\prime} \boldsymbol{b}\right| \leq\|\boldsymbol{a}\|\|\boldsymbol{b}\| . \tag{B.12}
$$

**Proof.**
**Proof of Schwarz Matrix Inequality (B.15)**. The inequality holds for the spectral norm because it is an induced norm. Now consider the Frobenius norm. Partition $\boldsymbol{A}^{\prime}=\left[\boldsymbol{a}_{1}, \ldots, \boldsymbol{a}_{n}\right]$ and $\boldsymbol{B}=\left[\boldsymbol{b}_{1}, \ldots, \boldsymbol{b}_{n}\right]$. Then by partitioned matrix multiplication, the definition of the Frobenius norm and the Schwarz inequality (B.12)

$$
\begin{aligned}
\|\boldsymbol{A} \boldsymbol{B}\|_{F} & =\left\|\begin{array}{ccc}
\boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{2} & \cdots \\
\boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{2} & \cdots \\
\vdots & \vdots & \ddots
\end{array}\right\|_{F} \\
& \leq\left\|\begin{array}{ccc}
\left\|\boldsymbol{a}_{1}\right\|\left\|\boldsymbol{b}_{1}\right\| & \left\|\boldsymbol{a}_{1}\right\|\left\|\boldsymbol{b}_{2}\right\| & \cdots \\
\left\|\boldsymbol{a}_{2}\right\|\left\|\boldsymbol{b}_{1}\right\| & \left\|\boldsymbol{a}_{2}\right\|\left\|\boldsymbol{b}_{2}\right\| & \cdots \\
\vdots & \vdots & \ddots
\end{array}\right\|_{F} \\
& =\left(\sum_{i=1}^{m} \sum_{j=1}^{m}\left\|\boldsymbol{a}_{i}\right\|^{2}\left\|\boldsymbol{b}_{j}\right\|^{2}\right)^{1 / 2} \\
& =\left(\sum_{i=1}^{m}\left\|\boldsymbol{a}_{i}\right\|^{2}\right)^{1 / 2}\left(\sum_{i=1}^{m}\left\|\boldsymbol{b}_{i}\right\|^{2}\right)^{1 / 2} \\
& =\left(\sum_{i=1}^{k} \sum_{j=1}^{m} \boldsymbol{a}_{j i}^{2}\right)^{1 / 2}\left(\sum_{i=1}^{m} \sum_{j=1}^{k}\left\|\boldsymbol{b}_{j i}\right\|^{2}\right)^{1 / 2} \\
& =\|\boldsymbol{A}\|_{F}\|\boldsymbol{B}\|_{F} .
\end{aligned}
$$

**Note (printed slip).** The proof partitions $\boldsymbol{A}^{\prime} = [\boldsymbol{a}_1, \ldots, \boldsymbol{a}_n]$ and $\boldsymbol{B} = [\boldsymbol{b}_1, \ldots, \boldsymbol{b}_n]$ with upper index $n$, whereas $\boldsymbol{A}$ is $m \times k$ and $\boldsymbol{B}$ is $k \times m$ so both partitions have $m$ columns (matching $\sum_{i=1}^m \sum_{j=1}^m$ below); in the second-to-last line of the display the scalar matrix entries are written $\boldsymbol{a}_{ji}^2$ and $\|\boldsymbol{b}_{ji}\|^2$, for $a_{ji}^2$ and $b_{ji}^2$.

**Note (addendum).** Mathematical completion: Submultiplicativity (B.15) holds for all conformable rectangular matrices $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ and $\boldsymbol{B} \in \mathbb{R}^{k \times n}$ ($m, k, n \ge 1$), under either the spectral norm $\|\boldsymbol{M}\| = \|\boldsymbol{M}\|_{2} = \sup_{\|\boldsymbol{x}\| = 1} \|\boldsymbol{Mx}\|$ (`Definition (A.23 spectral norm)` and `Result (A.23 spectral norm induced by the Euclidean norm)`) or the Frobenius norm $\|\boldsymbol{M}\|_{F} := (\operatorname{tr}(\boldsymbol{M}^{\prime}\boldsymbol{M}))^{1/2}$ (`Definition (A.23 Frobenius norm)`; Horn and Johnson (2012, Theorem 5.6.2) and Horn and Johnson (2012, Example 5.6.6)), whereas the printed proof restricts to $n = m$. For arbitrary $m, k, n \ge 1$: under the spectral norm, for any $\boldsymbol{x} \in \mathbb{R}^{n}$ with $\|\boldsymbol{x}\| = 1$, either $\boldsymbol{Bx} = \boldsymbol{0}$ so $\|\boldsymbol{ABx}\| = 0 \le \|\boldsymbol{A}\|\,\|\boldsymbol{B}\|$, or $\boldsymbol{Bx} \ne \boldsymbol{0}$ so $\|\boldsymbol{ABx}\| = \|\boldsymbol{A}(\boldsymbol{Bx}/\|\boldsymbol{Bx}\|)\|\,\|\boldsymbol{Bx}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{B}\|$, and taking $\sup_{\|\boldsymbol{x}\| = 1}$ gives $\|\boldsymbol{AB}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{B}\|$; under the Frobenius norm, partitioning $\boldsymbol{A}^{\prime} = [\boldsymbol{a}_{1}, \dots, \boldsymbol{a}_{m}]$ ($k \times m$) and $\boldsymbol{B} = [\boldsymbol{b}_{1}, \dots, \boldsymbol{b}_{n}]$ ($k \times n$) and applying `Result (Schwarz Inequality B.12)` gives $\|\boldsymbol{AB}\|_{F}^{2} = \sum_{i=1}^{m}\sum_{j=1}^{n} (\boldsymbol{a}_{i}^{\prime}\boldsymbol{b}_{j})^{2} \le (\sum_{i=1}^{m} \|\boldsymbol{a}_{i}\|^{2})(\sum_{j=1}^{n} \|\boldsymbol{b}_{j}\|^{2}) = \|\boldsymbol{A}\|_{F}^{2}\|\boldsymbol{B}\|_{F}^{2}$.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 101-105; proof lines 444-465; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L847-L861)

---

### Result (Triangle Inequality B.16)

**Depends on:** Result (Triangle Inequality B.14)

**Regime.** deterministic; m x k matrices A and B; Frobenius and spectral norms

**Delivers.** triangle inequality ||A + B|| <= ||A|| + ||B|| for Frobenius and spectral matrix norms

**Statement.**
**Triangle Inequality**. For any $m \times k$ matrices $\boldsymbol{A}$ and $\boldsymbol{B}$, and both the Frobenius and spectral norms,

$$
\|\boldsymbol{A}+\boldsymbol{B}\| \leq\|\boldsymbol{A}\|+\|\boldsymbol{B}\| . \tag{B.16}
$$

**Referenced equations:**

$$
\|\boldsymbol{a}+\boldsymbol{b}\| \leq\|\boldsymbol{a}\|+\|\boldsymbol{b}\| . \tag{B.14}
$$

**Proof.**
**Proof of Triangle Inequality (B.16)**. The inequality holds for the spectral norm because it is an induced norm. Now consider the Frobenius norm. Let $\boldsymbol{a}=\operatorname{vec}(\boldsymbol{A})$ and $\boldsymbol{b}=\operatorname{vec}(\boldsymbol{B})$. Then by the definition of the Frobenius norm and the triangle inequality (B.14)

$$
\|\boldsymbol{A}+\boldsymbol{B}\|_{F}=\|\operatorname{vec}(\boldsymbol{A}+\boldsymbol{B})\|_{F}=\|\boldsymbol{a}+\boldsymbol{b}\| \leq\|\boldsymbol{a}\|+\|\boldsymbol{b}\|=\|\boldsymbol{A}\|_{F}+\|\boldsymbol{B}\|_{F} .
$$

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{m \times k}$, under either the spectral norm $\|\cdot\|$ or the Frobenius norm $\|\cdot\|_{F}$ (Horn and Johnson (2012, Section 5.6)). For the Frobenius norm, in the printed proof $\boldsymbol{a} = \operatorname{vec}\boldsymbol{A} \in \mathbb{R}^{mk}$ and $\boldsymbol{b} = \operatorname{vec}\boldsymbol{B} \in \mathbb{R}^{mk}$ satisfy $\|\boldsymbol{A} + \boldsymbol{B}\|_{F} = \|\boldsymbol{a} + \boldsymbol{b}\| \le \|\boldsymbol{a}\| + \|\boldsymbol{b}\| = \|\boldsymbol{A}\|_{F} + \|\boldsymbol{B}\|_{F}$ by `Result (Triangle Inequality B.14)` (reading Euclidean vector norm $\|\boldsymbol{a} + \boldsymbol{b}\|$ in place of $\|\boldsymbol{a} + \boldsymbol{b}\|_{F}$). For the rectangular spectral norm, since $\lambda_{\max}((\boldsymbol{A} + \boldsymbol{B})^{\prime}(\boldsymbol{A} + \boldsymbol{B}))^{1/2} = \sup_{\|\boldsymbol{x}\| = 1} \|(\boldsymbol{A} + \boldsymbol{B})\boldsymbol{x}\|$ (`Result (A.23 spectral norm induced by the Euclidean norm)`), `Result (Triangle Inequality B.14)` gives $\|(\boldsymbol{A} + \boldsymbol{B})\boldsymbol{x}\| \le \|\boldsymbol{Ax}\| + \|\boldsymbol{Bx}\| \le \|\boldsymbol{A}\| + \|\boldsymbol{B}\|$ for every unit vector $\boldsymbol{x} \in \mathbb{R}^{k}$, and taking the supremum over $\|\boldsymbol{x}\| = 1$ yields $\|\boldsymbol{A} + \boldsymbol{B}\| \le \|\boldsymbol{A}\| + \|\boldsymbol{B}\|$ directly without cross-terms.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 107-111; proof lines 467-473; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L863-L876)

---

### Result (Trace Inequality B.17)

**Depends on:** Theorem A.3

**Regime.** deterministic; m x m symmetric matrix A and positive semi-definite m x m matrix B >= 0

**Delivers.** upper bound tr(AB) <= ||A|| tr(B)

**Statement.**
**Trace Inequality**. For any $m \times m$ matrices $\boldsymbol{A}$ and $\boldsymbol{B}$ such that $\boldsymbol{A}$ is symmetric and $\boldsymbol{B} \geq 0$,

$$
\operatorname{tr}(\boldsymbol{A} \boldsymbol{B}) \leq\|\boldsymbol{A}\| \operatorname{tr}(\boldsymbol{B}) . \tag{B.17}
$$

**Proof.**
**Proof of Trace Inequality (B.17)**. By the spectral decomposition for symmetric matices, $\boldsymbol{A}=\boldsymbol{H} \Lambda \boldsymbol{H}^{\prime}$ where $\Lambda$ has the eigenvalues $\lambda_{j}$ of $\boldsymbol{A}$ on its diagonal and $\boldsymbol{H}$ is orthonormal. Define $\boldsymbol{C}=\boldsymbol{H}^{\prime} \boldsymbol{B} \boldsymbol{H}$ which has non-negative diagonal elements $C_{j j}$ because $\boldsymbol{B}$ is positive semi-definite. Then

$$
\operatorname{tr}(\boldsymbol{A B})=\operatorname{tr}(\Lambda \boldsymbol{C})=\sum_{j=1}^{m} \lambda_{j} C_{j j} \leq \max _{j}\left|\lambda_{j}\right| \sum_{j=1}^{m} C_{j j}=\|\boldsymbol{A}\|_{2} \operatorname{tr}(\boldsymbol{C})
$$

where the inequality uses the fact that $C_{j j} \geq 0$. Note that

$$
\operatorname{tr}(\boldsymbol{C})=\operatorname{tr}\left(\boldsymbol{H}^{\prime} \boldsymbol{B} \boldsymbol{H}\right)=\operatorname{tr}\left(\boldsymbol{H} \boldsymbol{H}^{\prime} \boldsymbol{B}\right)=\operatorname{tr}(\boldsymbol{B})
$$

because $\boldsymbol{H}$ is orthonormal. Thus $\operatorname{tr}(\boldsymbol{A} \boldsymbol{B}) \leq\|\boldsymbol{A}\|_{2} \operatorname{tr}(\boldsymbol{B})$ as stated.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, symmetric $\boldsymbol{A} \in \mathbb{R}^{m \times m}$, and symmetric positive semidefinite $\boldsymbol{B} \in \mathbb{R}^{m \times m}$ ($\boldsymbol{B} \ge 0$). In the printed proof, orthogonality $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{m}$ implies $\boldsymbol{C} = \boldsymbol{H}^{\prime}\boldsymbol{BH} \ge 0$, so every diagonal entry satisfies $C_{jj} = \boldsymbol{h}_{j}^{\prime}\boldsymbol{Bh}_{j} \ge 0$, justifying multiplication of $\lambda_{\min}(\boldsymbol{A}) \le \lambda_{j} \le \lambda_{\max}(\boldsymbol{A})$ by $C_{jj} \ge 0$ to obtain the two-sided bound $\lambda_{\min}(\boldsymbol{A})\operatorname{tr}(\boldsymbol{B}) \le \operatorname{tr}(\boldsymbol{AB}) \le \lambda_{\max}(\boldsymbol{A})\operatorname{tr}(\boldsymbol{B})$ and hence $|\operatorname{tr}(\boldsymbol{AB})| \le \|\boldsymbol{A}\|\operatorname{tr}(\boldsymbol{B})$ (sharpened by Ruhe's / von Neumann's eigenvalue trace inequality $\sum_{j=1}^{m} \lambda_{j}^{\downarrow}(\boldsymbol{A})\lambda_{m+1-j}^{\downarrow}(\boldsymbol{B}) \le \operatorname{tr}(\boldsymbol{AB}) \le \sum_{j=1}^{m} \lambda_{j}^{\downarrow}(\boldsymbol{A})\lambda_{j}^{\downarrow}(\boldsymbol{B})$ in Horn and Johnson (2012, Theorem 4.3.53)). Positive semidefiniteness of $\boldsymbol{B}$ is essential for (B.17), and symmetry of $\boldsymbol{A}$ is essential only for the bound $\operatorname{tr}(\boldsymbol{AB}) \le \lambda_{\max}(\boldsymbol{A})\operatorname{tr}(\boldsymbol{B})$: if $\boldsymbol{B}$ is indefinite, $\boldsymbol{A} = \boldsymbol{B} = \operatorname{diag}(1, -1)$ gives $\operatorname{tr}(\boldsymbol{AB}) = 2 > 0 = \lambda_{\max}(\boldsymbol{A})\operatorname{tr}(\boldsymbol{B})$; if $\boldsymbol{A}$ is asymmetric, $\boldsymbol{A} = \boldsymbol{e}_{1}\boldsymbol{e}_{2}^{\prime} \in \mathbb{R}^{2 \times 2}$ ($\lambda_{\max}(\boldsymbol{A}) = 0$) and $\boldsymbol{B} = \mathbf{1}_{2}\mathbf{1}_{2}^{\prime} \ge 0$ ($\mathbf{1}_{2} = (1, 1)^{\prime}$) give $\operatorname{tr}(\boldsymbol{AB}) = 1 > 0 = \lambda_{\max}(\boldsymbol{A})\operatorname{tr}(\boldsymbol{B})$ (whereas $|\operatorname{tr}(\boldsymbol{AB})| \le \|\boldsymbol{A}\|\operatorname{tr}(\boldsymbol{B})$ still holds for arbitrary square $\boldsymbol{A}$ and symmetric $\boldsymbol{B} \ge 0$ by spectrally decomposing $\boldsymbol{B}$).

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 113-117; proof lines 475-487; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L788-L811)

---

### Result (Quadratic Inequality B.18)

**Depends on:** Result (Trace Inequality B.17)

**Regime.** deterministic; m x 1 vector b and m x m symmetric matrix A

**Delivers.** quadratic-form bound b'Ab <= ||A|| b'b

**Statement.**
**Quadratic Inequality**. For any $m \times 1$ $\boldsymbol{b}$ and $m \times m$ symmetric matrix $\boldsymbol{A}$,

$$
\boldsymbol{b}^{\prime} \boldsymbol{A} \boldsymbol{b} \leq\|\boldsymbol{A}\| \boldsymbol{b}^{\prime} \boldsymbol{b} . \tag{B.18}
$$

**Referenced equations:**

$$
\operatorname{tr}(\boldsymbol{A} \boldsymbol{B}) \leq\|\boldsymbol{A}\| \operatorname{tr}(\boldsymbol{B}) . \tag{B.17}
$$

**Proof.**
**Proof of Quadratic Inequality (B.18)**. In the trace inequality (B.17) set $\boldsymbol{B}=\boldsymbol{b} \boldsymbol{b}^{\prime}$ and note $\operatorname{tr}(\boldsymbol{A} \boldsymbol{B})=\boldsymbol{b}^{\prime} \boldsymbol{A} \boldsymbol{b}$ and $\operatorname{tr}(\boldsymbol{B})=\boldsymbol{b}^{\prime} \boldsymbol{b}$.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, symmetric $\boldsymbol{A} \in \mathbb{R}^{m \times m}$, and $\boldsymbol{b} \in \mathbb{R}^{m}$. Applying the same trace argument to $-\boldsymbol{A}$ (or Rayleigh's theorem, Horn and Johnson (2012, Theorem 4.2.2)) gives the two-sided Rayleigh–Ritz sandwich $\lambda_{\min}(\boldsymbol{A})\|\boldsymbol{b}\|^{2} \le \boldsymbol{b}^{\prime}\boldsymbol{Ab} \le \lambda_{\max}(\boldsymbol{A})\|\boldsymbol{b}\|^{2}$ and hence $|\boldsymbol{b}^{\prime}\boldsymbol{Ab}| \le \|\boldsymbol{A}\|\,\|\boldsymbol{b}\|^{2}$, with equality at the upper (resp. lower) bound iff $\boldsymbol{b}$ lies in the eigenspace of $\boldsymbol{A}$ for $\lambda_{\max}(\boldsymbol{A})$ (resp. $\lambda_{\min}(\boldsymbol{A})$). Symmetry of $\boldsymbol{A}$ is essential for $\boldsymbol{b}^{\prime}\boldsymbol{Ab} \le \lambda_{\max}(\boldsymbol{A})\boldsymbol{b}^{\prime}\boldsymbol{b}$ (not for (B.18) itself, since $|\boldsymbol{b}^{\prime}\boldsymbol{Ab}| \le \|\boldsymbol{A}\|\,\|\boldsymbol{b}\|^{2}$ for every square $\boldsymbol{A}$): for $\boldsymbol{A} = 2\boldsymbol{e}_{1}\boldsymbol{e}_{2}^{\prime} \in \mathbb{R}^{2 \times 2}$ ($\lambda_{\max}(\boldsymbol{A}) = 0$) and $\boldsymbol{b} = (1, 1)^{\prime}$, $\boldsymbol{b}^{\prime}\boldsymbol{Ab} = 2 > 0$ (replace $\boldsymbol{A}$ by $(\boldsymbol{A} + \boldsymbol{A}^{\prime})/2$ when $\boldsymbol{A}$ is asymmetric, or use $|\boldsymbol{x}^{\prime}\boldsymbol{Ay}| \le \|\boldsymbol{A}\|\,\|\boldsymbol{x}\|\,\|\boldsymbol{y}\|$ for rectangular $\boldsymbol{A} \in \mathbb{R}^{m \times k}$).

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 119-123; proof lines 489-489; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L727-L733). Also: [`result_quadratic_inequality_b_18_symmetric_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L744-L786)

---

### Result (Strong Schwarz Matrix Inequality B.19)

**Depends on:** Result (Trace Inequality B.17), Result (Schwarz Matrix Inequality B.15)

**Regime.** deterministic; conformable matrices A and B

**Delivers.** mixed spectral-Frobenius submultiplicative bound ||AB||_F <= ||A|| ||B||_F

**Statement.**
**Strong Schwarz Matrix Inequality**. For any conformable matrices $\boldsymbol{A}$ and $\boldsymbol{B}$,

$$
\|\boldsymbol{A} \boldsymbol{B}\|_{F} \leq\|\boldsymbol{A}\|\|\boldsymbol{B}\|_{F} . \tag{B.19}
$$

**Referenced equations:**

$$
\|\boldsymbol{A} \boldsymbol{B}\| \leq\|\boldsymbol{A}\|\|\boldsymbol{B}\| . \tag{B.15}
$$

$$
\operatorname{tr}(\boldsymbol{A} \boldsymbol{B}) \leq\|\boldsymbol{A}\| \operatorname{tr}(\boldsymbol{B}) . \tag{B.17}
$$

**Proof.**
**Proof of Strong Schwarz Matrix Inequality (B.19)**. By the definition of the Frobenius norm, the property of the trace, the trace inequality (B.17) (noting that both $\boldsymbol{A}^{\prime} \boldsymbol{A}$ and $\boldsymbol{B} \boldsymbol{B}^{\prime}$ are symmetric and positive semidefinite), and the Schwarz matrix inequality (B.15)

$$
\begin{aligned}
\|\boldsymbol{A} \boldsymbol{B}\|_{F} & =\left(\operatorname{tr}\left(\boldsymbol{B}^{\prime} \boldsymbol{A}^{\prime} \boldsymbol{A} \boldsymbol{B}\right)\right)^{1 / 2} \\
& =\left(\operatorname{tr}\left(\boldsymbol{A}^{\prime} \boldsymbol{A} \boldsymbol{B} \boldsymbol{B}^{\prime}\right)\right)^{1 / 2} \\
& \leq\left(\left\|\boldsymbol{A}^{\prime} \boldsymbol{A}\right\|_{2} \operatorname{tr}\left(\boldsymbol{B} \boldsymbol{B}^{\prime}\right)\right)^{1 / 2} \\
& =\|\boldsymbol{A}\|_{2}\|\boldsymbol{B}\|_{F} .
\end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $m, k, n \ge 1$, $\boldsymbol{A} \in \mathbb{R}^{m \times k}$, and $\boldsymbol{B} \in \mathbb{R}^{k \times n}$ (the printed statement and proof do not label the dimensions; the argument is valid for all $m, k, n \ge 1$). In the display of the proof, passing from $\lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A})\operatorname{tr}(\boldsymbol{BB}^{\prime}) = \|\boldsymbol{A}^{\prime}\boldsymbol{A}\|_{2}\|\boldsymbol{B}\|_{F}^{2}$ to $\|\boldsymbol{A}\|_{2}^{2}\|\boldsymbol{B}\|_{F}^{2}$ uses the exact spectral-norm identity $\|\boldsymbol{A}\|_{2} = (\lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}))^{1/2}$ of `Definition (A.23 spectral norm)` (so $\|\boldsymbol{A}^{\prime}\boldsymbol{A}\|_{2} = \lambda_{\max}((\boldsymbol{A}^{\prime}\boldsymbol{A})^{2})^{1/2} = \lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \|\boldsymbol{A}\|_{2}^{2}$, stronger than submultiplicativity (B.15)), together with $\boldsymbol{BB}^{\prime} \ge 0$ and $\operatorname{tr}(\boldsymbol{BB}^{\prime}) = \operatorname{tr}(\boldsymbol{B}^{\prime}\boldsymbol{B}) = \|\boldsymbol{B}\|_{F}^{2}$. Taking transposes and using $\|\boldsymbol{M}^{\prime}\|_{2} = \|\boldsymbol{M}\|_{2}$ (`Theorem A.2` part 4 on $\boldsymbol{M}^{\prime}\boldsymbol{M}$ vs $\boldsymbol{MM}^{\prime}$) and $\|\boldsymbol{M}^{\prime}\|_{F} = \|\boldsymbol{M}\|_{F}$ also yields the companion right-hand inequality $\|\boldsymbol{AB}\|_{F} = \|\boldsymbol{B}^{\prime}\boldsymbol{A}^{\prime}\|_{F} \le \|\boldsymbol{B}^{\prime}\|_{2}\|\boldsymbol{A}^{\prime}\|_{F} = \|\boldsymbol{A}\|_{F}\|\boldsymbol{B}\|_{2}$, so $\|\boldsymbol{AB}\|_{F} \le \min\{\|\boldsymbol{A}\|_{2}\|\boldsymbol{B}\|_{F}, \|\boldsymbol{A}\|_{F}\|\boldsymbol{B}\|_{2}\}$.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 125-129; proof lines 491-502; manuscript p. 981.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L577-L607). Also: [`result_strong_schwarz_matrix_inequality_opNorm_transpose`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L835-L843), [`result_strong_schwarz_matrix_inequality_right`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L882-L892), [`result_strong_schwarz_matrix_inequality_min`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L894-L902)

---

### Result (Norm Equivalence B.20)

**Depends on:** Result (A.23 equivalence of spectral and Frobenius norms)

**Regime.** deterministic; m x k matrix A of rank r

**Delivers.** equivalence bounds ||A|| <= ||A||_F <= sqrt(r) ||A|| between spectral and Frobenius norms

**Statement.**
**Norm Equivalence**. For any $m \times k$ matrix $\boldsymbol{A}$ of rank $r$,

$$
\|\boldsymbol{A}\| \leq\|\boldsymbol{A}\|_{F} \leq \sqrt{r}\|\boldsymbol{A}\| . \tag{B.20}
$$

**Referenced equations:**

$$
\|\boldsymbol{A}\|=\left(\lambda_{\max }\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2} \leq\left(\sum_{j=1}^{k} \lambda_{j}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2}=\|\boldsymbol{A}\|_{F} . \tag{A.18}
$$

$$
\|\boldsymbol{A}\|_{F}=\left(\sum_{j=1}^{k} \lambda_{j}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2}=\left(\sum_{j=1}^{r} \lambda_{j}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2} \leq\left(r \lambda_{\max }\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2}=\sqrt{r}\|\boldsymbol{A}\| . \tag{A.19}
$$

**Proof.**
**Proof of Norm Equivalence (B.20)**. The first inequality was established in (A.18), and the second in (A.19).

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ with $r := \operatorname{rank}(\boldsymbol{A}) \le \min(m, k)$ (when $r = 0$, $\boldsymbol{A} = \boldsymbol{0}$ and $0 \le 0 \le 0$; Horn and Johnson (2012, Section 5.6)). To make the reference to Appendix A self-contained: $\boldsymbol{A}^{\prime}\boldsymbol{A} \in \mathbb{R}^{k \times k}$ is symmetric positive semidefinite with $\operatorname{rank}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{A}) = r$ (`Theorem A.4` parts 1 and 5, with $\operatorname{rank}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{A})$ from `Definition (A.6 matrix rank nonsingularity and inverse)`), so its ordered eigenvalues satisfy $\sigma_{1}^{2} \ge \dots \ge \sigma_{r}^{2} > 0 = \sigma_{r+1}^{2} = \dots = \sigma_{k}^{2}$. By `Definition (A.23 spectral norm)` and `Theorem A.2`, $\|\boldsymbol{A}\|_{2}^{2} = \sigma_{1}^{2} \le \sum_{j=1}^{r} \sigma_{j}^{2} = \operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \|\boldsymbol{A}\|_{F}^{2} \le r\sigma_{1}^{2} = r\|\boldsymbol{A}\|_{2}^{2} \le \min(m, k)\|\boldsymbol{A}\|_{2}^{2}$, and taking square roots yields $\|\boldsymbol{A}\|_{2} \le \|\boldsymbol{A}\|_{F} \le \sqrt{r}\,\|\boldsymbol{A}\|_{2} \le \sqrt{\min(m, k)}\,\|\boldsymbol{A}\|_{2}$ (with left equality iff $r \le 1$, and equality $\|\boldsymbol{A}\|_{F} = \sqrt{r}\,\|\boldsymbol{A}\|_{2}$ iff all $r$ nonzero singular values of $\boldsymbol{A}$ are equal). Note also the exact Kronecker multiplicativity identities $\|\boldsymbol{A} \otimes \boldsymbol{B}\|_{2} = \|\boldsymbol{A}\|_{2}\|\boldsymbol{B}\|_{2}$ and $\|\boldsymbol{A} \otimes \boldsymbol{B}\|_{F} = \|\boldsymbol{A}\|_{F}\|\boldsymbol{B}\|_{F}$ via `Theorem A.7`.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 131-135; proof lines 504-504; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L609-L684). Also: [`result_norm_equivalence_b_20_eq_iff_rank_le_one`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L904-L998), [`result_norm_equivalence_b_20_eq_iff_singular_values_eq`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1000-L1081)

---

### Result (Eigenvalue Product Inequality B.21)

**Depends on:** none

**Regime.** deterministic; m x m real symmetric positive semi-definite matrices A >= 0 and B >= 0

**Delivers.** reality of eigenvalues of AB and two-sided bounds between products of extreme eigenvalues

**Statement.**
**Eigenvalue Product Inequality**. For any $m \times m$ real symmetric matrices $\boldsymbol{A} \geq 0$ and $\boldsymbol{B} \geq 0$, the eigenvalues $\lambda_{\ell}(\boldsymbol{A B})$ are real and satisfy

$$
\lambda_{\mathrm{min}}(\boldsymbol{A}) \lambda_{\mathrm{min}}(\boldsymbol{B}) \leq \lambda_{\ell}(\boldsymbol{A} \boldsymbol{B}) \leq \lambda_{\mathrm{max}}(\boldsymbol{A}) \lambda_{\mathrm{max}}(\boldsymbol{B}) . \tag{B.21}
$$

(Zhang and Zhang, 2006, Corollary 11).

**Proof.** Not proved in source. The book cites (Zhang and Zhang, 2006, Corollary 11).

**Note (addendum).** Mathematical completion (omitted proof of PSD eigenvalue product inequality): Assume $m \ge 1$ and symmetric positive semidefinite matrices $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{m \times m}$ ($\boldsymbol{A} \ge 0, \boldsymbol{B} \ge 0$; cf. Zhang and Zhang (2006, Corollary 11) and Horn and Johnson (2012, Corollary 7.6.2)). Positive semidefiniteness cannot be dropped from either factor: for $\boldsymbol{A} = \operatorname{diag}(1, 0) \ge 0$ and symmetric $\boldsymbol{B} = \operatorname{diag}(-1, 1)$ (or with the two roles swapped), $\boldsymbol{AB} = \operatorname{diag}(-1, 0)$ has the eigenvalue $-1 < 0 = \lambda_{\min}(\boldsymbol{A})\lambda_{\min}(\boldsymbol{B})$, although one positive semidefinite factor still keeps every eigenvalue real (the proof below uses only $\boldsymbol{A} \ge 0$ and the symmetry of $\boldsymbol{B}$ for that); if neither factor is positive semidefinite, even reality can fail: on $\mathbb{R}^{2 \times 2}$ with standard basis $\boldsymbol{e}_{1}, \boldsymbol{e}_{2}$, symmetric $\boldsymbol{A} = \boldsymbol{e}_{1}\boldsymbol{e}_{2}^{\prime} + \boldsymbol{e}_{2}\boldsymbol{e}_{1}^{\prime}$ and symmetric $\boldsymbol{B} = \operatorname{diag}(1, -1)$ yield $\boldsymbol{AB} = -\boldsymbol{e}_{1}\boldsymbol{e}_{2}^{\prime} + \boldsymbol{e}_{2}\boldsymbol{e}_{1}^{\prime}$, whose characteristic polynomial $\lambda^{2} + 1$ has nonreal eigenvalues $\pm i \notin \mathbb{R}$. *Proof*: By `Theorem A.3` and `Theorem A.4`, write $\boldsymbol{A} = \boldsymbol{Q}\boldsymbol{\Lambda}\boldsymbol{Q}^{\prime}$ ($\boldsymbol{Q}$ orthogonal, $\boldsymbol{\Lambda} = \operatorname{diag}(\lambda_{1}(\boldsymbol{A}), \dots, \lambda_{m}(\boldsymbol{A}))$ with $\lambda_{j}(\boldsymbol{A}) \ge 0$) and form the symmetric PSD square root $\boldsymbol{A}^{1/2} := \boldsymbol{Q}\boldsymbol{\Lambda}^{1/2}\boldsymbol{Q}^{\prime} \ge 0$ satisfying $(\boldsymbol{A}^{1/2})^{2} = \boldsymbol{A}$, $\lambda_{\min}(\boldsymbol{A}^{1/2}) = \lambda_{\min}(\boldsymbol{A})^{1/2}$, and $\lambda_{\max}(\boldsymbol{A}^{1/2}) = \lambda_{\max}(\boldsymbol{A})^{1/2}$. Set $\boldsymbol{M} := \boldsymbol{A}^{1/2}\boldsymbol{B}\boldsymbol{A}^{1/2}$, which is symmetric and positive semidefinite ($\boldsymbol{x}^{\prime}\boldsymbol{Mx} = (\boldsymbol{A}^{1/2}\boldsymbol{x})^{\prime}\boldsymbol{B}(\boldsymbol{A}^{1/2}\boldsymbol{x}) \ge 0$) and hence has real nonnegative eigenvalues. By Sylvester's determinant identity (`Theorem A.2` part 4; for $\mu \ne 0$, $\det(\mu \boldsymbol{I}_{m} - \boldsymbol{A}^{1/2}(\boldsymbol{A}^{1/2}\boldsymbol{B})) = \mu^{m}\det(\boldsymbol{I}_{m} - \mu^{-1}\boldsymbol{A}^{1/2}(\boldsymbol{A}^{1/2}\boldsymbol{B})) = \mu^{m}\det(\boldsymbol{I}_{m} - \mu^{-1}(\boldsymbol{A}^{1/2}\boldsymbol{B})\boldsymbol{A}^{1/2}) = \det(\mu \boldsymbol{I}_{m} - \boldsymbol{M})$, extending to $\mu = 0$ by polynomial continuity), $\boldsymbol{AB}$ and $\boldsymbol{M}$ have identical characteristic polynomials and therefore identical real nonnegative eigenvalues $\lambda_{\ell}(\boldsymbol{AB}) = \lambda_{\ell}(\boldsymbol{M}) \ge 0$ ($1 \le \ell \le m$). For any unit vector $\boldsymbol{x} \in \mathbb{R}^{m}$ ($\|\boldsymbol{x}\| = 1$), put $\boldsymbol{y} := \boldsymbol{A}^{1/2}\boldsymbol{x}$; applying `Result (Quadratic Inequality B.18)` (Rayleigh–Ritz, Horn and Johnson (2012, Theorem 4.2.2)) first to $\boldsymbol{A}$ gives $\lambda_{\min}(\boldsymbol{A}) \le \|\boldsymbol{y}\|^{2} = \boldsymbol{x}^{\prime}\boldsymbol{Ax} \le \lambda_{\max}(\boldsymbol{A})$ and then to $\boldsymbol{B}$ (using $\lambda_{\min}(\boldsymbol{B}) \ge 0$ and $\lambda_{\max}(\boldsymbol{B}) \ge 0$) gives $\lambda_{\min}(\boldsymbol{A})\lambda_{\min}(\boldsymbol{B}) \le \lambda_{\min}(\boldsymbol{B})\|\boldsymbol{y}\|^{2} \le \boldsymbol{x}^{\prime}\boldsymbol{Mx} = \boldsymbol{y}^{\prime}\boldsymbol{By} \le \lambda_{\max}(\boldsymbol{B})\|\boldsymbol{y}\|^{2} \le \lambda_{\max}(\boldsymbol{A})\lambda_{\max}(\boldsymbol{B})$. Since $\lambda_{\min}(\boldsymbol{M}) = \min_{\|\boldsymbol{x}\|=1} \boldsymbol{x}^{\prime}\boldsymbol{Mx}$ and $\lambda_{\max}(\boldsymbol{M}) = \max_{\|\boldsymbol{x}\|=1} \boldsymbol{x}^{\prime}\boldsymbol{Mx}$, every eigenvalue $\lambda_{\ell}(\boldsymbol{AB}) = \lambda_{\ell}(\boldsymbol{M})$ satisfies (B.21) (moreover, Ostrowski's theorem in Horn and Johnson (2012, Corollary 4.5.11) refines this individually to $\lambda_{\min}(\boldsymbol{A})\lambda_{\ell}(\boldsymbol{B}) \le \lambda_{\ell}(\boldsymbol{AB}) \le \lambda_{\max}(\boldsymbol{A})\lambda_{\ell}(\boldsymbol{B})$ for ordered eigenvalues).

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 137-143; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Horn, Roger A. and Charles R. Johnson (2012): *Matrix Analysis*, Second Edition, Cambridge University Press. · [DOI 10.1017/cbo9781139020411](https://doi.org/10.1017/cbo9781139020411) (3) Zhang, Fuzhen and Qingling Zhang (2006): “Eigenvalue inequalities for matrix product,” *IEEE Transactions on Automatic Control*, 51, 1506-1509. · [DOI 10.1109/tac.2006.880787](https://doi.org/10.1109/tac.2006.880787)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1085-L1201)

---

### Result (Monotone Probability Inequality B.22)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; events A and B with A subset B

**Delivers.** monotonicity of probability P[A] <= P[B]

**Statement.**
**Monotone Probability Inequality**. For any events $A$ and $B$ such that $A \subset B$,

$$
\mathbb{P}[A] \leq \mathbb{P}[B] . \tag{B.22}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.4."

**Note (addendum).** Mathematical completion (omitted proof of probability monotonicity): Let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space (`MeasureTheory.IsProbabilityMeasure` in `Mathlib`) and assume $A, B \in \mathcal{F}$ with $A \subseteq B$ (cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Applying countable additivity to $(\varnothing, \varnothing, \dots)$ gives $\mathbb{P}[\varnothing] = \sum_{k=1}^{\infty} \mathbb{P}[\varnothing] \in [0, 1]$, forcing $\mathbb{P}[\varnothing] = 0$, and padding $(E_{1}, E_{2}, \varnothing, \varnothing, \dots)$ yields finite additivity for disjoint measurable sets. Since $A, B \in \mathcal{F}$ and $A \subseteq B$, $B \setminus A = B \cap A^{c} \in \mathcal{F}$ is disjoint from $A$ with $B = A \cup (B \setminus A)$, so finite additivity and nonnegativity $\mathbb{P}[B \setminus A] \ge 0$ give $\mathbb{P}[B] = \mathbb{P}[A] + \mathbb{P}[B \setminus A] \ge \mathbb{P}[A]$ (`measure_mono`).

**Note.** Theorem 1.2.4 refers to part 4 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 147-151; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1205-L1210)

---

### Result (Inclusion-Exclusion Principle B.23)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** two-event inclusion-exclusion identity P[A U B] = P[A] + P[B] - P[A intersect B]

**Statement.**
**Inclusion-Exclusion Principle**. For any events $A$ and $B$,

$$
\mathbb{P}[A \cup B]=\mathbb{P}[A]+\mathbb{P}[B]-\mathbb{P}[A \cap B] . \tag{B.23}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.5."

**Note (addendum).** Mathematical completion (omitted proof of two-event inclusion–exclusion): Let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space and assume $A, B \in \mathcal{F}$ (`measure_union` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Decompose $A \cup B = A \cup (B \setminus A)$ and $B = (A \cap B) \cup (B \setminus A)$, where $A \cap (B \setminus A) = \varnothing$, $(A \cap B) \cap (B \setminus A) = \varnothing$, and $A \cap B, B \setminus A \in \mathcal{F}$. Finite additivity gives $\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B \setminus A]$ and $\mathbb{P}[B] = \mathbb{P}[A \cap B] + \mathbb{P}[B \setminus A]$; since all probabilities lie in $[0, 1]$ (finite, avoiding $\infty - \infty$), subtracting $\mathbb{P}[B \setminus A] = \mathbb{P}[B] - \mathbb{P}[A \cap B]$ yields $\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B] - \mathbb{P}[A \cap B]$.

**Note.** Theorem 1.2.5 refers to part 5 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 153-157; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1212-L1220)

---

### Result (Boole's Inequality (Union Bound) B.24)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** two-event union bound P[A U B] <= P[A] + P[B]

**Statement.**
**Boole's Inequality (Union Bound)**. For any events $A$ and $B$,

$$
\mathbb{P}[A \cup B] \leq \mathbb{P}[A]+\mathbb{P}[B] . \tag{B.24}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.6."

**Note (printed slip).** In Section B.5 the proof heading is misnumbered 'Proof of Boole's Inequality (B.29)'; read '(B.24)'.

**Note (addendum).** Mathematical completion (omitted proof of Boole's union bound): Let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space and assume $A, B \in \mathcal{F}$ (`measure_union_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: By `Result (Inclusion-Exclusion Principle B.23)` and nonnegativity $\mathbb{P}[A \cap B] \ge 0$, $\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B] - \mathbb{P}[A \cap B] \le \mathbb{P}[A] + \mathbb{P}[B]$ (with equality iff $\mathbb{P}[A \cap B] = 0$). More generally, for any finite or countable sequence $(A_{j})_{j \ge 1}$ in $\mathcal{F}$ (used in `Result (Bernstein's Inequality for Vectors B.41)`), disjointifying via $D_{1} := A_{1}$ and $D_{j} := A_{j} \setminus \bigcup_{k=1}^{j-1} A_{k} \subseteq A_{j}$ gives $\bigcup_{j} A_{j} = \bigsqcup_{j} D_{j}$ and $\mathbb{P}[\bigcup_{j} A_{j}] = \sum_{j} \mathbb{P}[D_{j}] \le \sum_{j} \mathbb{P}[A_{j}]$ by `Result (Monotone Probability Inequality B.22)`.

**Note.** Theorem 1.2.6 refers to part 6 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 159-163; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1222-L1227). Also: [`result_boole_s_inequality_union_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1229-L1236), [`result_boole_s_inequality_union_iUnion`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1238-L1243), [`result_boole_s_inequality_union_finset`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1245-L1250)

---

### Result (Bonferroni's Inequality B.25)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** lower bound on intersection probability P[A intersect B] >= P[A] + P[B] - 1

**Statement.**
**Bonferroni's Inequality**. For any events $A$ and $B$,

$$
\mathbb{P}[A \cap B] \geq \mathbb{P}[A]+\mathbb{P}[B]-1 . \tag{B.25}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.7."

**Note (addendum).** Mathematical completion (omitted proof of Bonferroni's inequality): Let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space and assume $A, B \in \mathcal{F}$ (cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Applying `Result (Monotone Probability Inequality B.22)` to $A \cup B \subseteq \Omega$ gives $\mathbb{P}[A \cup B] \le \mathbb{P}[\Omega] = 1$, and rearranging `Result (Inclusion-Exclusion Principle B.23)` yields $\mathbb{P}[A \cap B] = \mathbb{P}[A] + \mathbb{P}[B] - \mathbb{P}[A \cup B] \ge \mathbb{P}[A] + \mathbb{P}[B] - 1$ (equivalently, applying `Result (Boole's Inequality (Union Bound) B.24)` to $(A \cap B)^{c} = A^{c} \cup B^{c}$ gives $1 - \mathbb{P}[A \cap B] \le (1 - \mathbb{P}[A]) + (1 - \mathbb{P}[B])$, which extends immediately to $m \ge 1$ events as $\mathbb{P}[\bigcap_{j=1}^{m} A_{j}] \ge \sum_{j=1}^{m} \mathbb{P}[A_{j}] - (m - 1)$).

**Note.** Theorem 1.2.7 refers to part 7 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 165-169; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1252-L1257). Also: [`result_bonferroni_s_inequality_b_finset`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1259-L1274)

---

### Result (Expectation Equality B.26)

**Depends on:** none

**Regime.** non-negative scalar random variable X in R

**Delivers.** tail-integral representation E[X] = int_0^infty P[X > u] du

**Statement.**
**Expectation Equality**. If $X \in \mathbb{R}$ is a non-negative random variable then

$$
\mathbb{E}[X]=\int_{0}^{\infty} \mathbb{P}[X>u] d u . \tag{B.26}
$$

**Proof.**
**Proof of Expectation Equality (B.26)**. Let $F^{*}(u)=\mathbb{P}[X>u]=1-F(u)$ where $F(u)$ is the distribution function. By integration by parts

$$
\mathbb{E}[X]=\int_{0}^{\infty} u d F(u)=-\int_{0}^{\infty} u d F^{*}(u)=-\left[u F^{*}(u)\right]_{0}^{\infty}+\int_{0}^{\infty} F^{*}(u) d u=\int_{0}^{\infty} \mathbb{P}[X>u] d u
$$

as stated.

**Note (addendum).** Mathematical completion (rigorous Tonelli proof for arbitrary nonnegative $X$): Let $X : (\Omega, \mathcal{F}, \mathbb{P}) \to [0, \infty]$ be Borel measurable (`MeasureTheory.lintegral_eq_lintegral_meas_lt` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Result (9.11 expectation equality)` and Davidson (1994, Theorem 9.14)). The printed integration-by-parts argument implicitly assumes $\mathbb{E}[X] < \infty$ (if $\mathbb{E}[X] = \infty$, the boundary term $M\mathbb{P}[X > M]$ need not vanish as $M \to \infty$, e.g., $F^{*}(u) = u^{-1}$ on $[1, \infty)$ has $uF^{*}(u) \equiv 1 \not\to 0$; even when $\mathbb{E}[X] < \infty$, one must truncate to $[0, M]$ and use $0 \le M\mathbb{P}[X > M] \le \mathbb{E}[X\mathbb{1}\{X > M\}] \to 0$ by dominated convergence). A clean measure-theoretic proof valid in $[0, \infty]$ without assuming $\mathbb{E}[X] < \infty$ writes $X(\omega) = \int_{0}^{\infty} \mathbb{1}\{X(\omega) > u\}\,du$ for every $\omega \in \Omega$; since $(\omega, u) \mapsto \mathbb{1}\{X(\omega) - u > 0\}$ is $(\mathcal{F} \otimes \mathcal{B}((0, \infty)))$-measurable and nonnegative on the $\sigma$-finite product space $(\Omega \times (0, \infty), \mathbb{P} \otimes \lambda)$, Tonelli's theorem gives $\mathbb{E}[X] = \int_{\Omega}(\int_{0}^{\infty} \mathbb{1}\{X(\omega) > u\}\,du)\,d\mathbb{P}(\omega) = \int_{0}^{\infty}(\int_{\Omega} \mathbb{1}\{X(\omega) > u\}\,d\mathbb{P}(\omega))\,du = \int_{0}^{\infty} \mathbb{P}[X > u]\,du$ (and similarly $\mathbb{E}[X^{r}] = r\int_{0}^{\infty} u^{r-1}\mathbb{P}[X > u]\,du$ for every $r > 0$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 171-175; proof lines 514-520; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1276-L1283)

---

### Result (Jensen's Inequality B.27)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.9

**Regime.** random vector X with E||X|| < infty and E|g(X)| < infty; convex (or concave) function g: R^m -> R

**Delivers.** Jensen's inequality g(E[X]) <= E[g(X)] (reversed for concave g)

**Statement.**
**Jensen's Inequality**. If $g(x): \mathbb{R}^{m} \rightarrow \mathbb{R}$ is convex, then for any random vector $X \in \mathbb{R}^{k}$ for which $\mathbb{E}\|X\|<\infty$ and $\mathbb{E}|g(X)|<\infty$,

$$
g(\mathbb{E}[X]) \leq \mathbb{E}[g(X)] . \tag{B.27}
$$

If $g(\cdot)$ is concave the inequality is reversed.

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.9."

**Note (printed slip).** The statement prints '$X \in \mathbb{R}^k$' while $g(x) : \mathbb{R}^m \to \mathbb{R}$ is evaluated at $X$; read '$X \in \mathbb{R}^m$'.

**Note (addendum).** Mathematical completion (integrability hypotheses and omitted proof on $\mathbb{R}^{m}$): Let $m \ge 1$, let $X : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{m}$ be Borel measurable with $\mathbb{E}\|X\| < \infty$ (so $\boldsymbol{\mu} := \mathbb{E}[X] \in \mathbb{R}^{m}$ exists), and let $g : \mathbb{R}^{m} \to \mathbb{R}$ be convex (`ConvexOn.map_integral_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.9` and Davidson (1994, Theorem 9.12)). Every finite-valued convex function on all of $\mathbb{R}^{m}$ is automatically continuous on $\mathbb{R}^{m}$ (hence Borel measurable): on any cube $[-\delta, \delta]^{m}$, expressing $\boldsymbol{y}$ as a convex combination of the $2^{m}$ vertices bounds $g$ above by $M_{\delta} := \max_{\boldsymbol{v} \in \{-\delta, \delta\}^{m}} g(\boldsymbol{\mu} + \boldsymbol{v})$, and convexity along rays through $\boldsymbol{\mu}$ yields $|g(\boldsymbol{y}) - g(\boldsymbol{\mu})| \le (M_{\delta} - g(\boldsymbol{\mu}))\delta^{-1}\|\boldsymbol{y} - \boldsymbol{\mu}\|_{\infty}$ for $\|\boldsymbol{y} - \boldsymbol{\mu}\|_{\infty} \le \delta$. Moreover, in $[-\infty, \infty]$, $g(X)$ always has a well-defined expectation in $(-\infty, \infty]$ with $\mathbb{E}[g(X)^{-}] < \infty$ (though `Mathlib`'s Bochner integral additionally requires $\mathbb{E}|g(X)| < \infty$, since `integral` returns $0$ on non-integrable functions: for $g(x) = e^{x}$ and $X$ with density $e^{-|x|}/2$, $\mathbb{E}[X] = 0$ and $g(0) = 1$, while $\mathbb{E}[e^{X}] = +\infty$). *Proof*: Because $g$ is continuous and convex on $\mathbb{R}^{m}$, its epigraph $E := \{(\boldsymbol{x}, t) \in \mathbb{R}^{m} \times \mathbb{R} : t \ge g(\boldsymbol{x})\}$ is nonempty, closed, and convex in $\mathbb{R}^{m+1}$. For $\boldsymbol{p}_{0} := (\boldsymbol{\mu}, g(\boldsymbol{\mu}) - 1) \notin E$, let $\boldsymbol{q} = (\boldsymbol{x}_{0}, t_{0}) \in E$ minimize $\|\boldsymbol{z} - \boldsymbol{p}_{0}\|$ over $\boldsymbol{z} \in E$ (attained on a closed ball intersect $E$); for every $\boldsymbol{z} \in E$ and $\alpha \in (0, 1)$, $\|\boldsymbol{q} + \alpha(\boldsymbol{z} - \boldsymbol{q}) - \boldsymbol{p}_{0}\|^{2} \ge \|\boldsymbol{q} - \boldsymbol{p}_{0}\|^{2}$ gives $(\boldsymbol{q} - \boldsymbol{p}_{0})^{\prime}(\boldsymbol{z} - \boldsymbol{q}) \ge 0$. Writing $\boldsymbol{q} - \boldsymbol{p}_{0} = (\boldsymbol{v}, \gamma)$ with $\boldsymbol{v} \in \mathbb{R}^{m}$ and $\gamma = t_{0} - g(\boldsymbol{\mu}) + 1 \in \mathbb{R}$, evaluating at $\boldsymbol{z} = (\boldsymbol{x}_{0}, t_{0} + 1) \in E$ gives $\gamma \ge 0$; if $\gamma = 0$, then $\boldsymbol{v} \ne \boldsymbol{0}$ and $\boldsymbol{v}^{\prime}(\boldsymbol{x} - \boldsymbol{x}_{0}) \ge 0$ for all $(\boldsymbol{x}, g(\boldsymbol{x})) \in E$ ($\boldsymbol{x} \in \mathbb{R}^{m}$), failing at $\boldsymbol{x} = \boldsymbol{x}_{0} - \boldsymbol{v}$. Thus $\gamma > 0$; setting $\boldsymbol{b} := -\boldsymbol{v}/\gamma \in \mathbb{R}^{m}$ and evaluating at $\boldsymbol{z} = (\boldsymbol{x}, g(\boldsymbol{x})) \in E$ gives $g(\boldsymbol{x}) \ge t_{0} + \boldsymbol{b}^{\prime}(\boldsymbol{x} - \boldsymbol{x}_{0})$ for all $\boldsymbol{x} \in \mathbb{R}^{m}$, while $0 < \|\boldsymbol{q} - \boldsymbol{p}_{0}\|^{2} \le \|(\boldsymbol{\mu}, g(\boldsymbol{\mu})) - \boldsymbol{p}_{0}\|^{2} = 1$ only bounds $\|\boldsymbol{q} - \boldsymbol{p}_{0}\|$, so this hyperplane passes through $\boldsymbol{q}$ but need not touch the graph of $g$ at $\boldsymbol{\mu}$; repeating for $\boldsymbol{p}_{k} := (\boldsymbol{\mu}, g(\boldsymbol{\mu}) - k^{-1})$ ($k \ge 1$) produces unit normals $(\boldsymbol{u}_{k}, \gamma_{k})$ on the compact sphere $\mathbb{S}^{m}$ with $\gamma_{k} > 0$, passing to a convergent subsequence $(\boldsymbol{u}_{k_{j}}, \gamma_{k_{j}}) \to (\boldsymbol{u}_{*}, \gamma_{*})$ yields $\boldsymbol{u}_{*}^{\prime}(\boldsymbol{x} - \boldsymbol{\mu}) + \gamma_{*}(g(\boldsymbol{x}) - g(\boldsymbol{\mu})) \ge 0$ for all $\boldsymbol{x} \in \mathbb{R}^{m}$ with $\gamma_{*} > 0$ (again since $\operatorname{dom}(g) = \mathbb{R}^{m}$), and setting $\boldsymbol{b}_{*} := -\boldsymbol{u}_{*}/\gamma_{*} \in \mathbb{R}^{m}$ gives the exact supporting hyperplane $g(\boldsymbol{x}) \ge g(\boldsymbol{\mu}) + \boldsymbol{b}_{*}^{\prime}(\boldsymbol{x} - \boldsymbol{\mu})$ for all $\boldsymbol{x} \in \mathbb{R}^{m}$. Substituting $\boldsymbol{x} = X$ shows $g(X)^{-} \le (|g(\boldsymbol{\mu})| + \|\boldsymbol{b}_{*}\|\,\|X - \boldsymbol{\mu}\|) \in L^{1}(\mathbb{P})$ and $g(X) \ge g(\boldsymbol{\mu}) + \boldsymbol{b}_{*}^{\prime}(X - \boldsymbol{\mu})$, so taking expectations yields $\mathbb{E}[g(X)] \ge g(\boldsymbol{\mu}) + \boldsymbol{b}_{*}^{\prime}(\mathbb{E}[X] - \boldsymbol{\mu}) = g(\mathbb{E}[X])$. If $g$ is strictly convex and $\mathbb{E}|g(X)| < \infty$, equality holds iff $X = \mathbb{E}[X]$ $\mathbb{P}$-a.s.; for concave $g$, apply (B.27) to $-g$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 177-183; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1317-L1327). Also: [`result_jensen_s_inequality_b_2_strict_eq_iff`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1329-L1349)

---

### Result (Conditional Jensen's Inequality B.28)

**Depends on:** Result (Jensen's Inequality B.27)

**Regime.** random vectors (Y, X) in R^m x R^k with E||Y|| < infty and E||g(Y)|| < infty; convex (or concave) function g: R^m -> R

**Delivers.** conditional Jensen's inequality g(E[Y | X]) <= E[g(Y) | X] (reversed for concave g)

**Statement.**
**Conditional Jensen's Inequality**. If $g(x): \mathbb{R}^{m} \rightarrow \mathbb{R}$ is convex, then for any random variables $(Y, X) \in \mathbb{R}^{m} \times \mathbb{R}^{k}$ for which $\mathbb{E}\|Y\|<\infty$ and $\mathbb{E}\|g(Y)\|<\infty$,

$$
g(\mathbb{E}[Y \mid X]) \leq \mathbb{E}[g(Y) \mid X] . \tag{B.28}
$$

If $g(x)$ is concave the inequality is reversed.

**Proof.**
**Proof of Conditional Jensen's Inequality (B.28)**. Apply Jensen's inequality to the conditional distribution.

**Note (addendum).** Mathematical completion (rigorous sub-$\sigma$-field proof): Let $Y : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{m}$ ($m \ge 1$) and $X$ (or any sub-$\sigma$-field $\mathcal{G} := \sigma(X) \subseteq \mathcal{F}$) satisfy $\mathbb{E}\|Y\| < \infty$ and $\mathbb{E}|g(Y)| < \infty$ (reading $|g(Y)|$ for the printed $\|g(Y)\|$ since $g : \mathbb{R}^{m} \to \mathbb{R}$ is scalar-valued), where $g : \mathbb{R}^{m} \to \mathbb{R}$ is convex; then (B.28) holds $\mathbb{P}$-almost surely (cf. `hansen_2022_probabilitystatistics :: Theorem 4.13` and Davidson (1994, Theorem 10.18)). Because the printed 1-line appeal to a conditional distribution requires justifying regular conditional probabilities or bypassing them, here is a direct measure-theoretic proof valid for any sub-$\sigma$-field $\mathcal{G} \subseteq \mathcal{F}$: let $\{\boldsymbol{\mu}_{k}\}_{k=1}^{\infty} = \mathbb{Q}^{m}$ be a countable dense subset of $\mathbb{R}^{m}$. By the supporting-hyperplane construction in `Result (Jensen's Inequality B.27)`, for each $k \ge 1$ there exists $\boldsymbol{b}_{k} \in \mathbb{R}^{m}$ such that $g(\boldsymbol{y}) \ge \ell_{k}(\boldsymbol{y}) := g(\boldsymbol{\mu}_{k}) + \boldsymbol{b}_{k}^{\prime}(\boldsymbol{y} - \boldsymbol{\mu}_{k})$ for all $\boldsymbol{y} \in \mathbb{R}^{m}$; moreover, for any $\boldsymbol{y} \in \mathbb{R}^{m}$, choosing $\boldsymbol{\mu}_{k_{j}} \to \boldsymbol{y}$ and noting that subgradients $\boldsymbol{b}_{k_{j}}$ are locally bounded on compact neighborhoods of $\boldsymbol{y}$ ($\|\boldsymbol{b}_{k_{j}}\| \le \delta^{-1}\sup_{\|\boldsymbol{z}-\boldsymbol{y}\|\le 2\delta}|g(\boldsymbol{z}) - g(\boldsymbol{\mu}_{k_{j}})|$) gives $\lim_{j \to \infty} \ell_{k_{j}}(\boldsymbol{y}) = g(\boldsymbol{y})$, whence $g(\boldsymbol{y}) = \sup_{k \ge 1} \ell_{k}(\boldsymbol{y})$ for every $\boldsymbol{y} \in \mathbb{R}^{m}$. By linearity and $\mathbb{P}$-a.s. monotonicity of conditional expectation (`MeasureTheory.condExp_mono` in `Mathlib`), for each $k \ge 1$ there is a $\mathbb{P}$-null set $N_{k}$ outside which $\mathbb{E}[g(Y) \mid \mathcal{G}] \ge \mathbb{E}[\ell_{k}(Y) \mid \mathcal{G}] = g(\boldsymbol{\mu}_{k}) + \boldsymbol{b}_{k}^{\prime}(\mathbb{E}[Y \mid \mathcal{G}] - \boldsymbol{\mu}_{k}) = \ell_{k}(\mathbb{E}[Y \mid \mathcal{G}])$. Outside the countable union $N := \bigcup_{k=1}^{\infty} N_{k}$ ($\mathbb{P}[N] = 0$), taking $\sup_{k \ge 1}$ yields $\mathbb{E}[g(Y) \mid \mathcal{G}] \ge \sup_{k \ge 1} \ell_{k}(\mathbb{E}[Y \mid \mathcal{G}]) = g(\mathbb{E}[Y \mid \mathcal{G}])$, i.e., $g(\mathbb{E}[Y \mid X]) \le \mathbb{E}[g(Y) \mid X]$ $\mathbb{P}$-a.s.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 185-191; proof lines 524-524; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1351-L1367)

---

### Result (Conditional Expectation Inequality B.29)

**Depends on:** Result (Conditional Jensen's Inequality B.28), Theorem 2.1

**Regime.** random variables (Y, X) in R x R^k; exponent r >= 1 with E|Y|^r < infty

**Delivers.** L^r contraction property of conditional expectation E|E(Y | X)|^r <= E|Y|^r < infty

**Statement.**
**Conditional Expectation Inequality**. For any $r \geq 1$ and for any random variables $(Y, X) \in \mathbb{R} \times \mathbb{R}^{k}$ such that $\mathbb{E}|Y|^{r}<\infty$,

$$
\mathbb{E}|\mathbb{E}(Y \mid X)|^{r} \leq \mathbb{E}|Y|^{r}<\infty . \tag{B.29}
$$

**Referenced equations:**

$$
g(\mathbb{E}[Y \mid X]) \leq \mathbb{E}[g(Y) \mid X] . \tag{B.28}
$$

**Proof.**
**Proof of Conditional Expectation Inequality (B.29)**. As the function $|u|^{r}$ is convex for $r \geq 1$, the conditional Jensen's inequality (B.28) implies

$$
|\mathbb{E}[Y \mid X]|^{r} \leq \mathbb{E}\left[|Y|^{r} \mid X\right] .
$$

Taking unconditional expectations and the law of iterated expectations, we obtain

$$
\mathbb{E}\left[|\mathbb{E}[Y \mid X]|^{r}\right] \leq \mathbb{E}\left[\mathbb{E}\left[|Y|^{r} \mid X\right]\right]=\mathbb{E}\left[|Y|^{r}\right]<\infty
$$

as required.

**Note (addendum).** Mathematical completion: Assume $Y : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}$ is Borel measurable with $\mathbb{E}|Y|^{r} < \infty$ for some $r \ge 1$, and let $X$ be any random element (or $\mathcal{G} = \sigma(X) \subseteq \mathcal{F}$ any sub-$\sigma$-field; cf. `hansen_2022_probabilitystatistics :: Theorem 4.14`). First, $|y| \le 1 + |y|^{r}$ (or `Result (Lyapunov's Inequality B.35)`) ensures $\mathbb{E}|Y| \le 1 + \mathbb{E}|Y|^{r} < \infty$, so $\mathbb{E}[Y \mid X] \in L^{1}(\mathbb{P})$ is well-defined before invoking `Result (Conditional Jensen's Inequality B.28)` with convex $g(u) := |u|^{r}$ ($r \ge 1$); taking unconditional expectations via monotonicity and the law of iterated expectations $\mathbb{E}[\mathbb{E}[|Y|^{r} \mid X]] = \mathbb{E}|Y|^{r}$ then shows conditional expectation is a contraction on $L^{r}(\mathbb{P})$ (likewise $\mathbb{E}\|\mathbb{E}[Y \mid X]\|^{r} \le \mathbb{E}\|Y\|^{r}$ for $Y \in \mathbb{R}^{m}$ using convex $g(\boldsymbol{y}) = \|\boldsymbol{y}\|^{r}$). The restriction $r \ge 1$ cannot be weakened to $0 < r < 1$: for $\mathbb{P}[Y = 0] = \mathbb{P}[Y = 2] = 1/2$, trivial $X \equiv 0$, and $r = 1/2$, $\mathbb{E}|\mathbb{E}[Y \mid X]|^{1/2} = 1 > 2^{-1/2} = \mathbb{E}|Y|^{1/2}$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 193-197; proof lines 526-538; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1393-L1422). Also: [`result_conditional_expectation_inequality_b_vector`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1424-L1458)

---

### Result (Expectation Inequality B.30)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.10

**Regime.** random vector Y in R^m with E||Y|| < infty

**Delivers.** norm of expectation bound ||E[Y]|| <= E||Y||

**Statement.**
**Expectation Inequality**. For any random vector $Y \in \mathbb{R}^{m}$ with $\mathbb{E}\|Y\|<\infty$,

$$
\|\mathbb{E}[Y]\| \leq \mathbb{E}\|Y\| . \tag{B.30}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.10."

**Note (addendum).** Mathematical completion (omitted proof of vector expectation triangle inequality): Assume $m \ge 1$ and $Y : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{m}$ is Borel measurable with $\mathbb{E}\|Y\| < \infty$ (so every coordinate satisfies $\mathbb{E}|Y_{j}| \le \mathbb{E}\|Y\| < \infty$ and $\mathbb{E}[Y] = (\mathbb{E}[Y_{1}], \dots, \mathbb{E}[Y_{m}])^{\prime} \in \mathbb{R}^{m}$ is finite; `norm_integral_le_integral_norm` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 2.10`). *Proof*: Either apply `Result (Jensen's Inequality B.27)` to the convex Euclidean norm $g(\boldsymbol{y}) := \|\boldsymbol{y}\|$ on $\mathbb{R}^{m}$ (`Result (Triangle Inequality B.14)` gives $\|\alpha \boldsymbol{y}_{1} + (1-\alpha)\boldsymbol{y}_{2}\| \le \alpha\|\boldsymbol{y}_{1}\| + (1-\alpha)\|\boldsymbol{y}_{2}\|$), or argue directly from `Result (Schwarz Inequality B.12)`: if $\boldsymbol{\mu} := \mathbb{E}[Y] = \boldsymbol{0}$ then $\|\boldsymbol{\mu}\| = 0 \le \mathbb{E}\|Y\|$, and if $\boldsymbol{\mu} \ne \boldsymbol{0}$ then setting $\boldsymbol{u} := \boldsymbol{\mu}/\|\boldsymbol{\mu}\|$ ($\|\boldsymbol{u}\| = 1$) gives $\|\mathbb{E}[Y]\| = \boldsymbol{u}^{\prime}\mathbb{E}[Y] = \mathbb{E}[\boldsymbol{u}^{\prime}Y] \le \mathbb{E}[\|\boldsymbol{u}\|\,\|Y\|] = \mathbb{E}\|Y\|$ (with equality iff $Y = c\boldsymbol{u}$ $\mathbb{P}$-a.s. for a scalar random variable $c \ge 0$). The inequality holds for any random matrix $Y \in \mathbb{R}^{m \times n}$ under either the spectral or Frobenius norm (by the first argument, every norm being convex), and the equality characterization carries over to the Frobenius norm but not to the spectral norm: $Y = \operatorname{diag}(1, 0)$ or $Y = \boldsymbol{I}_{2}$ with probability $1/2$ each gives $\|\mathbb{E}[Y]\| = \|\operatorname{diag}(1, 1/2)\| = 1 = \mathbb{E}\|Y\|$, although $Y$ is not a.s. a nonnegative multiple of one fixed matrix.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 199-203; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1460-L1466)

---

### Result (Hölder's Inequality B.31)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.15

**Regime.** random m x n matrices X and Y; conjugate exponents p > 1 and q > 1 with 1/p + 1/q = 1; no moment condition stated explicitly

**Delivers.** matrix moment Hölder bound E||X'Y|| <= (E||X||^p)^{1/p} (E||Y||^q)^{1/q}

**Statement.**
**Hölder's Inequality**. For any $p>1$ and $q>1$ such that $\frac{1}{p}+\frac{1}{q}=1$, and any random $m \times n$ matrices $X$ and $Y$,

$$
\mathbb{E}\left\|X^{\prime} Y\right\| \leq\left(\mathbb{E}\|X\|^{p}\right)^{1 / p}\left(\mathbb{E}\|Y\|^{q}\right)^{1 / q} . \tag{B.31}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.15."

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{p}$–$L^{q}$ Hölder inequality): Let $m, n \ge 1$, let $X, Y : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{m \times n}$ be Borel-measurable random matrices equipped with either the spectral norm $\|\cdot\|$ or the Frobenius norm $\|\cdot\|_{F}$, and let $p, q \in (1, \infty)$ satisfy $\frac{1}{p} + \frac{1}{q} = 1$ with $\mathbb{E}\|X\|^{p} < \infty$ and $\mathbb{E}\|Y\|^{q} < \infty$ (valid also in $[0, \infty]$ under $0 \cdot \infty = 0$, and at $p = 1, q = \infty$ with essential supremum $\|Y\|_{L^{\infty}}$; `ENNReal.lintegral_mul_le_Lp_mul_Lq` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 4.15` and Davidson (1994, Theorem 9.21)). *Proof*: Because $\|X^{\prime}\| = \|X\|$ (`Theorem A.2` part 4 on $XX^{\prime}$ vs $X^{\prime}X$) and $\|X^{\prime}\|_{F} = \|X\|_{F}$, `Result (Schwarz Matrix Inequality B.15)` applied to the conformable $n \times m$ and $m \times n$ matrices $X^{\prime}$ and $Y$ gives $\|X^{\prime}Y\| \le \|X^{\prime}\|\,\|Y\| = \|X\|\,\|Y\|$ pointwise, while `Result (Expectation Inequality B.30)` (extended to $\mathbb{R}^{n \times n}$ via subadditivity and homogeneity of $\|\cdot\|$: choosing a dual functional $\ell$ of norm $1$ on $\mathbb{R}^{n \times n}$ with $\ell(\mathbb{E}[X^{\prime}Y]) = \|\mathbb{E}[X^{\prime}Y]\|$ gives $\|\mathbb{E}[X^{\prime}Y]\| = \mathbb{E}[\ell(X^{\prime}Y)] \le \mathbb{E}\|X^{\prime}Y\|$) yields $\|\mathbb{E}[X^{\prime}Y]\| \le \mathbb{E}\|X^{\prime}Y\| \le \mathbb{E}[\|X\|\,\|Y\|]$. Set $a := (\mathbb{E}\|X\|^{p})^{1/p} \in [0, \infty)$ and $b := (\mathbb{E}\|Y\|^{q})^{1/q} \in [0, \infty)$. If $a = 0$ (resp. $b = 0$), then $\|X\| = 0$ $\mathbb{P}$-a.s. (resp. $\|Y\| = 0$ $\mathbb{P}$-a.s.), so $\|X\|\,\|Y\| = 0$ $\mathbb{P}$-a.s. and all terms in (B.31) equal $0$. If $a > 0$ and $b > 0$, applying `Result (Geometric Mean Inequality B.4)` pointwise to $u = \|X\|^{p}/a^{p} \ge 0$ and $v = \|Y\|^{q}/b^{q} \ge 0$ with weights $(1/p, 1/q)$ gives $\frac{\|X\|\,\|Y\|}{ab} = u^{1/p}v^{1/q} \le \frac{\|X\|^{p}}{pa^{p}} + \frac{\|Y\|^{q}}{qb^{q}}$; taking expectations yields $\frac{\mathbb{E}[\|X\|\,\|Y\|]}{ab} \le \frac{1}{p} + \frac{1}{q} = 1$, proving (B.31). On a probability space conjugacy can be relaxed to $1/p + 1/q \le 1$ (with $p' := q/(q - 1) \le p$, apply (B.31) to $(p', q)$ and then `Result (Lyapunov's Inequality B.35)`), but not further: if $1/p + 1/q > 1$ and $X = Y = \mathbb{1}_{A}$ with $\mathbb{P}[A] = \eta \in (0, 1)$, $\eta > \eta^{1/p + 1/q}$ violates (B.31).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 205-209; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1685-L1704)

---

### Result (Cauchy-Schwarz Inequality B.32)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.11

**Regime.** random m x n matrices X and Y; no moment condition stated explicitly

**Delivers.** matrix moment Cauchy-Schwarz bound E||X'Y|| <= (E||X||^2)^{1/2} (E||Y||^2)^{1/2}

**Statement.**
**Cauchy-Schwarz Inequality**. For any random $m \times n$ matrices $X$ and $Y$,

$$
\mathbb{E}\left\|X^{\prime} Y\right\| \leq\left(\mathbb{E}\|X\|^{2}\right)^{1 / 2}\left(\mathbb{E}\|Y\|^{2}\right)^{1 / 2} . \tag{B.32}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.11."

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{2}$ Cauchy–Schwarz inequality): Let $m, n \ge 1$ and let $X, Y : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{m \times n}$ be Borel-measurable random matrices with $\mathbb{E}\|X\|^{2} < \infty$ and $\mathbb{E}\|Y\|^{2} < \infty$, under either the spectral norm $\|\cdot\|$ or the Frobenius norm $\|\cdot\|_{F}$ (cf. `hansen_2022_probabilitystatistics :: Theorem 4.11`). *Proof*: Specialize `Result (Hölder's Inequality B.31)` to $p = q = 2$ ($\frac{1}{2} + \frac{1}{2} = 1$) to obtain $\|\mathbb{E}[X^{\prime}Y]\| \le \mathbb{E}\|X^{\prime}Y\| \le \mathbb{E}[\|X\|\,\|Y\|] \le (\mathbb{E}\|X\|^{2})^{1/2}(\mathbb{E}\|Y\|^{2})^{1/2}$ (equivalently, $\mathbb{E}[(\|X\| - t\|Y\|)^{2}] \ge 0$ for all $t \in \mathbb{R}$ has nonpositive discriminant $(\mathbb{E}[\|X\|\,\|Y\|])^{2} - (\mathbb{E}\|X\|^{2})(\mathbb{E}\|Y\|^{2}) \le 0$). For scalar random variables ($m = n = 1$), equality $|\mathbb{E}[XY]| = (\mathbb{E}[X^{2}])^{1/2}(\mathbb{E}[Y^{2}])^{1/2}$ holds if and only if $X$ and $Y$ are $\mathbb{P}$-a.s. linearly dependent ($\alpha X + \beta Y = 0$ $\mathbb{P}$-a.s. for some $(\alpha, \beta) \ne (0, 0)$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 211-215; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1706-L1725)

---

### Result (Matrix Cauchy-Schwarz Inequality B.33)

**Depends on:** none

**Regime.** random vectors X in R^m and Y in R^ell; second moments left implicit

**Delivers.** Loewner-order matrix Cauchy-Schwarz inequality E[YX'] (E[XX'])^- E[XY'] <= E[YY']

**Statement.**
**Matrix Cauchy-Schwarz Inequality**. Tripathi (1999). For any random $X \in \mathbb{R}^{m}$ and $Y \in \mathbb{R}^{\ell}$,

$$
\mathbb{E}\left[Y X^{\prime}\right]\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-} \mathbb{E}\left[X Y^{\prime}\right] \leq \mathbb{E}\left[Y Y^{\prime}\right] . \tag{B.33}
$$

**Proof.**
**Proof of Matrix Cauchy-Schwarz Inequality (B.33)**. Define $e=Y-\mathbb{E}\left[Y X^{\prime}\right]\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-} X$. Note that $\mathbb{E}\left[e e^{\prime}\right] \geq 0$ is positive semi-definite. We can calculate that

$$
\mathbb{E}\left[e e^{\prime}\right]=\mathbb{E}\left[Y Y^{\prime}\right]-\left(\mathbb{E}\left[Y X^{\prime}\right]\right)\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-} \mathbb{E}\left[X Y^{\prime}\right] .
$$

Since the left-hand-side is positive semi-definite, so is the right-hand-side. This means

$$
\mathbb{E}\left[Y Y^{\prime}\right] \geq \mathbb{E}\left[Y X^{\prime}\right]\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-} \mathbb{E}\left[X Y^{\prime}\right]
$$

as stated.

**Note (addendum).** Mathematical completion (moment hypotheses, nullspace inclusion, and generalized-inverse invariance): Assume $k, \ell \ge 1$ and $X \in \mathbb{R}^{k}$, $Y \in \mathbb{R}^{\ell}$ are Borel-measurable random vectors with $\mathbb{E}\|X\|^{2} < \infty$ and $\mathbb{E}\|Y\|^{2} < \infty$, so $\boldsymbol{\Sigma}_{XX} := \mathbb{E}[XX^{\prime}] \in \mathbb{R}^{k \times k}$, $\boldsymbol{\Sigma}_{YX} := \mathbb{E}[YX^{\prime}] = \boldsymbol{\Sigma}_{XY}^{\prime} \in \mathbb{R}^{\ell \times k}$, and $\boldsymbol{\Sigma}_{YY} := \mathbb{E}[YY^{\prime}] \in \mathbb{R}^{\ell \times \ell}$ are finite by `Result (Cauchy-Schwarz Inequality B.32)` (without second moments $\mathbb{E}[YY^{\prime}]$ need not exist; cf. Tripathi (1999) and Horn and Johnson (2012, Theorem 7.7.9)). Two algebraic steps omitted in the printed expansion of $\mathbb{E}[ee^{\prime}]$ for $e = Y - \boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}X$ verify (B.33) for *any* generalized inverse $\boldsymbol{\Sigma}_{XX}^{-}$ satisfying $\boldsymbol{\Sigma}_{XX}\boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XX} = \boldsymbol{\Sigma}_{XX}$ (including the Moore–Penrose inverse of `Definition (A.6 Moore-Penrose generalized inverse)`, where `Theorem A.4` part 7 additionally gives $(\boldsymbol{\Sigma}_{XX}^{-})^{\prime} = \boldsymbol{\Sigma}_{XX}^{-}$ and $\boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XX}\boldsymbol{\Sigma}_{XX}^{-} = \boldsymbol{\Sigma}_{XX}^{-}$): first, for any $\boldsymbol{v} \in \mathbb{R}^{k}$ with $\boldsymbol{\Sigma}_{XX}\boldsymbol{v} = \boldsymbol{0}$, $\mathbb{E}[(\boldsymbol{v}^{\prime}X)^{2}] = \boldsymbol{v}^{\prime}\boldsymbol{\Sigma}_{XX}\boldsymbol{v} = 0$ implies $\boldsymbol{v}^{\prime}X = 0$ $\mathbb{P}$-a.s. and hence $\boldsymbol{\Sigma}_{YX}\boldsymbol{v} = \mathbb{E}[Y(X^{\prime}\boldsymbol{v})] = \boldsymbol{0}$, proving $\ker(\boldsymbol{\Sigma}_{XX}) \subseteq \ker(\boldsymbol{\Sigma}_{YX})$. Since $\boldsymbol{\Sigma}_{XX}(\boldsymbol{I}_{k} - \boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XX}) = \boldsymbol{0}$, every column of $\boldsymbol{I}_{k} - \boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XX}$ lies in $\ker(\boldsymbol{\Sigma}_{XX}) \subseteq \ker(\boldsymbol{\Sigma}_{YX})$, so $\boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XX} = \boldsymbol{\Sigma}_{YX}$ (and by transposition $\boldsymbol{\Sigma}_{XX}(\boldsymbol{\Sigma}_{XX}^{-})^{\prime}\boldsymbol{\Sigma}_{XY} = \boldsymbol{\Sigma}_{XY}$). Second, expanding $\mathbb{E}[ee^{\prime}] = \boldsymbol{\Sigma}_{YY} - \boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XY} - \boldsymbol{\Sigma}_{YX}(\boldsymbol{\Sigma}_{XX}^{-})^{\prime}\boldsymbol{\Sigma}_{XY} + \boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}(\boldsymbol{\Sigma}_{XX}(\boldsymbol{\Sigma}_{XX}^{-})^{\prime}\boldsymbol{\Sigma}_{XY}) = \boldsymbol{\Sigma}_{YY} - \boldsymbol{\Sigma}_{YX}(\boldsymbol{\Sigma}_{XX}^{-})^{\prime}\boldsymbol{\Sigma}_{XY}$ and noting $\boldsymbol{\Sigma}_{YX}(\boldsymbol{\Sigma}_{XX}^{-})^{\prime}\boldsymbol{\Sigma}_{XY} = (\boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XX})(\boldsymbol{\Sigma}_{XX}^{-})^{\prime}\boldsymbol{\Sigma}_{XY} = \boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XY}$ shows that $\boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XY}$ is symmetric, invariant to the choice of generalized inverse $\boldsymbol{\Sigma}_{XX}^{-}$ (for two generalized inverses $\boldsymbol{G}_{1}, \boldsymbol{G}_{2}$, the first step gives $\boldsymbol{\Sigma}_{YX}\boldsymbol{G}_{1}\boldsymbol{\Sigma}_{XY} = \boldsymbol{\Sigma}_{YX}\boldsymbol{G}_{2}\boldsymbol{\Sigma}_{XX}\boldsymbol{G}_{1}\boldsymbol{\Sigma}_{XX}\boldsymbol{G}_{2}^{\prime}\boldsymbol{\Sigma}_{XY} = \boldsymbol{\Sigma}_{YX}\boldsymbol{G}_{2}\boldsymbol{\Sigma}_{XX}\boldsymbol{G}_{2}^{\prime}\boldsymbol{\Sigma}_{XY} = \boldsymbol{\Sigma}_{YX}\boldsymbol{G}_{2}\boldsymbol{\Sigma}_{XY}$), and satisfies $\boldsymbol{\Sigma}_{YY} - \boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}\boldsymbol{\Sigma}_{XY} = \mathbb{E}[ee^{\prime}] \ge 0$ in Loewner order, with equality iff $Y = \boldsymbol{\Sigma}_{YX}\boldsymbol{\Sigma}_{XX}^{-}X$ $\mathbb{P}$-a.s.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 217-221; proof lines 546-558; manuscript p. 982.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Tripathi, Gautam (1999): “A matrix extension of the Cauchy-Schwarz inequality,” *Economics Letters*, 63, 1-3. · [DOI 10.1016/s0165-1765(99)00014-2](https://doi.org/10.1016/s0165-1765%2899%2900014-2)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1831-L1887). Also: [`result_matrix_cauchy_schwarz_inequality_ginv_invariant`](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1889-L1956)

---

### Result (Minkowski's Inequality B.34)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.16

**Regime.** random m x n matrices X and Y; exponent p left unstated in the printed statement (requires p >= 1)

**Delivers.** L^p triangle inequality (E||X + Y||^p)^{1/p} <= (E||X||^p)^{1/p} + (E||Y||^p)^{1/p}

**Statement.**
**Minkowski's Inequality**. For any random $m \times n$ matrices $X$ and $Y$,

$$
\left(\mathbb{E}\|X+Y\|^{p}\right)^{1 / p} \leq\left(\mathbb{E}\|X\|^{p}\right)^{1 / p}+\left(\mathbb{E}\|Y\|^{p}\right)^{1 / p} . \tag{B.34}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.16."

**Note (addendum).** The statement leaves $p$ unquantified; Minkowski's inequality requires $p \geq 1$ (as in (B.13) and Theorem 4.16 of Probability and Statistics for Economists). For $0 < p < 1$ the inequality fails (for example, with $p = 1/2$ and $X = \mathbb{1}(A)$, $Y = \mathbb{1}(A^c)$ where $\mathbb{P}[A] = 1/2$, the left-hand side is $1$ while the right-hand side is $(1/2)^2 + (1/2)^2 = 1/2$).

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{p}$ Minkowski inequality): Complementing the addendum that $p \ge 1$ is required, assume $m, n \ge 1$, $1 \le p < \infty$, and $X, Y : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{m \times n}$ are Borel-measurable random matrices with $\mathbb{E}\|X\|^{p} < \infty$ and $\mathbb{E}\|Y\|^{p} < \infty$, under either the spectral norm $\|\cdot\|$ or the Frobenius norm $\|\cdot\|_{F}$ (`MeasureTheory.eLpNorm_add_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 4.16` and Davidson (1994, Theorem 9.27)). *Proof*: Set $U := \|X\| \ge 0$ and $V := \|Y\| \ge 0$; by `Result (Triangle Inequality B.16)`, $\|X + Y\| \le U + V$ pointwise, so $(\mathbb{E}\|X + Y\|^{p})^{1/p} \le (\mathbb{E}[(U + V)^{p}])^{1/p}$. If $p = 1$, linearity of expectation gives $\mathbb{E}[U + V] = \mathbb{E}[U] + \mathbb{E}[V]$, proving (B.34). Suppose $1 < p < \infty$ and set $q := p/(p - 1) \in (1, \infty)$ ($\frac{1}{p} + \frac{1}{q} = 1$). First, `Result (Loève's cr Inequality B.5)` (display (B.7)) gives $(U + V)^{p} \le 2^{p-1}(U^{p} + V^{p})$, so $s := \mathbb{E}[(U + V)^{p}] \le 2^{p-1}(\mathbb{E}[U^{p}] + \mathbb{E}[V^{p}]) < \infty$. If $s = 0$, then $s^{1/p} = 0 \le (\mathbb{E}[U^{p}])^{1/p} + (\mathbb{E}[V^{p}])^{1/p}$ trivially. If $s \in (0, \infty)$, note $(p - 1)q = p$ so $W := (U + V)^{p-1}$ satisfies $\mathbb{E}[W^{q}] = s < \infty$; applying scalar `Result (Hölder's Inequality B.31)` to $UW$ and $VW$ gives $s = \mathbb{E}[UW] + \mathbb{E}[VW] \le ((\mathbb{E}[U^{p}])^{1/p} + (\mathbb{E}[V^{p}])^{1/p})s^{1/q}$, and dividing by $s^{1/q} = s^{1 - 1/p} \in (0, \infty)$ yields $s^{1/p} \le (\mathbb{E}\|X\|^{p})^{1/p} + (\mathbb{E}\|Y\|^{p})^{1/p}$, proving (B.34).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 223-227; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1967-L1991)

---

### Result (Lyapunov's Inequality B.35)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.11

**Regime.** random m x n matrix X; exponents 0 < r <= p; no moment condition stated explicitly

**Delivers.** monotonicity of L^r matrix norms (E||X||^r)^{1/r} <= (E||X||^p)^{1/p}

**Statement.**
**Lyapunov's Inequality**. For any random $m \times n$ matrix $X$ and any $0<r \leq p$,

$$
\left(\mathbb{E}\|X\|^{r}\right)^{1 / r} \leq\left(\mathbb{E}\|X\|^{p}\right)^{1 / p} . \tag{B.35}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.11."

**Note (addendum).** Mathematical completion (omitted proof of $L^{r}$–$L^{p}$ Lyapunov monotonicity): Assume $m, n \ge 1$, $0 < r \le p < \infty$, and $X : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{m \times n}$ is a Borel-measurable random matrix under any matrix norm $\|\cdot\|$ (`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.11` and Davidson (1994, Theorem 9.23)). *Proof*: In $[0, \infty]$, if $\mathbb{E}\|X\|^{p} = \infty$ then $(\mathbb{E}\|X\|^{r})^{1/r} \le \infty = (\mathbb{E}\|X\|^{p})^{1/p}$ holds trivially. Assume $\mathbb{E}\|X\|^{p} < \infty$; since $u^{r} \le 1 + u^{p}$ for all $u \ge 0$ when $0 < r \le p$ ($u^{r} \le 1$ on $[0, 1]$ and $u^{r} \le u^{p}$ on $(1, \infty)$), $Z := \|X\|^{r} \ge 0$ satisfies $\mathbb{E}[Z] \le 1 + \mathbb{E}\|X\|^{p} < \infty$. Because $s := p/r \ge 1$, the function $g : \mathbb{R} \to \mathbb{R}$ defined by $g(z) := |z|^{s}$ is convex on $\mathbb{R}$ and satisfies $g(Z) = Z^{p/r} = \|X\|^{p} \in L^{1}(\mathbb{P})$; applying `Result (Jensen's Inequality B.27)` gives $(\mathbb{E}\|X\|^{r})^{p/r} = g(\mathbb{E}[Z]) \le \mathbb{E}[g(Z)] = \mathbb{E}\|X\|^{p}$, and raising both nonnegative sides to $1/p > 0$ yields $(\mathbb{E}\|X\|^{r})^{1/r} \le (\mathbb{E}\|X\|^{p})^{1/p}$. A finite total measure ($\mathbb{P}[\Omega] = 1$) is indispensable: on $((0, \infty), \mathcal{B}, \lambda)$ under Lebesgue measure, $f(u) = (1 + u)^{-1}$ has $\|f\|_{L^{2}(\lambda)} = 1 < \infty = \|f\|_{L^{1}(\lambda)}$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 229-233; manuscript p. 983.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L2002-L2020)

---

### Result (Markov's Inequality (standard form) B.36)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.3

**Regime.** random vector X in R^k; non-negative function g(x) >= 0; threshold epsilon > 0

**Delivers.** tail probability bound P[g(X) > epsilon] <= epsilon^{-1} E[g(X)]

**Statement.**
**Markov's Inequality (standard form)**. For any random $X \in \mathbb{R}^{k}$, non-negative function $g(x) \geq 0$, and any $\epsilon>0$,

$$
\mathbb{P}[g(X)>\epsilon] \leq \epsilon^{-1} \mathbb{E}[g(X)] . \tag{B.36}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.3."

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Let $X : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{k}$ ($k \ge 1$) and $g : \mathbb{R}^{k} \to [0, \infty)$ be Borel measurable, and let $\epsilon > 0$ (both $\epsilon > 0$ and nonnegativity $g \ge 0$ are essential: for $g(X) \equiv -2$ and $\epsilon = 1$, $0 \not\le -2$; `MeasureTheory.mul_meas_ge_le_lintegral` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 7.3`). *Proof*: Deduce (B.36) immediately from `Result (Markov's Inequality (strong form) B.37)` via $g(X)\mathbb{1}\{g(X) > \epsilon\} \le g(X)$, or directly from the everywhere pointwise inequality $\epsilon\,\mathbb{1}\{g(X) > \epsilon\} \le \epsilon\,\mathbb{1}\{g(X) \ge \epsilon\} \le g(X)$ (on $\{g(X) < \epsilon\}$ the left side is $0 \le g(X)$, and on $\{g(X) \ge \epsilon\}$ it is $\epsilon \le g(X)$): taking expectations in $[0, \infty]$ gives $\epsilon\,\mathbb{P}[g(X) > \epsilon] \le \epsilon\,\mathbb{P}[g(X) \ge \epsilon] \le \mathbb{E}[g(X)]$, and dividing by $\epsilon > 0$ yields both (B.36) and the closed-tail strengthening $\mathbb{P}[g(X) \ge \epsilon] \le \epsilon^{-1}\mathbb{E}[g(X)]$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 235-239; manuscript p. 983.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L49-L86)

---

### Result (Markov's Inequality (strong form) B.37)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.3

**Regime.** random vector X in R^k; non-negative function g(x) >= 0; threshold epsilon > 0

**Delivers.** truncated-moment tail bound P[g(X) > epsilon] <= epsilon^{-1} E[g(X) 1{g(X) > epsilon}]

**Statement.**
**Markov's Inequality (strong form)**. For any random $X \in \mathbb{R}^{k}$, non-negative function $g(x) \geq 0$, and any $\epsilon>0$,

$$
\mathbb{P}[g(X)>\epsilon] \leq^{-1} \mathbb{E}[g(X) \mathbb{1}\{g(X)>\epsilon\}] . \tag{B.37}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.3."

**Note (printed slip).** Display (B.37) omits $\epsilon$ before the exponent $-1$, printing '$\leq^{-1} \mathbb{E}[g(X)\mathbb{1}\{g(X) > \epsilon\}]$'; read '$\leq \epsilon^{-1} \mathbb{E}[g(X)\mathbb{1}\{g(X) > \epsilon\}]$'.

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Complementing the printed slip ($\epsilon^{-1}$), let $X : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}^{k}$ ($k \ge 1$) and $g : \mathbb{R}^{k} \to [0, \infty)$ be Borel measurable (nonnegativity $g(x) \ge 0$ is needed only on $\{x : g(x) > \epsilon\}$, automatic since $\epsilon > 0$!), and fix $\epsilon > 0$ (cf. `hansen_2022_probabilitystatistics :: Theorem 7.3` and Davidson (1994, Corollary 9.10)). *Proof*: For every $\omega \in \Omega$, either $g(X(\omega)) \le \epsilon$, in which case $\epsilon\,\mathbb{1}\{g(X(\omega)) > \epsilon\} = 0 = g(X(\omega))\mathbb{1}\{g(X(\omega)) > \epsilon\}$, or $g(X(\omega)) > \epsilon$, in which case $\epsilon\,\mathbb{1}\{g(X(\omega)) > \epsilon\} = \epsilon < g(X(\omega)) = g(X(\omega))\mathbb{1}\{g(X(\omega)) > \epsilon\}$. Integrating the everywhere inequality $\epsilon\,\mathbb{1}\{g(X) > \epsilon\} \le g(X)\mathbb{1}\{g(X) > \epsilon\}$ against $\mathbb{P}$ in $[0, \infty]$ and dividing by $\epsilon > 0$ yields $\mathbb{P}[g(X) > \epsilon] \le \epsilon^{-1}\mathbb{E}[g(X)\mathbb{1}\{g(X) > \epsilon\}]$ (and similarly $\mathbb{P}[g(X) \ge \epsilon] \le \epsilon^{-1}\mathbb{E}[g(X)\mathbb{1}\{g(X) \ge \epsilon\}]$), which is strictly tighter than (B.36) whenever $\mathbb{E}[g(X)\mathbb{1}\{0 < g(X) \le \epsilon\}] > 0$ and underpins the Lindeberg truncation arguments of Chapter 6.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 241-245; manuscript p. 983.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L90-L165). Also: [`result_markov_s_inequality_strong_any_sign`](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L167-L211)

---

### Result (Chebyshev's Inequality B.38)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.1

**Regime.** scalar random variable X in R; threshold epsilon > 0; finite variance left implicit

**Delivers.** deviation tail bound P[|X - E[X]| > epsilon] <= epsilon^{-2} var[X]

**Statement.**
**Chebyshev's Inequality**. For any random $X \in \mathbb{R}$ and any $\epsilon>0$,

$$
\mathbb{P}[|X-\mathbb{E}[X]|>\epsilon] \leq \epsilon^{-2} \operatorname{var}[X] . \tag{B.38}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.1."

**Note (addendum).** Mathematical completion (moment hypothesis and omitted proof): Let $X : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}$ be Borel measurable with $\mathbb{E}[X^{2}] < \infty$ (so $\mathbb{E}|X| \le (\mathbb{E}[X^{2}])^{1/2} < \infty$ by `Result (Lyapunov's Inequality B.35)` and $\mu := \mathbb{E}[X] \in \mathbb{R}$ exists; if $\mathbb{E}|X| = \infty$, as for $X \sim \mathrm{Cauchy}(0, 1)$, $\mathbb{E}[X]$ is undefined, whereas if $\mathbb{E}|X| < \infty$ and $\operatorname{var}[X] = \infty$, (B.38) holds trivially with $+\infty$ on the right), and let $\epsilon > 0$ (`ProbabilityTheory.meas_ge_le_variance_div_sq` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 7.1`). *Proof*: Since $\epsilon > 0$, strict monotonicity of $u \mapsto u^{2}$ on $[0, \infty)$ gives $\{|X - \mu| > \epsilon\} = \{(X - \mu)^{2} > \epsilon^{2}\}$ (and $\{|X - \mu| \ge \epsilon\} = \{(X - \mu)^{2} \ge \epsilon^{2}\}$). Applying `Result (Markov's Inequality (standard form) B.36)` to the nonnegative Borel function $g(x) := (x - \mu)^{2} \ge 0$ at threshold $\epsilon^{2} > 0$ yields $\mathbb{P}[|X - \mathbb{E}[X]| > \epsilon] \le \mathbb{P}[|X - \mathbb{E}[X]| \ge \epsilon] \le \epsilon^{-2}\mathbb{E}[(X - \mathbb{E}[X])^{2}] = \epsilon^{-2}\operatorname{var}[X]$ without requiring $X$ to admit a density.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 247-251; manuscript p. 983.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L215-L229)

---

### Result (Gaussian Tail Inequality (Chernoff Bound) B.39)

**Depends on:** Result (Markov's Inequality (standard form) B.36), hansen_2022_probabilitystatistics :: Theorem 5.3

**Regime.** standard normal scalar random variable X ~ N(0, 1); threshold t > 0

**Delivers.** Chernoff upper-tail bound P[X > t] <= exp(-t^2 / 2)

**Statement.**
**Gaussian Tail Inequality (Chernoff Bound)**. If $X \sim \mathrm{~N}(0,1)$, then for any $t>0$,

$$
\mathbb{P}[X>t] \leq \exp \left(-\frac{t^{2}}{2}\right) . \tag{B.39}
$$

**Referenced equations:**

$$
\mathbb{P}[g(X)>\epsilon] \leq \epsilon^{-1} \mathbb{E}[g(X)] . \tag{B.36}
$$

**Proof.**
**Proof of Gaussian Tail Inequality (B.39)**. Since $t>0$, using Markov's inequality (B.36), and the moment generating function of the standard normal (See *Probability and Statistics for Economists*, Theorem 5.3)

$$
\mathbb{P}[X>t]=\mathbb{P}\left[\exp (t X)>\exp \left(t^{2}\right)\right] \leq \frac{\mathbb{E}[\exp (t X)]}{\exp \left(t^{2}\right)}=\frac{\exp \left(\frac{t^{2}}{2}\right)}{\exp \left(t^{2}\right)}
$$

which simplies to (B.39).

**Note (addendum).** Mathematical completion: Assume $X \sim \mathrm{N}(0, 1)$ and $t > 0$ (at $t = 0$, $\mathbb{P}[X > 0] = 1/2 \le 1 = \exp(0)$ also holds; Boucheron, Lugosi, and Massart (2013, Section 2.2)). In the printed proof, the set equality $\{X > t\} = \{\exp(\lambda X) > \exp(\lambda t)\}$ holds for every $\lambda > 0$ by strict monotonicity of $\exp$, and the Gaussian moment generating function identity $\mathbb{E}[\exp(\lambda X)] = \exp(\lambda^{2}/2)$ (`hansen_2022_probabilitystatistics :: Theorem 5.3`) follows directly by completing the square: $(2\pi)^{-1/2}\int_{-\infty}^{\infty} e^{\lambda x - x^{2}/2}\,dx = e^{\lambda^{2}/2}(2\pi)^{-1/2}\int_{-\infty}^{\infty} e^{-(x - \lambda)^{2}/2}\,dx = e^{\lambda^{2}/2}$. Minimizing the Chernoff bound $e^{-\lambda t}\mathbb{E}[e^{\lambda X}] = \exp(-\lambda t + \lambda^{2}/2)$ over $\lambda > 0$ attains its unique minimum at $\lambda = t > 0$, yielding (B.39), and symmetry $-X \sim \mathrm{N}(0, 1)$ together with `Result (Boole's Inequality (Union Bound) B.24)` gives the two-sided bound $\mathbb{P}[|X| > t] \le 2\exp(-t^{2}/2)$ for all $t \ge 0$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 253-257; proof lines 568-574; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L233-L260)

---

### Result (Bernstein's Inequality B.40)

**Depends on:** Result (Markov's Inequality (standard form) B.36)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; |X_i| <= M < infty; bar{sigma}^2 = sum_{i=1}^n E[X_i^2]; threshold epsilon > 0

**Delivers.** exponential tail bound for sums of bounded independent mean-zero random variables

**Statement.**
**Bernstein's Inequality**. If $X_{i} \in \mathbb{R}$ are independent, $\mathbb{E}\left[X_{i}\right]=0, \bar{\sigma}^{2}=\sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\right]$, and $\left|X_{i}\right| \leq M<\infty$, then for all $\epsilon>0$,

$$
\mathbb{P}\left[\left|\sum_{i=1}^{n} X_{i}\right|>\epsilon\right] \leq 2 \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \tag{B.40}
$$

**Referenced equations:**

$$
\mathbb{P}[g(X)>\epsilon] \leq \epsilon^{-1} \mathbb{E}[g(X)] . \tag{B.36}
$$

**Proof.**
**Proof of Bernsteins's Inequality (B.40)**. We first show

$$
\mathbb{P}\left[\sum_{i=1}^{n} X_{i}>\epsilon\right] \leq \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \tag{B.54}
$$

Set $\sigma_{i}^{2}=\mathbb{E}\left[X_{i}^{2}\right]$ and $t=\epsilon /\left(2 \bar{\sigma}^{2}+2 M \epsilon\right)>0$. Observe that

$$
t^{k} \leq \frac{\epsilon}{2 \bar{\sigma}^{2}}\left(\frac{1}{2 M}\right)^{k-2} t \tag{B.55}
$$

and $\left|X_{i}\right| \leq M$ implies

$$
\mathbb{E}\left[X_{i}^{k}\right] \leq \sigma_{i}^{2}(2 M)^{k-2} . \tag{B.56}
$$

Using Markov's inequality (B.36) the left side of (B.54) equals

$$
\mathbb{P}\left[\exp \left(t \sum_{i=1}^{n} X_{i}\right)>\exp (t \epsilon)\right] \leq e^{-t \epsilon} \mathbb{E}\left[\exp \left(t \sum_{i=1}^{n_{i}} X_{i}\right)\right]=e^{-t \epsilon} \prod_{i=1}^{n} \mathbb{E}\left[\exp \left(t X_{i}\right)\right] . \tag{B.57}
$$

Expanding the exponential function, using the assumption $\mathbb{E}\left[X_{i}\right]=0$, (B.55), and (B.56)

$$
\begin{aligned}
\mathbb{E}\left[\exp \left(t X_{i}\right)\right] & =1+t \mathbb{E}\left[x_{i}\right]+\sum_{k=2}^{\infty} \frac{t^{k} \mathbb{E}\left[X_{i}^{k}\right]}{k!} \\
& \leq 1+\frac{\sigma_{i}^{2} \epsilon t}{2 \bar{\sigma}^{2}} \sum_{k=2}^{\infty} \frac{1}{k!} \\
& \leq 1+\frac{\sigma_{i}^{2} \epsilon t}{2 \bar{\sigma}^{2}} \\
& \leq \exp \left(\frac{\sigma_{i}^{2} \epsilon t}{2 \bar{\sigma}^{2}}\right) .
\end{aligned}
$$

This means that the right side of (B.57) is less than

$$
\exp \left(-t \epsilon+\frac{\epsilon t}{2}\right)=\exp \left(-\frac{\epsilon t}{2}\right)=\exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon / 3}\right)
$$

the second equality using the defintion $t=\epsilon /\left(2 \bar{\sigma}^{2}+2 M \epsilon\right)$. This establishes (B.54).

Replacing $X_{i}$ with $-X_{i}$ in the above argument we obtain

$$
\mathbb{P}\left[\sum_{i=1}^{n} X_{i}<-\epsilon\right] \leq \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \tag{B.58}
$$

Together, (B.54) and (B.58) establish (B.40).

**Note (printed slip).** In the proof, display (B.57) prints upper summation limit $n_i$ for $n$ in the middle term, the next display prints lowercase $\mathbb{E}[x_i]$ for $\mathbb{E}[X_i]$, and the unnumbered display following it prints $4M\epsilon/3$ for $4M\epsilon$ in the denominator when substituting $t = \epsilon/(2\bar{\sigma}^2 + 2M\epsilon)$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $X_{1}, \dots, X_{n}$ are *mutually* independent (pairwise independence does not suffice for $\mathbb{E}[\prod_{i=1}^{n} e^{tX_{i}}] = \prod_{i=1}^{n} \mathbb{E}[e^{tX_{i}}]$) Borel-measurable real random variables with $\mathbb{E}[X_{i}] = 0$ and $|X_{i}| \le M$ $\mathbb{P}$-a.s. for all $i = 1, \dots, n$, and assume $M > 0$ (if $M = 0$, then $X_{i} = 0$ $\mathbb{P}$-a.s. and $\bar{\sigma}^{2} = 0$, so $\mathbb{P}[|\sum_{i=1}^{n} X_{i}| > \epsilon] = 0$ for $\epsilon > 0$ while the denominator $4\bar{\sigma}^{2} + 4M\epsilon = 0$ divides by zero; similarly, inside the proof, if $\bar{\sigma}^{2} = 0$ with $M > 0$ then $X_{i} = 0$ $\mathbb{P}$-a.s. and $0 \le 2\exp(-\epsilon/(4M))$ holds directly without dividing by $\bar{\sigma}^{2}$ in (B.55)). When $\bar{\sigma}^{2} > 0$ and $M > 0$: in (B.55), $t = \frac{\epsilon}{2\bar{\sigma}^{2} + 2M\epsilon} > 0$ satisfies both $t \le \frac{\epsilon}{2\bar{\sigma}^{2}}$ and $t \le \frac{1}{2M}$, so for every $k \ge 2$, $t^{k} = t \cdot t \cdot t^{k-2} \le \frac{\epsilon}{2\bar{\sigma}^{2}}(2M)^{-(k-2)}t$; in (B.56), $|X_{i}| \le M$ $\mathbb{P}$-a.s. implies $|\mathbb{E}[X_{i}^{k}]| \le \mathbb{E}[X_{i}^{2}|X_{i}|^{k-2}] \le \sigma_{i}^{2}M^{k-2} \le \sigma_{i}^{2}(2M)^{k-2}$; and in the Taylor expansion of $\mathbb{E}[\exp(tX_{i})]$, interchanging $\mathbb{E}$ and $\sum_{k=0}^{\infty}$ is justified by dominated convergence since $\sum_{k=0}^{N} \frac{t^{k}|X_{i}|^{k}}{k!} \le e^{tM} < \infty$ $\mathbb{P}$-a.s., with $\sum_{k=2}^{\infty} \frac{1}{k!} = e - 2 < 1$ and $1 + u \le e^{u}$. Note that retaining $M^{k-2}$ and $\sum_{k=2}^{\infty} \frac{(tM)^{k-2}}{k!} \le \frac{1}{2(1 - tM/3)}$ yields the classical sharper Bernstein bound $\mathbb{P}[|\sum_{i=1}^{n} X_{i}| > \epsilon] \le 2\exp(-\frac{\epsilon^{2}}{2\bar{\sigma}^{2} + 2M\epsilon/3})$ (Boucheron, Lugosi, and Massart (2013, Corollary 2.11); van der Vaart and Wellner (1996, Lemma 2.2.10); Billingsley (1999, Theorem M20)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 259-263; proof lines 576-625; manuscript p. 983.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L479-L532)

---

### Result (Bernstein's Inequality for Vectors B.41)

**Depends on:** Result (Triangle Inequality B.9), Result (Boole's Inequality (Union Bound) B.24), Result (Bernstein's Inequality B.40)

**Regime.** independent random vectors X_i in R^m; E[X_i] = 0; |X_{ji}| <= M < infty; bar{sigma}^2 = max_j sum_{i=1}^n E[X_{ji}^2]; threshold epsilon > 0

**Delivers.** exponential tail bound for the Euclidean norm of sums of bounded independent mean-zero random vectors

**Statement.**
**Bernstein's Inequality for Vectors**. If $X_{i}=\left(X_{1 i}, \ldots, X_{m i}\right)^{\prime}$ are independent random vectors, $\mathbb{E}\left[X_{i}\right]=0$, $\bar{\sigma}^{2}=\max _{j} \sum_{i=1}^{n} \mathbb{E}\left[X_{j i}^{2}\right]$, and $\left|X_{j i}\right| \leq M<\infty$, then for all $\epsilon>0$,

$$
\mathbb{P}\left[\left\|\sum_{i=1}^{n} X_{i}\right\|>\epsilon\right] \leq 2 m \exp \left(-\frac{\epsilon^{2}}{4 m^{2} \bar{\sigma}^{2}+4 m M \epsilon}\right) . \tag{B.41}
$$

**Referenced equations:**

$$
\|\boldsymbol{a}\| \leq \sum_{j=1}^{m}\left|a_{j}\right| . \tag{B.9}
$$

$$
\mathbb{P}[A \cup B] \leq \mathbb{P}[A]+\mathbb{P}[B] . \tag{B.24}
$$

$$
\mathbb{P}\left[\left|\sum_{i=1}^{n} X_{i}\right|>\epsilon\right] \leq 2 \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \tag{B.40}
$$

**Proof.**
**Proof of Bernsteins's Inequality for Vectors (B.41)**. By the triangle inequality (B.9), Boole's inequality (B.24), and then Bernstein's inequality (B.40)

$$
\begin{aligned}
\mathbb{P}\left[\left\|\sum_{i=1}^{n} X_{i}\right\|>\epsilon\right] & \leq \mathbb{P}\left[\sum_{j=1}^{m}\left|\sum_{i=1}^{n} X_{j i}\right|>\epsilon\right] \\
& \leq \mathbb{P}\left[\bigcup_{j=1}^{m} \mathbb{1}\left\{\left|\sum_{i=1}^{n} X_{j i}\right|>\epsilon / m\right\}\right] \\
& \leq \sum_{j=1}^{m} \mathbb{P}\left[\left|\sum_{i=1}^{n} X_{j i}\right|>\epsilon / m\right] \\
& \leq 2 m \exp \left(-\frac{(\epsilon / m)^{2}}{4 \bar{\sigma}^{2}+4 M(\epsilon / m)}\right)
\end{aligned}
$$

which is (B.41).

**Note (printed slip).** The second line of the proof's display writes the union of indicator functions $\bigcup_{j=1}^m \mathbb{1}\{|\sum_{i=1}^n X_{ji}| > \epsilon/m\}$ inside $\mathbb{P}[\cdot]$; read the union of events $\bigcup_{j=1}^m \{|\sum_{i=1}^n X_{ji}| > \epsilon/m\}$.

**Note (addendum).** Mathematical completion: Assume $m, n \ge 1$, $M > 0$, $\epsilon > 0$, and $X_{1}, \dots, X_{n}$ are *mutually* independent $\mathbb{R}^{m}$-valued random vectors with $\mathbb{E}[X_{i}] = \boldsymbol{0}$ and $|X_{ji}| \le M$ $\mathbb{P}$-a.s. for all $j, i$ (coordinates $(X_{1i}, \dots, X_{mi})$ within the same vector $X_{i}$ may be arbitrarily dependent; only independence across $i = 1, \dots, n$ is used). In the printed proof: $|X_{ji}| \le M$ $\mathbb{P}$-a.s. gives bounded scalar summands for each coordinate $j$; `Result (Triangle Inequality B.9)` gives $\|\sum_{i=1}^{n} X_{i}\| \le \sum_{j=1}^{m} |\sum_{i=1}^{n} X_{ji}|$; the inclusion $\{\sum_{j=1}^{m} |\sum_{i=1}^{n} X_{ji}| > \epsilon\} \subseteq \bigcup_{j=1}^{m} \{|\sum_{i=1}^{n} X_{ji}| > \epsilon/m\}$ holds by contraposition (if $|\sum_{i=1}^{n} X_{ji}| \le \epsilon/m$ for all $1 \le j \le m$, summing yields $\sum_{j=1}^{m} |\sum_{i=1}^{n} X_{ji}| \le \epsilon$); applying the $m$-event union bound (`Result (Boole's Inequality (Union Bound) B.24)`), `Result (Bernstein's Inequality B.40)` at threshold $\epsilon/m$ to each coordinate variance $\sigma_{(j)}^{2} := \sum_{i=1}^{n} \mathbb{E}[X_{ji}^{2}] \le \bar{\sigma}^{2}$, and monotonicity of $v \mapsto 2\exp(-\frac{\epsilon^{2}}{4m^{2}v + 4mM\epsilon})$ on $[0, \infty)$ yields (B.41) (using $\epsilon/\sqrt{m}$ rather than $\epsilon/m$ could tighten $4m^{2}\bar{\sigma}^{2}$ to $4m\bar{\sigma}^{2}$ since $\{\|S\| > \epsilon\} = \{\sum_{j=1}^{m} S_{j}^{2} > \epsilon^{2}\} \subseteq \bigcup_{j=1}^{m} \{|S_{j}| > \epsilon/\sqrt{m}\}$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 265-269; proof lines 627-638; manuscript p. 983.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L546-L706)

---

### Result (Bahr-Esseen Inequality B.42)

**Depends on:** Result (Loève's cr Inequality B.5), Result (Jensen's Inequality B.27)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; exponent 0 < r <= 2

**Delivers.** moment bound E|sum_{i=1}^n X_i|^r <= 2 sum_{i=1}^n E|X_i|^r

**Statement.**
**Bahr-Esseen Inequality**. If $X_{i} \in \mathbb{R}$ are independent and $\mathbb{E}\left[X_{i}\right]=0$, then for any $0<r \leq 2$,

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq 2 \sum_{i=1}^{n} \mathbb{E}\left|X_{i}\right|^{r} . \tag{B.42}
$$

**Referenced equations:**

$$
\left|\sum_{j=1}^{m} x_{j}\right|^{r} \leq \sum_{j=1}^{m}\left|x_{j}\right|^{r} \tag{B.5}
$$

$$
g(\mathbb{E}[X]) \leq \mathbb{E}[g(X)] . \tag{B.27}
$$

**Proof.**
**Proof of Bahr-Esseen Inequality (B.42)**. Our proof is taken from von Bahr and Esseen (1965). For $0<r \leq 1$ (B.42) holds by the $c_{r}$ inequality (B.5). For $r=2$, (B.42) holds by independence and direct calculation. We thus focus on the case $1<r<2$.

We start with a characterization of an absolute moment. Define the generalized cosine integral

$$
K(r)=\int_{0}^{\infty} t^{-(r+1)}(1-\cos (t)) d t \tag{B.59}
$$

which is finite for $0<r<2$. Making the change of variable $t=s x$ and rearranging we obtain

$$
|x|^{r}=K(r)^{-1} \int_{0}^{\infty} t^{-(r+1)}(1-\cos (t x)) d t .
$$

Let $C_{i}(t)$ denote the characteristic function of $X_{i}$ and let $R_{i}(t)=\mathbb{E}\left[\cos \left(t X_{i}\right)\right]$ denote its real part. Thus for any $0<r<2$

$$
\mathbb{E}\left|X_{i}\right|^{r}=K(r)^{-1} \int_{0}^{\infty} t^{-(r+1)}\left(1-R_{i}(t)\right) d t . \tag{B.60}
$$

Let $Y_{i}$ be an independent copy of $X_{i}$. The characteristic function of $X_{i}-Y_{i}$ is $C_{i}(t) C_{i}(-t)=\left|C_{i}(t)\right|^{2}$. The facts $\left|C_{i}(t)\right|^{2} \geq\left|R_{i}(t)\right|^{2}$ and $\left|R_{i}(t)\right| \leq 1$ imply

$$
1-\left|C_{i}(t)\right|^{2} \leq 1-R_{i}(t)^{2}=\left(1-R_{i}(t)\right)\left(1+R_{i}(t)\right) \leq 2\left(1-R_{i}(t)\right) . \tag{B.61}
$$

Using the characterization (B.60), (B.61), and (B.60) again we find that for $0<r<2$

$$
\begin{aligned}
\mathbb{E}\left|X_{i}-Y_{i}\right|^{r} & =K(r)^{-1} \int_{0}^{\infty} t^{-(r+1)}\left(1-\left|C_{i}(t)\right|^{2}\right) d t \\
& \leq 2 \sum_{i=1}^{n} K(r)^{-1} \int_{0}^{\infty} t^{-(r+1)}\left(1-R_{i}(t)\right) d t \\
& =2 \mathbb{E}\left|X_{i}\right|^{r} . \tag{B.62}
\end{aligned}
$$

Let $\mathbb{E}_{Y}$ denote expectation over $Y_{i}$. Since $X_{i}$ and $Y_{i}$ have the same distribution, $\mathbb{E}_{Y}\left[Y_{i}\right]=0$. Using Jensen's inequality (B.27) because $|u|^{r}$ is convex for $r \geq 1$,

$$
\begin{aligned}
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} & =\mathbb{E}\left|\mathbb{E}_{Y} \sum_{i=1}^{n}\left(X_{i}-Y_{i}\right)\right|^{r} \\
& \leq \mathbb{E}\left[\mathbb{E}_{Y}\left|\sum_{i=1}^{n}\left(X_{i}-Y_{i}\right)\right|^{r}\right] \\
& =\mathbb{E}\left|\sum_{i=1}^{n} Z_{i}\right|^{r} \tag{B.63}
\end{aligned}
$$

where the final equality sets $Z_{i}=X_{i}-Y_{i}$.

Since the $Z_{i}$ are mutually independent, the characteristic function of $\sum_{i=1}^{n} Z_{i}$ is $\prod_{i=1}^{n}\left|C_{i}(t)\right|^{2}$, which is real. We next employ the following inequality. If $\left|a_{i}\right| \leq 1$ then

$$
1-\prod_{i=1}^{n} a_{i} \leq \sum_{i=1}^{n}\left(1-a_{i}\right) . \tag{B.64}
$$

To establish (B.64) first do so for $n=2$ and then apply induction. The inequality follows from $0 \leq \left(1-a_{1}\right)\left(1-a_{2}\right)=1-a_{1}-a_{2}+a_{1} a_{2}$ and rearranging. Since $\left|C_{i}(t)\right| \leq 1$ (B.64) implies

$$
1-\prod_{i=1}^{n}\left|C_{i}(t)\right|^{2} \leq \sum_{i=1}^{n}\left(1-\left|C_{i}(t)\right|^{2}\right) . \tag{B.65}
$$

Recalling the characterization (B.60) and the fact that the the characteristic function of $\sum_{i=1}^{n} Z_{i}$ is $\prod_{i=1}^{n}\left|C_{i}(t)\right|^{2}$, applying (B.65), and then using (B.60) again

$$
\begin{aligned}
\mathbb{E}\left|\sum_{i=1}^{n} Z_{i}\right|^{r} & =K(r)^{-1} \int_{0}^{\infty} t^{-(r+1)}\left(1-\prod_{i=1}^{n}\left|C_{i}(t)\right|^{2}\right) d t \\
& \leq \sum_{i=1}^{n} K(r)^{-1} \int_{0}^{\infty} t^{-(r+1)}\left(1-\left|C_{i}(t)\right|^{2}\right) d t \\
& =\sum_{i=1}^{n} \mathbb{E}\left|Z_{i}\right|^{r} \\
& =\sum_{i=1}^{n} \mathbb{E}\left|X_{i}-Y_{i}\right|^{r} \\
& \leq 2 \sum_{i=1}^{n} \mathbb{E}\left|X_{i}\right|^{r} .
\end{aligned}
$$

The final inequality is (B.62). Combined with (B.63) this is (B.42).

**Note (printed slip).** The middle line of display (B.62) includes an extraneous $\sum_{i=1}^n$ in a bound for a single index $i$; read $2 K(r)^{-1} \int_0^\infty t^{-(r+1)}(1 - R_i(t))\,dt$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and Borel-measurable real random variables $X_{1}, \dots, X_{n}$ with $\mathbb{E}|X_{i}|^{r} < \infty$ ($1 \le i \le n$; if $\sum_{i=1}^{n} \mathbb{E}|X_{i}|^{r} = \infty$, (B.42) holds trivially). Notice two distinct regimes in $0 < r \le 2$: for $0 < r \le 1$, `Result (Loève's cr Inequality B.5)` gives $|\sum_{i=1}^{n} X_{i}|^{r} \le \sum_{i=1}^{n} |X_{i}|^{r}$ pointwise and hence $\mathbb{E}|\sum_{i=1}^{n} X_{i}|^{r} \le \sum_{i=1}^{n} \mathbb{E}|X_{i}|^{r} \le 2\sum_{i=1}^{n} \mathbb{E}|X_{i}|^{r}$ *without* needing independence or $\mathbb{E}[X_{i}] = 0$ (which need not even exist when $0 < r < 1$ and $\mathbb{E}|X_{i}| = \infty$); for $1 < r \le 2$, `Result (Lyapunov's Inequality B.35)` ensures $\mathbb{E}|X_{i}| \le (\mathbb{E}|X_{i}|^{r})^{1/r} < \infty$ so $\mathbb{E}[X_{i}] = 0$ is well-defined, and both mutual independence and $\mathbb{E}[X_{i}] = 0$ are essential (for the independent but uncentred $X_{i} \equiv 1$ and $r = 3/2$, $n^{3/2} > 2n$ for $n \ge 5$; the centred but dependent choice $X_{i} := \eta$ for a single Rademacher variable $\eta$ gives the same numbers, since $\mathbb{E}|n\eta|^{3/2} = n^{3/2}$). In the $1 < r < 2$ proof: $K(r) = \int_{0}^{\infty} u^{-(r+1)}(1 - \cos u)\,du \in (0, \infty)$ converges because $0 \le 1 - \cos u \le u^{2}/2$ on $(0, 1]$ gives $\int_{0}^{1} \frac{1}{2}u^{1-r}\,du = \frac{1}{2(2-r)} < \infty$ ($r < 2$) and $0 \le 1 - \cos u \le 2$ on $[1, \infty)$ gives $\int_{1}^{\infty} 2u^{-(r+1)}\,du = \frac{2}{r} < \infty$ ($r > 0$); the change of variable in $|x|^{r} = K(r)^{-1}\int_{0}^{\infty} t^{-(r+1)}(1 - \cos(tx))\,dt$ holds trivially at $x = 0$ and uses $u = t|x|$ ($t = u/|x|$, $dt = |x|^{-1}\,du$, and $\cos(-u) = \cos u$, rather than the printed $t = sx$) for $x \ne 0$; and Tonelli's theorem justifies interchanging $\mathbb{E}$ and $\int_{0}^{\infty}$ in (B.59)–(B.62) because $t^{-(r+1)}(1 - \cos(tS_{n})) \ge 0$. By von Bahr and Esseen (1965, Theorem 2) (see also Hall and Heyde (1980, Section 2.6)), (B.42) with the same constant $2$ extends from independent summands to any martingale difference sequence $(X_{i}, \mathcal{F}_{i})_{i=1}^{n}$ ($\mathbb{E}[X_{i} \mid \mathcal{F}_{i-1}] = 0$) with $1 \le r \le 2$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 271-275; proof lines 640-712; manuscript p. 983.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) von Bahr, Bengt and Carl-Gustav Esseen (1965): “Inequalities for the $r^{th}$ absolute moment of a sum of random variables, $1 \le r \le 2$,” *The Annals of Mathematical Statistics*, 36, 299-303. · [DOI 10.1214/aoms/1177700291](https://doi.org/10.1214/aoms/1177700291)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L897-L1049). Also: [`result_bahr_esseen_inequality_b_le_one`](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L1051-L1099)

---

### Definition (B.4 Rademacher random variable)

**Depends on:** none

**Statement.**
Some of the following inequalities make use of **Rademacher** random variables $\varepsilon$ which are two-point discrete variables satisfying

$$
\begin{aligned}
\mathbb{P}[\varepsilon=1] & =\frac{1}{2} \\
\mathbb{P}[\varepsilon=-1] & =\frac{1}{2} .
\end{aligned}
$$

**Note (addendum).** Mathematical completion: Formally, a Rademacher random variable is a Borel-measurable map $\varepsilon : (\Omega, \mathcal{F}, \mathbb{P}) \to \mathbb{R}$ with pushforward law $\mathbb{P} \circ \varepsilon^{-1} = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{+1}$. Consequently, $|\varepsilon| = 1$ and $\varepsilon^{2} = 1$ on $\{\varepsilon \in \{-1, 1\}\}$ ($\mathbb{P}$-a.s.), $\varepsilon$ is symmetric ($-\varepsilon \stackrel{d}{=} \varepsilon$), all odd moments vanish ($\mathbb{E}[\varepsilon^{2k+1}] = 0$), all even moments equal $1$ ($\mathbb{E}[\varepsilon^{2k}] = 1$), and its cumulant generating function satisfies $\log \mathbb{E}[e^{a\varepsilon}] = \log \cosh(a) \le a^{2}/2$ for all $a \in \mathbb{R}$, making $\varepsilon$ sub-Gaussian with optimal variance proxy $1$ (Boucheron, Lugosi, and Massart (2013, Lemma 2.2)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 277-284; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001)

---

### Result (Exponential Inequality B.43)

**Depends on:** Definition (B.4 Rademacher random variable)

**Regime.** independent Rademacher random variables varepsilon_1, ..., varepsilon_n; arbitrary real constants a_1, ..., a_n

**Delivers.** sub-Gaussian moment generating function bound E[exp(sum_{i=1}^n a_i varepsilon_i)] <= exp((sum_{i=1}^n a_i^2) / 2)

**Statement.**
**Exponential Inequality**. If $\varepsilon_{i}$ are independent Rademacher random variables, then for any constants $a_{i}$,

$$
\mathbb{E}\left[\exp \left(\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right)\right] \leq \exp \left(\frac{\sum_{i=1}^{n} a_{i}^{2}}{2}\right) . \tag{B.43}
$$

**Proof.**
**Proof of Exponential Inequality (B.43)**. Using the definition of the exponential function and the fact $(2 k)!\geq 2^{k} k!$,

$$
\begin{aligned}
\frac{\exp (-u)+\exp (u)}{2} & =\frac{1}{2} \sum_{k=0}^{\infty} \frac{1}{k!}\left((-u)^{k}+u^{k}\right) \\
& =\sum_{k=0}^{\infty} \frac{u^{2 k}}{(2 k)!} \\
& \leq \sum_{k=0}^{\infty} \frac{\left(u^{2} / 2\right)^{k}}{k!} \\
& =\exp \left(\frac{u^{2}}{2}\right) . \tag{B.66}
\end{aligned}
$$

Taking expectations and applying (B.66),

$$
\exp \left(a_{i} \varepsilon_{i}\right)=\frac{\exp \left(-a_{i}\right)+\exp \left(-a_{i}\right)}{2} \leq \exp \left(\frac{\lambda^{2} a_{i}^{2}}{2}\right) . \tag{B.67}
$$

Since the $\varepsilon_{i}$ are independent and applying (B.67),

$$
\mathbb{E}\left[\exp \left(\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right)\right]=\prod_{i=1}^{n} \mathbb{E}\left[\exp \left(a_{i} \varepsilon_{i}\right)\right] \leq \prod_{i=1}^{n} \exp \left(\frac{\lambda^{2} a_{i}^{2}}{2}\right)=\exp \left(\frac{\lambda^{2} \sum_{i=1}^{n} a_{i}^{2}}{2}\right) . \tag{B.68}
$$

This is (B.43).

**Note (printed slip).** Display (B.67) omits $\mathbb{E}[\cdot]$ on the left-hand side, prints $\exp(-a_i) + \exp(-a_i)$ for $\exp(-a_i) + \exp(a_i)$ in the numerator, and inserts an extraneous factor $\lambda^2$ on the right-hand side (carried into (B.68)); read $\mathbb{E}[\exp(a_i\varepsilon_i)] = (\exp(-a_i) + \exp(a_i))/2 \leq \exp(a_i^2/2)$ and omit $\lambda^2$ in (B.68).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, real constants $a_{1}, \dots, a_{n} \in \mathbb{R}$, and *mutually* independent Rademacher random variables $\varepsilon_{1}, \dots, \varepsilon_{n}$ (complementing the printed slips in (B.67)–(B.68)). In the proof of $\cosh(a) = \sum_{k=0}^{\infty} \frac{a^{2k}}{(2k)!} \le \sum_{k=0}^{\infty} \frac{(a^{2}/2)^{k}}{k!} = \exp(a^{2}/2)$, the factorial inequality $(2k)! \ge 2^{k}k!$ holds for every integer $k \ge 0$ (equality at $k = 0, 1$) because $(2k)! = \prod_{j=1}^{k} (2j)(2j - 1) = 2^{k}k!\prod_{j=1}^{k} (2j - 1) \ge 2^{k}k!$, and mutual independence of $(\varepsilon_{1}, \dots, \varepsilon_{n})$ justifies $\mathbb{E}[\prod_{i=1}^{n} \exp(a_{i}\varepsilon_{i})] = \prod_{i=1}^{n} \mathbb{E}[\exp(a_{i}\varepsilon_{i})]$ (`hansen_2022_probabilitystatistics :: Theorem 4.5`). Combining (B.43) applied to $\lambda a_{i}$ ($\lambda > 0$) with Chernoff's bound gives Hoeffding's Rademacher tail bound $\mathbb{P}[|\sum_{i=1}^{n} a_{i}\varepsilon_{i}| > t] \le 2\exp(-t^{2}/(2\sum_{i=1}^{n} a_{i}^{2}))$ for all $t > 0$ ($\sum_{i=1}^{n} a_{i}^{2} > 0$), and Hoeffding's lemma extends (B.43) to any mutually independent centered random variables $X_{i} \in [c_{i}, d_{i}]$ as $\mathbb{E}[\exp(\sum_{i=1}^{n} X_{i})] \le \exp(\frac{1}{8}\sum_{i=1}^{n} (d_{i} - c_{i})^{2})$ (Boucheron, Lugosi, and Massart (2013, Lemma 2.2) and Boucheron, Lugosi, and Massart (2013, Theorem 2.8); van der Vaart and Wellner (1996, Lemma 2.2.8)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 286-290; proof lines 714-737; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L1144-L1173)

---

### Result (Symmetrization Inequality B.44)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Jensen's Inequality B.27), Result (Loève's cr Inequality B.5)

**Regime.** independent scalar random variables X_1, ..., X_n with E[X_i] = 0; independent Rademacher random variables varepsilon_1, ..., varepsilon_n (mutually independent of X); exponent r >= 1

**Delivers.** symmetrization moment bound E|sum_{i=1}^n X_i|^r <= 2^r E|sum_{i=1}^n X_i varepsilon_i|^r

**Statement.**
**Symmetrization Inequality**. If $X_{i} \in \mathbb{R}$ are independent, $\mathbb{E}\left[X_{i}\right]=0$, and $\varepsilon_{i}$ are independent Rademacher random variables, then for any $r \geq 1$,

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq 2^{r} \mathbb{E}\left|\sum_{i=1}^{n} X_{i} \varepsilon_{i}\right|^{r} . \tag{B.44}
$$

**Referenced equations:**

$$
\left|\sum_{j=1}^{m} x_{j}\right|^{r} \leq m^{r-1} \sum_{j=1}^{m}\left|x_{j}\right|^{r} . \tag{B.6}
$$

$$
g(\mathbb{E}[X]) \leq \mathbb{E}[g(X)] . \tag{B.27}
$$

**Proof.**
**Proof of Symmetrization Inequality (B.44)**. Let $Y_{j i}$ be an independent copy of $X_{j i}$ (a random variable independent of $X_{j i}$ with the same distribution). Let $\mathbb{E}_{X}$ denote expectation conditional on $X_{j i}$. Since $\mathbb{E}_{X}\left[Y_{j i}\right]=0$,

$$
\mathbb{E}_{X}\left[\sum_{i=1}^{n}\left(X_{j i}-Y_{j i}\right)\right]=\sum_{i=1}^{n} X_{j i} . \tag{B.69}
$$

Using (B.69) and Jensen's inequality (B.27) (because $|u|^{r}$ is convex for $r \geq 1$ )

$$
\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} X_{j i}\right|^{r}=\max _{1 \leq j \leq J}\left|\mathbb{E}_{X}\left[\sum_{i=1}^{n}\left(X_{j i}-Y_{j i}\right)\right]\right|^{r} \leq \max _{1 \leq j \leq J} \mathbb{E}_{X}\left|\sum_{i=1}^{n}\left(X_{j i}-Y_{j i}\right)\right|^{r} \leq \mathbb{E}_{X} \max _{1 \leq j \leq J}\left|\sum_{i=1}^{n}\left(X_{j i}-Y_{j i}\right)\right|^{r} .
$$

Taking unconditional expectations we obtain

$$
\mathbb{E}\left[\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} X_{j i}\right|^{r}\right] \leq \mathbb{E}\left[\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n}\left(X_{j i}-Y_{j i}\right)\right|^{r}\right] . \tag{B.70}
$$

The random variables $X_{j i}-Y_{j i}$ are symmetrically distributed about 0, and therefore have the same distribution as $\left(X_{j i}-Y_{j i}\right) \varepsilon_{i}$. Making this substitution and applying the $c_{r}$ inequality (B.6), (B.70) equals

$$
\begin{aligned}
\mathbb{E}\left[\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n}\left(X_{j i}-Y_{j i}\right) \varepsilon_{i}\right|^{r}\right] & \leq 2^{r-1}\left(\mathbb{E}\left[\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} X_{j i} \varepsilon_{i}\right|^{r}\right]+\mathbb{E}\left[\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} Y_{j i} \varepsilon_{i}\right|^{r}\right]\right) \\
& =2^{r} \mathbb{E}\left[\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} X_{j i} \varepsilon_{i}\right|^{r}\right],
\end{aligned}
$$

where the final equality holds because the two sums are identically distributed. This is (B.44).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $r \ge 1$, $X_{1}, \dots, X_{n}$ are mutually independent real random variables with $\mathbb{E}|X_{i}| < \infty$ and $\mathbb{E}[X_{i}] = 0$ (and $\mathbb{E}|X_{i}|^{r} < \infty$, else the right side is $+\infty$ or both sides are infinite), and $\varepsilon_{1}, \dots, \varepsilon_{n}$ are mutually independent Rademacher random variables that are *jointly independent of $(X_{1}, \dots, X_{n})$* (van der Vaart and Wellner (1996, Lemma 2.3.1); Boucheron, Lugosi, and Massart (2013, Lemma 11.4)). Joint independence $(\varepsilon_{1}, \dots, \varepsilon_{n}) \mathrel{\perp\!\!\!\perp} (X_{1}, \dots, X_{n})$ is omitted in the statement and proof but is indispensable: if $\varepsilon_{1}, \varepsilon_{2}$ are independent Rademachers and we set $X_{1} := \varepsilon_{1}, X_{2} := -\varepsilon_{2}$, then $X_{1}, X_{2}$ are independent centered Rademachers with $\mathbb{E}|X_{1} + X_{2}|^{2} = 2$, whereas $X_{1}\varepsilon_{1} + X_{2}\varepsilon_{2} = 1 - 1 = 0$ identically so the right-hand side of (B.44) is $0 < 2$! In the printed proof of the maximal extension ($1 \le j \le J$), the random *vectors* $\boldsymbol{X}_{i} := (X_{1i}, \dots, X_{Ji})^{\prime} \in \mathbb{R}^{J}$ must be mutually independent across $i = 1, \dots, n$ (with $(\varepsilon_{1}, \dots, \varepsilon_{n}) \mathrel{\perp\!\!\!\perp} (\boldsymbol{X}_{1}, \dots, \boldsymbol{X}_{n})$): letting $(\boldsymbol{Y}_{1}, \dots, \boldsymbol{Y}_{n})$ be an independent copy of $(\boldsymbol{X}_{1}, \dots, \boldsymbol{X}_{n})$ independent of $\boldsymbol{\varepsilon}$, each pair $(\boldsymbol{X}_{i}, \boldsymbol{Y}_{i})$ is exchangeable so $\boldsymbol{D}_{i} := \boldsymbol{X}_{i} - \boldsymbol{Y}_{i}$ satisfies $-\boldsymbol{D}_{i} \stackrel{d}{=} \boldsymbol{D}_{i}$ independently across $i = 1, \dots, n$, whence $(\boldsymbol{D}_{1}, \dots, \boldsymbol{D}_{n}) \stackrel{d}{=} (e_{1}\boldsymbol{D}_{1}, \dots, e_{n}\boldsymbol{D}_{n})$ for every deterministic sign vector $(e_{1}, \dots, e_{n}) \in \{-1, +1\}^{n}$ and therefore $(\boldsymbol{D}_{1}, \dots, \boldsymbol{D}_{n}) \stackrel{d}{=} (\varepsilon_{1}\boldsymbol{D}_{1}, \dots, \varepsilon_{n}\boldsymbol{D}_{n})$ unconditionally. Note also the reverse desymmetrization bound $\mathbb{E}|\sum_{i=1}^{n} X_{i}\varepsilon_{i}|^{r} \le 2^{r}\mathbb{E}|\sum_{i=1}^{n} X_{i}|^{r}$ when $\mathbb{E}[X_{i}] = 0$ (by conditioning on $\boldsymbol{\varepsilon}$ and subtracting $\sum_{i=1}^{n} \varepsilon_{i}\mathbb{E}[Y_{i}] = 0$).

**Note.** The proof establishes the maximal generalization over $1 \leq j \leq J$, which specializes to (B.44) when $J = 1$. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 292-296; proof lines 739-766; manuscript p. 984.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L1239-L1510)

---

### Result (Khintchine's Inequality B.45)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Lyapunov's Inequality B.35), Result (Jensen's Inequality B.2), Theorem 5.1

**Regime.** independent Rademacher random variables varepsilon_1, ..., varepsilon_n; real numbers a_1, ..., a_n; exponent r > 0

**Delivers.** moment bound E|sum_{i=1}^n a_i varepsilon_i|^r <= K_r (sum_{i=1}^n a_i^2)^{r/2} with sharp Gaussian constant K_r

**Statement.**
**Khintchine's Inequality**. If $\varepsilon_{i}$ are independent Rademacher random variables, then for any $r>0$ and any real numbers $a_{i}$,

$$
\mathbb{E}\left|\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right|^{r} \leq K_{r}\left(\sum_{i=1}^{n} a_{i}^{2}\right)^{r / 2}, \tag{B.45}
$$

where $K_{r}=1$ for $r \leq 2$ and $K_{r}=2^{r / 2} \Gamma((r+1) / 2)) / \pi^{1 / 2}$ for $r \geq 2$.

**Referenced equations:**

$$
g\left(\sum_{j=1}^{m} a_{j} x_{j}\right) \leq \sum_{j=1}^{m} a_{j} g\left(x_{j}\right) . \tag{B.2}
$$

$$
\left(\mathbb{E}\|X\|^{r}\right)^{1 / r} \leq\left(\mathbb{E}\|X\|^{p}\right)^{1 / p} . \tag{B.35}
$$

**Proof.**
**Proof of Khintchine's Inequality (B.45)**. For $r \leq 2$ by Lyapunov's inequality (B.35)

$$
\left(\mathbb{E}\left|\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right|^{r}\right)^{1 / r} \leq\left(\mathbb{E}\left|\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right|^{2}\right)^{1 / 2}=\left(\sum_{i=1}^{n} \mathbb{E}\left[a_{i}^{2} \varepsilon_{i}^{2}\right]\right)^{1 / 2}=\left(\sum_{i=1}^{n} a_{i}^{2}\right)^{1 / 2}
$$

which is (B.45) with $K_{r}=1$.

Take $r \geq 2$. Let $b_{i}=a_{i} /\left(\sum_{i=1}^{n} a_{i}^{2}\right)^{1 / 2}$ so $\sum_{i=1}^{n} b_{i}^{2}=1$. Then

$$
\mathbb{E}\left|\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right|^{r}=\left(\sum_{i=1}^{n} a_{i}^{2}\right)^{r / 2} \mathbb{E}\left|\sum_{i=1}^{n} b_{i} \varepsilon_{i}\right|^{r} . \tag{B.71}
$$

We show below that the expectation is bounded by replacing the $b_{i}$ with the common value $n^{-1 / 2}$. Thus

$$
\begin{aligned}
\mathbb{E}\left|\sum_{i=1}^{n} b_{i} \varepsilon_{i}\right|^{r} & \leq \mathbb{E}\left|\frac{1}{\sqrt{n}} \sum_{i=1}^{n} \varepsilon_{i}\right|^{r}  \tag{B.72}\\
& \leq \limsup _{n \rightarrow \infty} \mathbb{E}\left|\frac{1}{\sqrt{n}} \sum_{i=1}^{n} \varepsilon_{i}\right|^{r} \\
& =\mathbb{E}|Z|^{r}=2^{r / 2} \Gamma((r+1) / 2)) / \pi^{1 / 2} .
\end{aligned}
$$

The second-to-last equality follows from the central limit theorem and the fact that $\varepsilon_{i}$ are bounded and thus uniformly integrable. The final equality is Theorem 5.1.4. Together with (B.71) this is (B.45) with $K_{r}=2^{r / 2} \Gamma((r+1) / 2)) / \pi^{1 / 2}$.

The proof is completed by showing (B.72). Without loss of generality assume $b_{i} \geq 0$ and are ordered ascending, so that $b_{1}$ is the smallest and $b_{n}$ is the largest. The argument below shows that the left side of (B.72) is increased if we replace $b_{1}$ and $b_{n}$ by the common value $\sqrt{\left(b_{1}^{2}+b_{n}^{2}\right) / 2}$ (which does not alter the sum $\sum_{i=1}^{n} b_{i}^{2}$ ). Iteratively this implies (B.72).

Set $S=\sum_{i=2}^{n-1} b_{i} \varepsilon_{i}$. Then

$$
\begin{aligned}
\mathbb{E}\left[\left|\sum_{i=1}^{n} b_{i} \varepsilon_{i}\right|^{r} \mid S\right] & =\mathbb{E}\left[\left|b_{1} \varepsilon_{1}+b_{n} \varepsilon_{n}+S\right|^{r} \mid S\right] \\
& =\frac{1}{4}\left[\left|b_{1}+b_{n}+S\right|^{r}+\left|b_{1}-b_{n}+S\right|^{r}+\left|-b_{1}+b_{n}+S\right|^{r}+\left|-b_{1}-b_{n}+S\right|^{r}\right] \\
& =g\left(u_{1}\right)+g\left(u_{2}\right) \tag{B.73}
\end{aligned}
$$

where

$$
\begin{aligned}
g(u) & =\frac{1}{4}\left(|S+\sqrt{u}|^{r}+|S-\sqrt{u}|^{r}\right) \\
u_{1} & =\left(b_{1}+b_{n}\right)^{2} \\
u_{2} & =\left(b_{n}-b_{1}\right)^{2} .
\end{aligned}
$$

The function $g(u)$ is convex on $u \geq 0$ because $S \geq 0$ and $r \geq 2$. (For a formal proof see Whittle (1960, Lemma 1.) Set $c=2\left(b_{1}^{2}+b_{n}^{2}\right)$. We find

$$
\begin{aligned}
g\left(u_{1}\right)+g\left(u_{2}\right) & =g\left(\frac{u_{1}}{c} w_{1}+\left(1-\frac{u_{1}}{c}\right) 0\right)+g\left(\frac{u_{2}}{c} c+\left(1-\frac{u_{2}}{c}\right) 0\right) \\
& \leq \frac{u_{1}}{c} g(c)+\left(1-\frac{u_{1}}{c}\right) g(0)+\frac{u_{2}}{c} g(c)+\left(1-\frac{u_{2}}{c}\right) g(0) \\
& =g(c)+g(0) .
\end{aligned}
$$

The inequality is two applications of Jensen's (B.2) and the final equality is $u_{1}+u_{2}=c$. Combined with (B.73) we have shown that

$$
\mathbb{E}\left[\left|\sum_{i=1}^{n} b_{i} \varepsilon_{i}\right|^{r} \mid S\right] \leq g(c)+g(0) .
$$

The right-hand-side is (B.73) when $b_{1}=b_{n}=\sqrt{c} / 2$.

This means that the left side of (B.72) can be increased by replacing $b_{1}$ and $b_{n}$ by the common value $\sqrt{c} / 2$ as described earlier. Iteratively, we replace the smallest and largest $b_{i}$ by their common value, with each step increasing the expectation. In the limit we obtain (B.72).

**Note (printed slip).** Both the statement and the proof print an extra closing parenthesis in $K_r = 2^{r/2}\Gamma((r+1)/2))/\pi^{1/2}$; read $K_r = 2^{r/2}\Gamma((r+1)/2)/\pi^{1/2}$.

**Note (printed slip).** In the proof, the convexity justification writes '$S \geq 0$' whereas $S = \sum_{i=2}^{n-1} b_i \varepsilon_i$ can take negative values (since $g(u)$ depends on $S$ only through $|S|$, convexity on $u \geq 0$ still holds for all $S \in \mathbb{R}$), and the next display writes '$g((u_1/c)w_1 + (1 - u_1/c)0)$' with $w_1$ in place of $c$; read '$g((u_1/c)c + (1 - u_1/c)0)$'.

**Note (addendum).** Mathematical completion (repair of $2 < r < 3$ convexity gap, $a = 0$ guard, and complete proof for all $r > 0$): Assume $n \ge 1$, $r > 0$, $a_{1}, \dots, a_{n} \in \mathbb{R}$, and mutually independent Rademacher random variables $\varepsilon_{1}, \dots, \varepsilon_{n}$ (removing the extra parenthesis in $K_{r} = 2^{r/2}\Gamma((r+1)/2)/\pi^{1/2}$ for $r \ge 2$). First, if $\sum_{i=1}^{n} a_{i}^{2} = 0$, then $a_{1} = \dots = a_{n} = 0$ and both sides of (B.45) equal $0$ (avoiding division by zero in $b_{i} = a_{i}/(\sum_{j=1}^{n} a_{j}^{2})^{1/2}$). Second, for $0 < r \le 2$, the printed proof via `Result (Lyapunov's Inequality B.35)` ($\mathbb{E}|\sum_{i=1}^{n} a_{i}\varepsilon_{i}|^{r} \le (\mathbb{E}|\sum_{i=1}^{n} a_{i}\varepsilon_{i}|^{2})^{r/2} = (\sum_{i=1}^{n} a_{i}^{2})^{r/2}$) is complete with $K_{r} = 1$. Third, in the printed $r \ge 2$ proof, both the claimed convexity of $g(u) = \frac{1}{4}(|S + \sqrt{u}|^{r} + |S - \sqrt{u}|^{r})$ on $[0, \infty)$ (cited from Whittle (1960, Lemma 1), who states $r \ge 3$) and step (B.72) ($\mathbb{E}|\sum_{i=1}^{n} b_{i}\varepsilon_{i}|^{r} \le \mathbb{E}|n^{-1/2}\sum_{i=1}^{n} \varepsilon_{i}|^{r}$) *hold for $r \ge 3$ (and at $r = 2$) but fail for $2 < r < 3$*! Indeed, for $s := |S| > 0$ and $0 < \sqrt{u} < s$, Taylor expansion gives $4g(u) = (s + \sqrt{u})^{r} + (s - \sqrt{u})^{r} = 2s^{r} + r(r-1)s^{r-2}u + \frac{1}{12}r(r-1)(r-2)(r-3)s^{r-4}u^{2} + O(u^{3})$, whose $u^{2}$ coefficient is strictly *negative* when $2 < r < 3$ ($g^{\prime\prime}(0^{+}) < 0$), and at $r = 5/2, n = 3$, $\boldsymbol{b} = (2^{-1/2}, 2^{-1/2}, 0)^{\prime}$ gives $\mathbb{E}|\sum_{i=1}^{3} b_{i}\varepsilon_{i}|^{5/2} = 2^{1/4} \approx 1.1892 > 1.1770 \approx \frac{1}{4}3^{5/4} + \frac{3}{4}3^{-5/4} = \mathbb{E}|3^{-1/2}\sum_{i=1}^{3} \varepsilon_{i}|^{5/2}$, falsifying (B.72)! To complete the proof rigorously: (a) *For $r \ge 3$*, set $f(t) := |t|^{r} \in C^{2}(\mathbb{R})$ and $h(x) := f(s + x) + f(s - x)$ ($s = |S| \ge 0, x \ge 0$), so $4g(u) = h(\sqrt{u})$ and $16u^{3/2}g^{\prime\prime}(u) = \psi(\sqrt{u})$ with $\psi(x) := x h^{\prime\prime}(x) - h^{\prime}(x)$; then $\psi(0) = 0$ and for $x > 0$ ($x \ne s$), $\psi^{\prime}(x) = x[f^{\prime\prime\prime}(s + x) - f^{\prime\prime\prime}(s - x)] \ge 0$ because $t \mapsto f^{\prime\prime\prime}(t) = r(r-1)(r-2)|t|^{r-3}\operatorname{sgn}(t)$ is nondecreasing on $\mathbb{R}$ for $r \ge 3$, proving $g^{\prime\prime}(u) \ge 0$ and hence (B.72). Moreover, for fixed $n$, applying (B.72) in $\mathbb{R}^{2n}$ to $(n^{-1/2}, \dots, n^{-1/2}, 0, \dots, 0)^{\prime}$ yields $A_{n} := \mathbb{E}|n^{-1/2}\sum_{i=1}^{n} \varepsilon_{i}|^{r} \le A_{2n} \le \dots \le A_{2^{k}n}$; since $W_{m} := m^{-1/2}\sum_{i=1}^{m} \varepsilon_{i} \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$ by `Theorem 6.3` and $\sup_{m \ge 1} \mathbb{E}|W_{m}|^{r+1} =: B < \infty$ (proved in (b) below) implies $|\mathbb{E}|W_{m}|^{r} - \mathbb{E}[\min(|W_{m}|^{r}, M)]| \le M^{-1/r}B \to 0$ uniformly in $m$ as $M \to \infty$ (Billingsley (1995, Theorem 25.12); cf. `hansen_2022_probabilitystatistics :: Theorem 9.6`), $A_{n} \le \lim_{k \to \infty} A_{2^{k}n} = \mathbb{E}|Z|^{r} = 2^{r/2}\Gamma((r+1)/2)/\pi^{1/2}$ (since $\mathbb{E}|Z|^{r} = 2(2\pi)^{-1/2}\int_{0}^{\infty} z^{r}e^{-z^{2}/2}\,dz = 2^{r/2}\pi^{-1/2}\int_{0}^{\infty} v^{(r-1)/2}e^{-v}\,dv$). (b) *Self-contained sub-Gaussian bound for all $r > 0$ and sharp $2 < r < 3$ constant*: normalizing $\sum_{i=1}^{n} b_{i}^{2} = 1$, `Result (Exponential Inequality B.43)` and `Result (Markov's Inequality (standard form) B.36)` give $\mathbb{P}[|\sum_{i=1}^{n} b_{i}\varepsilon_{i}| > t] \le 2\inf_{\lambda > 0} e^{-\lambda t + \lambda^{2}/2} = 2e^{-t^{2}/2}$ ($t > 0$), so `Result (Expectation Equality B.26)` yields $\mathbb{E}|\sum_{i=1}^{n} b_{i}\varepsilon_{i}|^{r} = r\int_{0}^{\infty} t^{r-1}\mathbb{P}[|\sum_{i=1}^{n} b_{i}\varepsilon_{i}| > t]\,dt \le 2r\int_{0}^{\infty} t^{r-1}e^{-t^{2}/2}\,dt = 2^{r/2+1}\Gamma(r/2 + 1) < \infty$ for every $r > 0$ (Boucheron, Lugosi, and Massart (2013, Theorem 2.1)), while on the remaining interval $2 < r < 3$ the sharp Gaussian constant $K_{r} = 2^{r/2}\Gamma((r+1)/2)/\pi^{1/2}$ is established via integral representations of $t \mapsto |t|^{r}$ and $\log$-concavity in Haagerup (1981, Lemma 1.3) and Haagerup (1981, Theorem 1).

**Note.** In the proof, Theorem 5.1.4 refers to part 4 of Theorem 5.1. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 298-304; proof lines 768-834; manuscript p. 984.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Haagerup, Uffe (1981): “The best constants in the Khintchine inequality,” *Studia Mathematica*, 70, 231-283. · [DOI 10.4064/sm-70-3-231-283](https://doi.org/10.4064/sm-70-3-231-283) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (5) Whittle, Peter (1960): “Bounds for the moments of linear and quadratic forms in independent variables,” *Theory of Probability and Its Applications*, 5, 302-305. · [DOI 10.1137/1105028](https://doi.org/10.1137/1105028)

**Note (machine verification):** [Partial Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L2750-L2783). Proved: the inequality for every positive r, with the book's constant except when r lies strictly between 2 and 3, where the constant is larger. Not proved: the book's constant for those r.

---

### Result (Maximal Khintchine Inequality B.46)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Jensen's Inequality B.27), Result (Exponential Inequality B.43)

**Regime.** independent Rademacher random variables varepsilon_1, ..., varepsilon_n; J >= 2; real numbers a_{ji}

**Delivers.** maximal Rademacher expectation bound of order (log J)^{1/2} max_{1 <= j <= J} (sum_{i=1}^n a_{ji}^2)^{1/2}

**Statement.**
**Maximal Khintchine Inequality**. If $\varepsilon_{i}$ are independent Rademacher random variables and $J \geq 2$, then for any real numbers $a_{j i}$,

$$
\mathbb{E}\left[\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} a_{j i} \varepsilon_{i}\right|\right] \leq 2(\log J)^{1 / 2} \max _{1 \leq j \leq J}\left(\sum_{i=1}^{n} a_{i}^{2}\right)^{1 / 2} . \tag{B.46}
$$

**Referenced equations:**

$$
g(\mathbb{E}[X]) \leq \mathbb{E}[g(X)] . \tag{B.27}
$$

$$
\mathbb{E}\left[\exp \left(\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right)\right] \leq \exp \left(\frac{\sum_{i=1}^{n} a_{i}^{2}}{2}\right) . \tag{B.43}
$$

**Proof.**
**Proof of Maximal Khintchine Inequality (B.46)**. Set

$$
C=\max _{1 \leq j \leq J}\left(\frac{\sum_{i=1}^{n} a_{j i}^{2}}{2 \log (2 J)}\right)^{1 / 2} . \tag{B.74}
$$

Since $\exp (x)$ is convex, by Jensen's inequality (B.27),

$$
\begin{aligned}
\exp \left(\mathbb{E}\left[\frac{1}{C} \max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} a_{j i} \varepsilon_{i}\right|\right]\right) & \leq \mathbb{E}\left[\exp \left(\frac{1}{C} \max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} a_{j i} \varepsilon_{i}\right|\right)\right] \\
& =\mathbb{E}\left[\max _{1 \leq j \leq J} \exp \left(\frac{1}{C}\left|\sum_{i=1}^{n} a_{j i} \varepsilon_{i}\right|\right)\right] \\
& \leq J \max _{1 \leq j \leq J} \mathbb{E}\left[\exp \left(\frac{1}{C}\left|\sum_{i=1}^{n} a_{j i} \varepsilon_{i}\right|\right)\right] . \tag{B.75}
\end{aligned}
$$

The second inequality uses $\mathbb{E}\left[\max _{1 \leq j \leq J}\left|Z_{j}\right|\right] \leq \sum_{j=1}^{J} \mathbb{E}\left|Z_{j}\right| \leq J \max _{1 \leq j \leq J} \mathbb{E}\left|Z_{j}\right|$.

For a random variable $Y$ symmetrically distributed about zero,

$$
\begin{aligned}
\mathbb{E}[\exp (|Y|)] & =\mathbb{E}[\exp (Y) \mathbb{1}\{Y>0\}]+\mathbb{E}[\exp (-Y) \mathbb{1}\{Y<0\}] \\
& =2 \mathbb{E}[\exp (Y) \mathbb{1}\{Y>0\}] \\
& \leq 2 \mathbb{E}[\exp (Y)] .
\end{aligned}
$$

Thus (B.75) is bounded by

$$
2 J \max _{1 \leq j \leq J} \mathbb{E}\left[\exp \left(\frac{1}{C} \sum_{i=1}^{n} a_{j i} \varepsilon_{i}\right)\right] \leq 2 J \max _{1 \leq j \leq J} \exp \left(\frac{1}{2 C^{2}} \sum_{i=1}^{n} a_{j i}^{2}\right)=(2 J)^{2} .
$$

The inequality is the Exponential Inequality (B.43). The equality substitutes (B.74) for $C$.

We have shown

$$
\exp \left(\mathbb{E}\left[\frac{1}{C} \max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} a_{j i} \varepsilon_{i}\right|\right]\right) \leq(2 J)^{2} .
$$

Taking logs, multiplying by $C$, and substituting (B.74) we obtain

$$
\mathbb{E}\left[\max _{1 \leq j \leq J}\left|\sum_{i=1}^{n} a_{j i} \varepsilon_{i}\right|\right] \leq(2 \log (2 J))^{1 / 2} \max _{1 \leq j \leq J}\left(\sum_{i=1}^{n} a_{j i}^{2}\right)^{1 / 2} .
$$

Using $2 \leq J$ to make the simplification $(2 \log (2 J))^{1 / 2} \leq 2(\log (J))^{1 / 2}$ we obtain (B.46).

**Note (printed slip).** Display (B.46) prints $a_i^2$ in place of $a_{ji}^2$ on the right-hand side; read $\max_{1 \leq j \leq J}(\sum_{i=1}^n a_{ji}^2)^{1/2}$, as established at the end of the proof.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $J \ge 2$, real numbers $a_{ji} \in \mathbb{R}$ ($1 \le j \le J, 1 \le i \le n$), and mutually independent Rademacher random variables $\varepsilon_{1}, \dots, \varepsilon_{n}$ (reading $a_{ji}^{2}$ on the right-hand side of (B.46), as noted in the printed slip). Two details in the printed proof require care: (i) setting $C := \max_{1 \le j \le J}(\sum_{i=1}^{n} a_{ji}^{2})^{1/2}$, dividing by $C$ in (B.74)–(B.75) requires $C > 0$—if $C = 0$, then $a_{ji} = 0$ for all $j, i$, so both sides of (B.46) equal $0$ directly; (ii) in bounding $\mathbb{E}[\exp(|Y|)]$ for symmetric $Y := \frac{1}{C}\sum_{i=1}^{n} a_{ji}\varepsilon_{i}$, the printed decomposition $\mathbb{E}[e^{Y}\mathbb{1}\{Y > 0\}] + \mathbb{E}[e^{-Y}\mathbb{1}\{Y < 0\}]$ omits the point mass $\{Y = 0\}$, which has *positive* probability for Rademacher sums (e.g., $n = 2, a_{j1} = a_{j2} = 1$ gives $\mathbb{P}[Y = 0] = 1/2$)! Instead, use the everywhere inequality $e^{|y|} \le e^{y} + e^{-y}$ for all $y \in \mathbb{R}$ (including $y = 0$, where $1 \le 2$): by symmetry $-Y \stackrel{d}{=} Y$, $\mathbb{E}[\exp(|Y|)] \le \mathbb{E}[\exp(Y)] + \mathbb{E}[\exp(-Y)] = 2\mathbb{E}[\exp(Y)]$, recovering (B.75) without omission. Note also that optimizing $\lambda > 0$ via $\exp(\lambda \mathbb{E}[\max_{j}|S_{j}|]) \le \sum_{j=1}^{J} \mathbb{E}[e^{\lambda S_{j}} + e^{-\lambda S_{j}}] \le 2J\exp(\lambda^{2}C^{2}/2)$ at $\lambda = (2\log(2J))^{1/2}/C$ yields the sharper constant $(2\log(2J))^{1/2} \le 2(\log J)^{1/2}$ for all $J \ge 2$ since $\log 2 \le \log J$ (Boucheron, Lugosi, and Massart (2013, Theorem 2.5)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 306-310; proof lines 836-884; manuscript p. 984.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L2787-L2932)

---

### Result (Marcinkiewicz-Zygmund Inequality B.47)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Symmetrization Inequality B.44), Result (Khintchine's Inequality B.45)

**Regime.** independent scalar random variables X_1, ..., X_n with E[X_i] = 0; exponent r >= 1

**Delivers.** moment bound E|sum_{i=1}^n X_i|^r <= M_r E|sum_{i=1}^n X_i^2|^{r/2} with M_r = 2^r K_r

**Statement.**
**Marcinkiewicz-Zygmund Inequality**. If $X_{i} \in \mathbb{R}$ are independent and $\mathbb{E}\left[X_{i}\right]=0$, then for any $r \geq 1$,

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq M_{r} \mathbb{E}\left|\sum_{i=1}^{n} X_{i}^{2}\right|^{r / 2} \tag{B.47}
$$

where $M_{r}=2^{r} K_{r}$ with $K_{r}$ from the Khintchine inequality.

**Referenced equations:**

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq 2^{r} \mathbb{E}\left|\sum_{i=1}^{n} X_{i} \varepsilon_{i}\right|^{r} . \tag{B.44}
$$

$$
\mathbb{E}\left|\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right|^{r} \leq K_{r}\left(\sum_{i=1}^{n} a_{i}^{2}\right)^{r / 2}, \tag{B.45}
$$

**Proof.**
**Proof of Marcinkiewicz-Zygmund Inequality (B.47)**. Let $\varepsilon_{i}$ be independent Rademacher random variables. Let $\mathbb{E}_{X}$ and $\mathbb{E}_{\varepsilon}$ denote expectations conditional on $X_{i}$ and $\varepsilon_{i}$, respectively. By the symmetrization inequality (B.44)

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq 2^{r} \mathbb{E}\left|\sum_{i=1}^{n} \varepsilon_{i} X_{i}\right|^{r}=2^{r} \mathbb{E}_{\varepsilon}\left[\mathbb{E}_{X}\left|\sum_{i=1}^{n} \varepsilon_{i} X_{i}\right|^{r}\right] . \tag{B.76}
$$

The expectation $\mathbb{E}_{X}$ treats $X_{i}$ as fixed, so we can apply Khintchine's inequality (B.45). Thus (B.76) is bounded by

$$
2^{r} K_{r} \mathbb{E}_{\varepsilon}\left(\sum_{i=1}^{n} X_{i}^{2}\right)^{r / 2}=2^{r} K_{r} \mathbb{E}\left(\sum_{i=1}^{n} X_{i}^{2}\right)^{r / 2} .
$$

This is (B.47).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $r \ge 1$, and mutually independent Borel-measurable real random variables $X_{1}, \dots, X_{n}$ with $\mathbb{E}|X_{i}| < \infty$ and $\mathbb{E}[X_{i}] = 0$ (in $[0, \infty]$, if $\mathbb{E}(\sum_{i=1}^{n} X_{i}^{2})^{r/2} = \infty$ then (B.47) is trivial, while $\mathbb{E}(\sum_{i=1}^{n} X_{i}^{2})^{r/2} < \infty$ is equivalent to $\mathbb{E}|X_{i}|^{r} < \infty$ for all $i$ since $\max_{i}|X_{i}|^{r} \le (\sum_{i=1}^{n} X_{i}^{2})^{r/2} \le n^{\max(0, r/2-1)}\sum_{i=1}^{n} |X_{i}|^{r}$ by `Result (Loève's cr Inequality B.5)`). In the printed proof, construct mutually independent Rademacher random variables $\varepsilon_{1}, \dots, \varepsilon_{n}$ on a product probability space *jointly independent of $(X_{1}, \dots, X_{n})$* so `Result (Symmetrization Inequality B.44)` applies, and note a notational swap in (B.76): $\mathbb{E}_{X}$ is defined as expectation conditional on $(X_{1}, \dots, X_{n})$ (integrating over $\boldsymbol{\varepsilon}$ with $\boldsymbol{X}$ held fixed), so Tonelli's theorem writes $2^{r}\mathbb{E}|\sum_{i=1}^{n} X_{i}\varepsilon_{i}|^{r} = 2^{r}\mathbb{E}[\mathbb{E}[\,|\sum_{i=1}^{n} X_{i}\varepsilon_{i}|^{r} \mid X_{1}, \dots, X_{n}]] \le 2^{r}K_{r}\mathbb{E}[(\sum_{i=1}^{n} X_{i}^{2})^{r/2}]$ (the outer expectation is over $\boldsymbol{X}$, not $\mathbb{E}_{\varepsilon}$). For $1 < r < \infty$, Burkholder's inequality (Hall and Heyde (1980, Theorem 2.10)) extends (B.47) to a two-sided equivalence $c_{r}\mathbb{E}(\sum_{i=1}^{n} X_{i}^{2})^{r/2} \le \mathbb{E}|\sum_{i=1}^{n} X_{i}|^{r} \le C_{r}\mathbb{E}(\sum_{i=1}^{n} X_{i}^{2})^{r/2}$ for arbitrary martingale difference sequences $(X_{i}, \mathcal{F}_{i})_{i=1}^{n}$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 312-318; proof lines 886-898; manuscript p. 984.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5)

**Note (machine verification):** [Partial Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L3134-L3298). Proved: the inequality, with the constant built as in the book from the Khintchine constant, which is larger than the book's when r lies strictly between 2 and 3. Not proved: the book's constant for those r.

---

### Result (Whittle's Inequalities B.48)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Marcinkiewicz-Zygmund Inequality B.47), Result (Minkowski's Inequality B.34), Result (Khintchine's Inequality B.45), Result (Cauchy-Schwarz Inequality B.32)

**Regime.** mutually independent scalar random variables X_1, ..., X_n with E[X_i] = 0; exponent r >= 2; E|X_i|^r <= B_{1r} < infty for (B.48) and E|X_i|^{2r} <= B_{2r} < infty for (B.49); real weights a_i and real n x n matrix A

**Delivers.** L^r moment bounds for linear forms sum_i a_i X_i and centered quadratic forms X'AX - E[X'AX]

**Statement.**
**Whittle's Inequalities**. (Whittle, 1960) Assume $X_{i} \in \mathbb{R}$ and for some $r \geq 2, \mathbb{E}\left|X_{i}\right|^{r} \leq B_{1 r}<\infty$. There is a constant $C_{1 r}<\infty$ such that for any mutually independent $X_{i}$ with $\mathbb{E}\left[X_{i}\right]=0$, and any real numbers $a_{i}$,

$$
\mathbb{E}\left|\sum_{i=1}^{n} a_{i} X_{i}\right|^{r} \leq C_{1 r}\left|\sum_{i=1}^{n} a_{i}^{2}\right|^{r / 2} . \tag{B.48}
$$

Furthermore, if $\mathbb{E}\left|X_{i}\right|^{2 r} \leq B_{2 r}<\infty$ then there is a constant $C_{2 r}<\infty$ such that for any real $n \times n$ matrix $\boldsymbol{A}$ and setting $X=\left(X_{1}, \ldots, X_{n}\right)^{\prime}$,

$$
\mathbb{E}\left|X^{\prime} \boldsymbol{A} X-\mathbb{E}\left[X^{\prime} \boldsymbol{A} X\right]\right|^{r} \leq C_{2 r} \operatorname{tr}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)^{r / 2} . \tag{B.49}
$$

Our proof shows that we can set $C_{1 r}=M_{r} B_{1 r}$ and $C_{2 r}=4^{r} K_{r} C_{1 r}^{1 / 2} B_{2 r}^{1 / 2}$, where $M_{r}$ and $K_{r}$ are from the Marcinkiewicz-Zygmund and Khinchine inequalities.

**Referenced equations:**

$$
\mathbb{E}\left\|X^{\prime} Y\right\| \leq\left(\mathbb{E}\|X\|^{2}\right)^{1 / 2}\left(\mathbb{E}\|Y\|^{2}\right)^{1 / 2} . \tag{B.32}
$$

$$
\left(\mathbb{E}\|X+Y\|^{p}\right)^{1 / p} \leq\left(\mathbb{E}\|X\|^{p}\right)^{1 / p}+\left(\mathbb{E}\|Y\|^{p}\right)^{1 / p} . \tag{B.34}
$$

$$
\mathbb{E}\left|\sum_{i=1}^{n} a_{i} \varepsilon_{i}\right|^{r} \leq K_{r}\left(\sum_{i=1}^{n} a_{i}^{2}\right)^{r / 2}, \tag{B.45}
$$

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq M_{r} \mathbb{E}\left|\sum_{i=1}^{n} X_{i}^{2}\right|^{r / 2} \tag{B.47}
$$

$$
\begin{aligned}
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} & =\mathbb{E}\left|\mathbb{E}_{Y} \sum_{i=1}^{n}\left(X_{i}-Y_{i}\right)\right|^{r} \\
& \leq \mathbb{E}\left[\mathbb{E}_{Y}\left|\sum_{i=1}^{n}\left(X_{i}-Y_{i}\right)\right|^{r}\right] \\
& =\mathbb{E}\left|\sum_{i=1}^{n} Z_{i}\right|^{r} \tag{B.63}
\end{aligned}
$$

**Proof.**
**Proof of Whittle's Inequality (B.48)**. By the Marcinkiewicz-Zygmund inequality (B.47), Minkowski's inequality (B.34), and $\mathbb{E}\left|X_{i}\right|^{r} \leq B_{1 r}$

$$
\begin{aligned}
\mathbb{E}\left|\sum_{i=1}^{n} a_{i} X_{i}\right|^{r} & \leq M_{r} \mathbb{E}\left|\sum_{i=1}^{n} a_{i}^{2} X_{i}^{2}\right|^{r / 2} \\
& \leq M_{r}\left(\sum_{i=1}^{n} a_{i}^{2}\left(\mathbb{E}\left|X_{i}\right|^{r}\right)^{2 / r}\right)^{r / 2} \\
& \leq B_{1 r} M_{r}\left(\sum_{i=1}^{n} a_{i}^{2}\right)^{r / 2} .
\end{aligned}
$$

which is (B.48) with $C_{1 r}=B_{1 r} M_{r}$ as claimed. ■

**Proof of Whittle's Inequality (B.49)**. As shown in (B.63)

$$
\mathbb{E}\left|X^{\prime} \boldsymbol{A} X-\mathbb{E}\left[X^{\prime} \boldsymbol{A} X\right]\right|^{r} \leq \mathbb{E}\left|X^{\prime} \boldsymbol{A} X-Y^{\prime} \boldsymbol{A} Y\right|^{r} \tag{B.77}
$$

where $Y=\left(Y_{1}, \ldots, Y_{n}\right)^{\prime}$ is an independent copy of $X$. We can write

$$
(X+Y)^{\prime} \boldsymbol{A}(X-Y)=\xi^{\prime}(X-Y)
$$

where $\xi=\boldsymbol{A}(X+Y)$.

Independence implies exchangeability which implies the distribution of $X_{i}-Y_{i}$ conditional on $X_{i}+Y_{i}$ is symmetric about the origin. To see this formally, by exchangeability

$$
\begin{aligned}
\mathbb{P}\left[X_{i}-Y_{i} \leq u \mid X_{i}+Y_{i}=v\right] & =\mathbb{P}\left[Y_{i}-X_{i} \leq u \mid Y_{i}+X_{i}=v\right] \\
& =1-\mathbb{P}\left[Y_{i}-X_{i}>u \mid Y_{i}+X_{i}=v\right] \\
& =1-\mathbb{P}\left[X_{i}-Y_{i}<-u \mid X_{i}+Y_{i}=v\right] \\
& =\mathbb{P}\left[X_{i}-Y_{i} \geq-u \mid X_{i}+Y_{i}=v\right]
\end{aligned}
$$

which is the definition of a symmetric distribution. Thus we can write $X_{i}-Y_{i}=\eta_{i} \varepsilon_{i}$ where $\eta_{i}=\left|X_{i}-Y_{i}\right|$ and $\varepsilon_{i}$ is an independent Rademacher random variable.

Denote the $i^{th}$ element of $\xi$ as $\xi_{i}=\boldsymbol{a}_{i}^{\prime}(X+Y)$ where $\boldsymbol{a}_{i}^{\prime}$ is the $i^{th}$ column of $\boldsymbol{A}$. Then $\xi^{\prime}(X-Y)=\sum_{i=1}^{n} \xi_{i} \eta_{i} \varepsilon_{i}$. Applying Khintchine's inequality (B.45)

$$
\begin{aligned}
\mathbb{E}\left|X^{\prime} \boldsymbol{A} X-Y^{\prime} \boldsymbol{A} Y\right|^{r} & =\mathbb{E}\left|\sum_{i=1}^{n} \xi_{i} \eta_{i} \varepsilon_{i}\right|^{r} \\
& \leq K_{r} \mathbb{E}\left[\left(\sum_{i=1}^{n} \xi_{i}^{2} \eta_{i}^{2}\right)^{r / 2}\right] \\
& \leq K_{r}\left(\sum_{i=1}^{n}\left(\mathbb{E}\left[\left|\xi_{i}\right|^{r}\left|\eta_{i}\right|^{r}\right]\right)^{2 / r}\right)^{r / 2} \\
& \leq K_{r}\left(\sum_{i=1}^{n}\left(\mathbb{E}\left[\xi_{i}^{2 r}\right]\right)^{1 / r}\left(\mathbb{E}\left[\eta_{i}^{2 r}\right]\right)^{1 / r}\right)^{r / 2} . \tag{B.78}
\end{aligned}
$$

The first inequality is Minkowski's (B.34), the second is Cauchy-Schwarz (B.32). Observe that

$$
\mathbb{E}\left[\eta_{i}^{2 r}\right] \leq 2^{2 r} \mathbb{E}\left[X_{i}^{2 r}\right] \leq 2^{2 r} B_{2 r} .
$$

By Whittle's first inequality (B.48)

$$
\mathbb{E}\left[\xi_{i}^{2 r}\right]=\mathbb{E}\left|\sum_{j=1}^{n} a_{j i}\left(X_{j}+Y_{j}\right)\right|^{2 r} \leq 2^{2 r} C_{1 r}\left(\sum_{j=1}^{n} a_{j i}^{2}\right)^{r} .
$$

Hence (B.78) is bounded by

$$
4^{r} K_{r} C_{1 r}^{1 / 2} B_{2 r}^{1 / 2}\left(\sum_{i=1}^{n} \sum_{j=1}^{n} a_{j i}^{2}\right)^{r / 2}=4^{r} K_{r} C_{1 r}^{1 / 2} B_{2 r}^{1 / 2}\left(\operatorname{tr}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)^{r / 2}\right)^{r / 2} .
$$

This is (B.49) with $C_{2 r}=4^{r} K_{r} C_{1 r}^{1 / 2} B_{2 r}^{1 / 2}$.

**Note (printed slip).** In the proof of (B.49), the text sets $\xi = \boldsymbol{A}(X+Y)$ in $(X+Y)^{\prime}\boldsymbol{A}(X-Y) = \xi^{\prime}(X-Y)$ and later calls $\boldsymbol{a}_i^{\prime}$ the $i^{th}$ column of $\boldsymbol{A}$; read $\xi = \boldsymbol{A}^{\prime}(X+Y)$ with $\boldsymbol{a}_i$ denoting the $i^{th}$ column of $\boldsymbol{A}$ (matching $\xi_i = \sum_{j=1}^n a_{ji}(X_j + Y_j)$ below), and note that $X^{\prime}\boldsymbol{A}X - Y^{\prime}\boldsymbol{A}Y = (X+Y)^{\prime}\tilde{\boldsymbol{A}}(X-Y)$ uses the symmetric part $\tilde{\boldsymbol{A}} = (\boldsymbol{A} + \boldsymbol{A}^{\prime})/2$ when $\boldsymbol{A}$ is asymmetric.

**Note (printed slip).** The final display in the proof of (B.49) duplicates the exponent $r/2$, printing $(\operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A})^{r/2})^{r/2}$; read $(\operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}))^{r/2}$.

**Note (addendum).** The stated formula $C_{2r} = 4^r K_r C_{1r}^{1/2} B_{2r}^{1/2}$ has the wrong scaling in $X$: rescaling $X \mapsto \sigma X$ multiplies the left-hand side of (B.49) by $\sigma^{2r}$, whereas $C_{1r}^{1/2} B_{2r}^{1/2} = (M_r B_{1r})^{1/2} B_{2r}^{1/2}$ scales as $\sigma^{3r/2}$ and fails for large $\sigma$. In the proof of (B.49), applying (B.48) to the $2r$-th moment $\mathbb{E}[\xi_i^{2r}]$ requires $C_{1,2r} = M_{2r} B_{2r}$ rather than $C_{1r}$, yielding $C_{2r} = 4^r K_r C_{1,2r}^{1/2} B_{2r}^{1/2} = 4^r K_r M_{2r}^{1/2} B_{2r}$.

**Note (addendum).** Mathematical completion (hypotheses, $r \ge 2$ necessity, atom-free symmetrization in (B.49), and Hanson–Wright context): Complementing the printed slips and the addendum correcting $C_{2r}$ to $4^{r}K_{r}M_{2r}^{1/2}B_{2r}$ (cf. Whittle (1960, Theorem 2)): (1) *Hypotheses for both (B.48) and (B.49)*: $X_{1}, \dots, X_{n}$ must be *mutually independent* with $\mathbb{E}[X_{i}] = 0$ in *both* (B.48) and (B.49). Dropping $\mathbb{E}[X_{i}] = 0$ in (B.49) falsifies the bound as $n$ grows: for $X_{i} = 1 + Z_{i}$ with $Z_{i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $r = 2$, and $\boldsymbol{A} = n^{-1}\mathbf{1}_{n}\mathbf{1}_{n}^{\prime}$, $\operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = 1$ yet $X^{\prime}\boldsymbol{AX} - \mathbb{E}[X^{\prime}\boldsymbol{AX}] = 2\sum_{i=1}^{n} Z_{i} + (n^{-1}(\sum_{i=1}^{n} Z_{i})^{2} - 1)$ has second moment $4n + 2 \to \infty$ (in the proof, step $\mathbb{E}[\xi_{i}^{2r}] \le 2^{2r}C_{1,2r}(\sum_{j=1}^{n} a_{ji}^{2})^{r}$ applies (B.48) to $X_{j} + Y_{j}$, requiring $\mathbb{E}[X_{j} + Y_{j}] = 0$). (2) *Sharpness of $r \ge 2$*: the proof of (B.48) applies `Result (Minkowski's Inequality B.34)` in $L^{r/2}$ to $\sum_{i=1}^{n} a_{i}^{2}X_{i}^{2}$, which requires $r/2 \ge 1 \iff r \ge 2$; for $1 \le r < 2$, taking $a_{i} = n^{-1/2}$ and independent symmetric $X_{i}$ with $\mathbb{P}[X_{i} = \pm n^{1/r}] = (2n)^{-1}$ and $\mathbb{P}[X_{i} = 0] = 1 - n^{-1}$ gives $\mathbb{E}|X_{i}|^{r} = 1$ and $(\sum_{i=1}^{n} a_{i}^{2})^{r/2} = 1$, yet on the event where exactly one $X_{i} \ne 0$ (probability $(1 - n^{-1})^{n-1} \to e^{-1}$) we have $|\sum_{i=1}^{n} a_{i}X_{i}|^{r} = n^{1 - r/2} \to \infty$. (3) *Rigorous conditional Rademacher symmetrization in (B.49)*: the printed proof conditions on the zero-probability event $\{X_{i} + Y_{i} = v\}$ and ignores atoms $\{X_{i} = Y_{i}\}$ when defining $\varepsilon_{i}$ via $X_{i} - Y_{i} = |X_{i} - Y_{i}|\varepsilon_{i}$. Instead, set $\tilde{\boldsymbol{A}} := (\boldsymbol{A} + \boldsymbol{A}^{\prime})/2$ so $X^{\prime}\boldsymbol{AX} - Y^{\prime}\boldsymbol{AY} = X^{\prime}\tilde{\boldsymbol{A}}X - Y^{\prime}\tilde{\boldsymbol{A}}Y = (X + Y)^{\prime}\tilde{\boldsymbol{A}}(X - Y) = \tilde{\boldsymbol{\xi}}^{\prime}(X - Y)$ where $\tilde{\boldsymbol{\xi}} := \tilde{\boldsymbol{A}}(X + Y)$ depends *only* on $X + Y$, and introduce i.i.d. Rademacher variables $\tilde{\varepsilon}_{1}, \dots, \tilde{\varepsilon}_{n}$ independent of $(X, Y)$ on an enlarged space; because $(X_{i}, Y_{i})_{i=1}^{n}$ are mutually independent exchangeable pairs ($(X_{i}, Y_{i}) \stackrel{d}{=} (Y_{i}, X_{i})$), $((X_{i} + Y_{i}, X_{i} - Y_{i}))_{i=1}^{n} \stackrel{d}{=} ((X_{i} + Y_{i}, \tilde{\varepsilon}_{i}(X_{i} - Y_{i})))_{i=1}^{n}$ holds for *all* distributions (discrete or continuous), so $\tilde{\boldsymbol{\xi}}^{\prime}(X - Y) \stackrel{d}{=} \sum_{i=1}^{n} \tilde{\xi}_{i}(X_{i} - Y_{i})\tilde{\varepsilon}_{i}$ with $(\tilde{\varepsilon}_{1}, \dots, \tilde{\varepsilon}_{n}) \mathrel{\perp\!\!\!\perp} (\tilde{\boldsymbol{\xi}}, X - Y)$. Conditioning on $(X, Y)$ and applying `Result (Khintchine's Inequality B.45)` then rigorously yields (B.78) with $\tilde{\boldsymbol{A}}$, and `Result (Schwarz Inequality B.12)` gives $\operatorname{tr}(\tilde{\boldsymbol{A}}^{\prime}\tilde{\boldsymbol{A}}) = \frac{1}{2}\operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}) + \frac{1}{2}\operatorname{tr}(\boldsymbol{A}^{2}) \le \operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A})$ (see also Boucheron, Lugosi, and Massart (2013, Example 2.12) for sub-Gaussian Hanson–Wright tail bounds).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 320-332; proof lines 900-910, 912-968; manuscript p. 984.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Whittle, Peter (1960): “Bounds for the moments of linear and quadratic forms in independent variables,” *Theory of Probability and Its Applications*, 5, 302-305. · [DOI 10.1137/1105028](https://doi.org/10.1137/1105028)

**Note (machine verification):** [Partial Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4128-L4149). Proved: both inequalities, with constants built from the Khintchine constant, which is larger than the book's when r lies strictly between 2 and 3. Not proved: the book's constants for those r.

---

### Result (Rosenthal's Inequality B.50)

**Depends on:** Result (Lyapunov's Inequality B.35), Result (Marcinkiewicz-Zygmund Inequality B.47), Result (Loève's cr Inequality B.5), Result (Jensen's Inequality B.27), Result (Hölder's Inequality B.31), Result (Hölder's Inequality B.11), Result (Geometric Mean Inequality B.4)

**Regime.** independent scalar random variables X_1, ..., X_n with E[X_i] = 0; exponent r > 0

**Delivers.** Rosenthal moment bound E|sum_{i=1}^n X_i|^r <= R_r { (sum_{i=1}^n E[X_i^2])^{r/2} + sum_{i=1}^n E|X_i|^r }

**Statement.**
**Rosenthal's Inequality**. For any $r>0$ there is a constant $R_{r}<\infty$ such that if $X_{i} \in \mathbb{R}$ are independent and $\mathbb{E}\left[X_{i}\right]=0$,

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq R_{r}\left\{\left(\sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\right]\right)^{r / 2}+\sum_{i=1}^{n} \mathbb{E}\left|X_{i}\right|^{r}\right\} . \tag{B.50}
$$

Our proof establishes that (B.50) holds with $R_{r}=2^{r(r-2) / 8} M_{r}$ where $M_{r}$ is from the Marcinkiewicz-Zygmund inequality.

**Referenced equations:**

$$
x_{1}^{a_{1}} x_{2}^{a_{2}} \cdots x_{m}^{a_{m}} \leq \sum_{j=1}^{m} a_{j} x_{j} . \tag{B.4}
$$

$$
|a+b|^{r} \leq C_{r}\left(|a|^{r}+|b|^{r}\right) \tag{B.7}
$$

$$
\left|\boldsymbol{a}^{\prime} \boldsymbol{b}\right| \leq\|\boldsymbol{a}\|_{p}\|\boldsymbol{b}\|_{q} . \tag{B.11}
$$

$$
g(\mathbb{E}[X]) \leq \mathbb{E}[g(X)] . \tag{B.27}
$$

$$
\mathbb{E}\left\|X^{\prime} Y\right\| \leq\left(\mathbb{E}\|X\|^{p}\right)^{1 / p}\left(\mathbb{E}\|Y\|^{q}\right)^{1 / q} . \tag{B.31}
$$

$$
\left(\mathbb{E}\|X\|^{r}\right)^{1 / r} \leq\left(\mathbb{E}\|X\|^{p}\right)^{1 / p} . \tag{B.35}
$$

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq M_{r} \mathbb{E}\left|\sum_{i=1}^{n} X_{i}^{2}\right|^{r / 2} \tag{B.47}
$$

**Proof.**
**Proof of Rosenthal's Inequality (B.50)**. Define $\mu_{s}=\sum_{i=1}^{n} \mathbb{E}\left|X_{i}\right|^{s}$ for any $s>0$.

Take $0<r \leq 2$. By Lyapunov's inequality (B.35)

$$
\left(\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r}\right)^{1 / r} \leq\left(\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{2}\right)^{1 / 2}=\mu_{2}^{1 / 2} .
$$

Raising to the power $r$ implies (B.50). For the remainder assume $r>2$.

By the Marcinkiewicz-Zygmund inequality (B.47)

$$
\mathbb{E}\left|\sum_{i=1}^{n} X_{i}\right|^{r} \leq M_{r} \mathbb{E}\left|S_{n}\right|^{r / 2} \tag{B.79}
$$

where $S_{n}=\sum_{i=1}^{n} X_{i}^{2}$. For any $i$, using the $c_{r}$ inequality (B.7)

$$
\left|S_{n}\right|^{r / 2-1}=\left|X_{i}+\sum_{j \neq i} X_{j}\right|^{r / 2-1} \leq c_{r / 2-1}\left(\left|X_{i}\right|^{r / 2}+\left|\sum_{j \neq i} X_{j}\right|^{r / 2-1}\right) .
$$

Thus

$$
\begin{aligned}
\mathbb{E}\left|S_{n}\right|^{r / 2} & =\mathbb{E}\left[S_{n}\left|S_{n}\right|^{r / 2-1}\right] \\
& =\sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\left|S_{n}\right|^{r-2}\right] \\
& \leq c_{r / 2-1} \sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\left(\left|X_{i}\right|^{r / 2}+\left|\sum_{j \neq i} X_{j}\right|^{r / 2-1}\right)\right] \\
& \leq c_{r / 2-1}\left(\sum_{i=1}^{n} \mathbb{E}\left|X_{i}\right|^{r}+\sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\left|\sum_{j \neq i} X_{j}^{2}\right|^{r / 2-1}\right]\right) \\
& =c_{r / 2-1}\left(\mu_{r}+\sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\right] \mathbb{E}\left|\sum_{j \neq i} X_{j}^{2}\right|^{r / 2-1}\right) \\
& \leq c_{r / 2-1}\left(\mu_{r}+\mu_{2} \mathbb{E}\left|S_{n}\right|^{r / 2-1}\right) . \tag{B.80}
\end{aligned}
$$

The second-to-last line holds because $X_{i}^{2}$ is independent of $\sum_{j \neq i} X_{j}^{2}$. The final inequality holds because $\sum_{j \neq i} X_{j}^{2} \leq S_{n}$ and $\sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\right]=\mu_{2}$.

Suppose $2 \leq r \leq 4$. Then $r / 2-1 \leq 1$. By Jensen's inequality (B.27), $\mathbb{E}\left|S_{n}\right|^{r / 2-1} \leq\left(\mathbb{E}\left|S_{n}\right|\right)^{r / 2-1}=\mu_{2}^{r / 2-1}$. Also, $c_{r / 2-1}=1$. Together, we can bound (B.80) by $\sum_{i=1}^{n} \mathbb{E}\left|X_{i}\right|^{r}+\mu_{2}^{r / 2}$. This implies

$$
\mathbb{E}\left|S_{n}\right|^{r / 2} \leq \sum_{i=1}^{n} \mathbb{E}\left|X_{i}\right|^{r}+\mu_{2}^{r / 2} . \tag{B.81}
$$

We now establish

$$
\mathbb{E}\left|S_{n}\right|^{s / 2} \leq 2^{s(s-2) / 8}\left(\mu_{s}+\mu_{2}^{s / 2}\right) \tag{B.82}
$$

for all $s \geq 2$ by a recursive argument. (B.81) shows that (B.82) holds for $2 \leq s \leq 4$. We now show that (B.82) for $s=r-2$ implies (B.82) for $s=r$. Take $r>4$. Using (B.80), $c_{r / 2-1}=2^{r / 2-2}$ and (B.82)

$$
\begin{aligned}
\mathbb{E}\left|S_{n}\right|^{r / 2} & \leq 2^{r / 2-2}\left(\mu_{r}+\mu_{2} \mathbb{E}\left|S_{n}\right|^{r / 2-1}\right) \\
& \leq 2^{r / 2-2}\left(\mu_{r}+\mu_{2} 2^{(r-2)(r-4) / 8}\left(\mu_{r-2}+\mu_{2}^{(r-2) / 2}\right)\right) \\
& \leq 2^{r / 2-2} 2^{(r-2)(r-4) / 8}\left(\mu_{r}+\mu_{2} \mu_{r-2}+\mu_{2}^{r / 2}\right) \\
& =2^{r(r-2) / 8-1}\left(\mu_{r}+\mu_{2} \mu_{r-2}+\mu_{2}^{r / 2}\right) .
\end{aligned}
$$

Using Hölder's inequality (B.31), Hölder's inequality for vectors (B.11), and the geometric mean inequality (B.4)

$$
\begin{aligned}
\mu_{2} \mu_{r-2} & \leq \mu_{2} \sum_{i=1}^{n}\left(\mathbb{E}\left[X_{i}^{2}\right]\right)^{2 /(r-2)}\left(\mathbb{E}\left|X_{i}\right|^{r}\right)^{(r-4) /(r-2)} \\
& \leq \mu_{2}\left(\sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\right]\right)^{2 /(r-2)}\left(\sum_{i=1}^{n} \mathbb{E}\left|X_{i}\right|^{r}\right)^{(r-4) /(r-2)} \\
& =\mu_{2}^{r /(r-2)} \mu_{r}^{(r-4) /(r-2)} \\
& \leq \frac{2}{r-2} \mu_{2}^{r / 2}+\frac{r-4}{r-2} \mu_{r} \\
& \leq \mu_{2}^{r / 2}+\mu_{r} .
\end{aligned}
$$

Together,

$$
\mathbb{E}\left|S_{n}\right|^{r / 2} \leq 2^{r(r-2) / 8}\left(\mu_{r}+\mu_{2}^{r / 2}\right)
$$

which is (B.82) for $s=r$. This shows that (B.82) holds for all $s \geq 2$.

(B.79) and (B.82) imply (B.50) for $r>2$.

**Note (printed slip).** In the proof, the unnumbered expansion of $|S_n|^{r/2-1}$ writes $|X_i + \sum_{j \neq i} X_j|^{r/2-1}$ for $|X_i^2 + \sum_{j \neq i} X_j^2|^{r/2-1}$ and bounds it by $c_{r/2-1}(|X_i|^{r/2} + |\sum_{j \neq i} X_j|^{r/2-1})$ instead of $C_{r/2-1}(|X_i|^{r-2} + |\sum_{j \neq i} X_j^2|^{r/2-1})$ (using lowercase $c_{r/2-1}$ for $C_{r/2-1}$ of (B.7)); in display (B.80), the second line prints exponent $r-2$ in place of $r/2-1$ on $|S_n|$, and the third line carries over $|X_i|^{r/2}$ and $|\sum_{j \neq i} X_j|^{r/2-1}$ in place of $|X_i|^{r-2}$ and $|\sum_{j \neq i} X_j^2|^{r/2-1}$ before simplifying to $|X_i|^r$ and $|\sum_{j \neq i} X_j^2|^{r/2-1}$ in the fourth line.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $r > 0$, and mutually independent Borel-measurable real random variables $X_{1}, \dots, X_{n}$ with $\mathbb{E}|X_{i}| < \infty$, $\mathbb{E}[X_{i}] = 0$, and $\mathbb{E}|X_{i}|^{r} < \infty$ for all $i = 1, \dots, n$ (when $0 < r \le 2$ and $\mu_{2} := \sum_{i=1}^{n} \mathbb{E}[X_{i}^{2}] = \infty$, (B.50) holds trivially with $+\infty$ on the right, whereas `Result (Bahr-Esseen Inequality B.42)` yields the finite bound $2\mu_{r}$ without second moments; when $\mu_{2} < \infty$ and $0 < r \le 2$, `Result (Lyapunov's Inequality B.35)` gives $\mathbb{E}|\sum_{i=1}^{n} X_{i}|^{r} \le \mu_{2}^{r/2}$ with constant $1 < 2^{r(r+6)/8} = 2^{r(r-2)/8}M_{r}$, where $M_{r} := 2^{r}K_{r}$ extends `Result (Marcinkiewicz-Zygmund Inequality B.47)` algebraically to $0 < r < 1$). For $r > 2$, $\mathbb{E}|X_{i}|^{r} < \infty$ guarantees $\mathbb{E}[S_{n}^{r/2}] \le n^{r/2-1}\mu_{r} < \infty$ ($S_{n} = \sum_{i=1}^{n} X_{i}^{2}$) and $\mu_{s} < \infty$ for all $0 < s \le r$ before recursion, and in the $r > 4$ interpolation step $|X_{i}|^{r-2} = |X_{i}|^{\frac{4}{r-2}}|X_{i}|^{\frac{r(r-4)}{r-2}}$, `Result (Hölder's Inequality B.31)` and `Result (Hölder's Inequality B.11)` apply with conjugate exponents $p = \frac{r-2}{2} > 1$ and $q = \frac{r-2}{r-4} > 1$ ($\frac{1}{p} + \frac{1}{q} = 1$), followed by `Result (Geometric Mean Inequality B.4)` on $(\mu_{2}^{r/2})^{\frac{2}{r-2}}\mu_{r}^{\frac{r-4}{r-2}} \le \frac{2}{r-2}\mu_{2}^{r/2} + \frac{r-4}{r-2}\mu_{r}$. For a martingale difference sequence $(X_{i}, \mathcal{F}_{i})_{i=1}^{n}$ with $2 \le r < \infty$, Burkholder's / Rosenthal's martingale inequality (Hall and Heyde (1980, Theorem 2.12)) replaces $\mu_{2}^{r/2}$ by $\mathbb{E}[(\sum_{i=1}^{n} \mathbb{E}[X_{i}^{2} \mid \mathcal{F}_{i-1}])^{r/2}]$.

**Note.** For a generalization of Rosenthal's inequality to the matrix case, the text refers to B. E. Hansen (2015). Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 334-340; proof lines 970-1050; manuscript p. 984.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) Hansen, Bruce E. (2015): “The integrated mean squared error of series regression and a Rosenthal Hilbert-space inequality,” *Econometric Theory*, 31, 337-361. · [DOI 10.1017/s0266466614000322](https://doi.org/10.1017/s0266466614000322)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4153-L4693)

---

### Result (Kolmogorov's Inequality B.51)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.13

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; E[X_i^2] < infty; threshold epsilon > 0

**Delivers.** maximal partial-sum tail bound P[max_{1 <= j <= n} |sum_{i=1}^j X_i| > epsilon] <= epsilon^{-2} sum_{i=1}^n E[X_i^2]

**Statement.**
**Kolmogorov's Inequality**. If $X_{i}$ are independent, $\mathbb{E}\left[X_{i}\right]=0$, and $\mathbb{E}\left[X_{i}^{2}\right]<\infty$, then for any $\epsilon>0$

$$
\mathbb{P}\left[\max _{1 \leq j \leq n}\left|\sum_{i=1}^{j} X_{i}\right|>\epsilon\right] \leq \epsilon^{-2} \sum_{i=1}^{n} \mathbb{E}\left[X_{i}^{2}\right] . \tag{B.51}
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.13."

**Note (addendum).** Mathematical completion (omitted proof of Kolmogorov's maximal inequality): Assume $n \ge 1$, $\epsilon > 0$, and $X_{1}, \dots, X_{n}$ are *mutually* independent Borel-measurable real random variables with $\mathbb{E}[X_{i}^{2}] < \infty$ (hence $\mathbb{E}|X_{i}| < \infty$) and $\mathbb{E}[X_{i}] = 0$, and set $S_{0} := 0$ and $S_{j} := \sum_{i=1}^{j} X_{i}$ ($1 \le j \le n$; cf. `hansen_2022_probabilitystatistics :: Theorem 7.13`, Hall and Heyde (1980, Theorem 2.1), and Davidson (1994, Theorem 15.14)). Neither mean zero nor mutual independence can be dropped: for the independent but uncentred constants $X_{1} = X_{2} \equiv 1$ and $\epsilon = 3/2$, $\mathbb{P}[\max_{j \le 2}|S_{j}| > 3/2] = 1 > 8/9 = \epsilon^{-2}(1 + 1)$, and the centred but dependent choice $X_{1} = X_{2} := \eta$ for a single Rademacher variable $\eta$ gives the same numbers, since $|S_{2}| = 2 > 3/2$ surely. *Proof*: Partition the maximal event $A := \{\max_{1 \le j \le n} |S_{j}| > \epsilon\}$ by first passage time $\tau := \min\{j \in \{1, \dots, n\} : |S_{j}| > \epsilon\}$ into pairwise disjoint measurable events $A_{j} := \{|S_{j}| > \epsilon\} \cap \bigcap_{k=1}^{j-1} \{|S_{k}| \le \epsilon\} \in \sigma(X_{1}, \dots, X_{j})$ ($1 \le j \le n$), so $A = \bigsqcup_{j=1}^{n} A_{j}$. For each $j = 1, \dots, n$, write $S_{n} = S_{j} + (S_{n} - S_{j})$ ($S_{n} - S_{n} := 0$); expanding $S_{n}^{2}\mathbb{1}_{A_{j}}$ gives $\mathbb{E}[S_{n}^{2}\mathbb{1}_{A_{j}}] = \mathbb{E}[S_{j}^{2}\mathbb{1}_{A_{j}}] + 2\mathbb{E}[S_{j}\mathbb{1}_{A_{j}}(S_{n} - S_{j})] + \mathbb{E}[(S_{n} - S_{j})^{2}\mathbb{1}_{A_{j}}]$. Because $S_{j}\mathbb{1}_{A_{j}}$ is $\sigma(X_{1}, \dots, X_{j})$-measurable and $S_{n} - S_{j} = \sum_{i=j+1}^{n} X_{i}$ is $\sigma(X_{j+1}, \dots, X_{n})$-measurable, mutual independence (`hansen_2022_probabilitystatistics :: Theorem 4.5`) and $\mathbb{E}|S_{j}\mathbb{1}_{A_{j}}| \le \mathbb{E}|S_{j}| < \infty$ yield $\mathbb{E}[S_{j}\mathbb{1}_{A_{j}}(S_{n} - S_{j})] = \mathbb{E}[S_{j}\mathbb{1}_{A_{j}}]\mathbb{E}[S_{n} - S_{j}] = 0$. Since $(S_{n} - S_{j})^{2}\mathbb{1}_{A_{j}} \ge 0$ and $S_{j}^{2} > \epsilon^{2}$ on $A_{j}$, we obtain $\mathbb{E}[S_{n}^{2}\mathbb{1}_{A_{j}}] \ge \mathbb{E}[S_{j}^{2}\mathbb{1}_{A_{j}}] \ge \epsilon^{2}\mathbb{P}[A_{j}]$. Summing over $j = 1, \dots, n$ and using $\sum_{j=1}^{n} \mathbb{1}_{A_{j}} = \mathbb{1}_{A} \le 1$ plus orthogonality $\mathbb{E}[X_{i}X_{k}] = 0$ ($i \ne k$) gives $\epsilon^{2}\mathbb{P}[A] = \sum_{j=1}^{n} \epsilon^{2}\mathbb{P}[A_{j}] \le \sum_{j=1}^{n} \mathbb{E}[S_{n}^{2}\mathbb{1}_{A_{j}}] = \mathbb{E}[S_{n}^{2}\mathbb{1}_{A}] \le \mathbb{E}[S_{n}^{2}] = \sum_{i=1}^{n} \mathbb{E}[X_{i}^{2}]$, dividing by $\epsilon^{2} > 0$ to establish (B.51). More generally, Doob's submartingale maximal inequality (Hall and Heyde (1980, Theorem 2.1); Davidson (1994, Theorem 15.14)) yields $\epsilon^{p}\mathbb{P}[\max_{1 \le j \le n} |S_{j}| > \epsilon] \le \mathbb{E}|S_{n}|^{p}$ for any martingale $(S_{j}, \mathcal{F}_{j})_{j=1}^{n}$ and $p \ge 1$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 344-348; manuscript p. 985.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4697-L4711). Also: [`result_kolmogorov_s_inequality_b_indep_extend`](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4713-L4779), [`result_kolmogorov_s_inequality_b_fin`](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4781-L4842)

---

### Result (Billingsley's Inequality B.52)

**Depends on:** Result (Chebyshev's Inequality B.38)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; partial sums S_i = sum_{j=1}^i X_j; sigma_n^2 = var[S_n]; threshold lambda > 2 sqrt(2)

**Delivers.** Lévy-Ottaviani-Billingsley maximal tail inequality P[max_{1 <= i <= n} |S_i| > sigma_n lambda] <= 2 P[|S_n| > sigma_n lambda / 2]

**Statement.**
**Billingsley's Inequality**. If $X_{i}$ are independent, $\mathbb{E}\left[X_{i}\right]=0, S_{i}=\sum_{j=1}^{i} X_{j}$, and $\sigma_{n}^{2}=\operatorname{var}\left[S_{n}\right]$, then for any $\lambda>2 \sqrt{2}$,

$$
\mathbb{P}\left[\max _{1 \leq i \leq n}\left|S_{i}\right|>\sigma_{n} \lambda\right] \leq 2 \mathbb{P}\left[\left|S_{n}\right|>\frac{\sigma_{n} \lambda}{2}\right] . \tag{B.52}
$$

Billingsley (1968, Lemma 10.7).

**Referenced equations:**

$$
\mathbb{P}[|X-\mathbb{E}[X]|>\epsilon] \leq \epsilon^{-2} \operatorname{var}[X] . \tag{B.38}
$$

**Proof.**
**Proof of Billingsley's Inequality (B.52)**. Without loss of generality assume $\sigma_{n}^{2}=1$. Define the events

$$
A_{i}=\left\{\left|S_{i}\right|>\lambda, \max _{j<i}\left|S_{j}\right| \leq \lambda\right\} .
$$

These events are disjoint. Their union is

$$
A=\bigcup_{i=1}^{n} A_{i}=\left\{\max _{i \leq n}\left|S_{i}\right|>\lambda\right\} .
$$

Then

$$
\mathbb{P}[A]=\mathbb{P}\left[\bigcup_{i=1}^{n} A_{i}\right] \leq \mathbb{P}\left[\left|S_{n}\right|>\frac{\lambda}{2}\right]+\mathbb{P}\left[\left\{\bigcup_{i=1}^{n} A_{i}\right\} \cap\left\{\left|S_{n}\right| \leq \frac{\lambda}{2}\right\}\right] .
$$

Since the $A_{i}$ are disjoint the second term on the right equals

$$
\sum_{i=1}^{n} \mathbb{P}\left[A_{i} \cap\left\{\left|S_{n}\right| \leq \frac{\lambda}{2}\right\}\right] \leq \sum_{i=1}^{n} \mathbb{P}\left[A_{i} \cap\left\{\left|S_{n}-S_{i}\right|>\frac{\lambda}{2}\right\}\right],
$$

the inequality because the events $\left\{\left|S_{i}\right|>\lambda\right\}$ and $\left\{\left|S_{n}\right| \leq \frac{\lambda}{2}\right\}$ imply $\left\{\left|S_{n}-S_{i}\right|>\frac{\lambda}{2}\right\}$. The events $A_{i}$ and $\left\{\left|S_{n}-S_{i}\right|>\frac{\lambda}{2}\right\}$ independent (because $X_{i}$ are independent) so final term equals

$$
\sum_{i=1}^{n} \mathbb{P}\left[A_{i}\right] \mathbb{P}\left[\left|S_{n}-S_{i}\right|>\frac{\lambda}{2}\right] \leq \sum_{i=1}^{n} \mathbb{P}\left[A_{i}\right] \frac{4}{\lambda^{2}} \operatorname{var}\left[S_{n}-S_{i}\right] \leq \sum_{i=1}^{n} \mathbb{P}\left[A_{i}\right] \frac{4}{\lambda^{2}} \leq \frac{\mathbb{P}[A]}{2} .
$$

The first inequality is Chebyshev's, the second is $\operatorname{var}\left[S_{n}-S_{i}\right] \leq \sigma_{n}^{2}=1$, the final is $4 / \lambda^{2}<1 / 2$ when $\lambda > 2 \sqrt{2}$. We have shown that $\mathbb{P}[A] \leq \mathbb{P}\left[\left|S_{n}\right|>\lambda / 2\right]+\mathbb{P}[A] / 2$, which upon rearrangement is (B.52).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $\lambda > 2\sqrt{2}$, and $X_{1}, \dots, X_{n}$ are *mutually* independent Borel-measurable real random variables with $\mathbb{E}[X_{i}^{2}] < \infty$ and $\mathbb{E}[X_{i}] = 0$ for all $i = 1, \dots, n$ (so $\sigma_{n}^{2} = \sum_{i=1}^{n} \operatorname{var}[X_{i}] = \mathbb{E}[S_{n}^{2}] < \infty$; cf. Billingsley (1995, Theorem 22.5) and Etemadi's moment-free counterpart $\mathbb{P}[\max_{i \le n}|S_{i}| \ge 3\alpha] \le 3\max_{i \le n}\mathbb{P}[|S_{i}| \ge \alpha]$ in Billingsley (1999, Theorem M19)). In the printed proof, normalizing to $\sigma_{n}^{2} = 1$ via $X_{i}/\sigma_{n}$ requires $\sigma_{n} > 0$: if $\sigma_{n} = 0$, then $\operatorname{var}[X_{i}] = 0$ and $\mathbb{E}[X_{i}] = 0$ imply $X_{i} = 0$ $\mathbb{P}$-a.s. for every $i$, so $S_{i} = 0$ $\mathbb{P}$-a.s. and for $\lambda > 2\sqrt{2} > 0$ both sides of (B.52) read $\mathbb{P}[0 > 0] = 0$, holding trivially. When $\sigma_{n} = 1$: on $A_{i} \cap \{|S_{n}| \le \lambda/2\}$ we have $|S_{i}| > \lambda$ and $|S_{n}| \le \lambda/2$, so the reverse triangle inequality gives $|S_{n} - S_{i}| \ge |S_{i}| - |S_{n}| > \lambda - \lambda/2 = \lambda/2$; mutual independence ensures $A_{i} \in \sigma(X_{1}, \dots, X_{i}) \mathrel{\perp\!\!\!\perp} \sigma(X_{i+1}, \dots, X_{n}) \ni \{|S_{n} - S_{i}| > \lambda/2\}$ (trivial at $i = n$ where $\mathbb{P}[|0| > \lambda/2] = 0$); and rearranging $\mathbb{P}[A] \le \mathbb{P}[|S_{n}| > \lambda/2] + (4/\lambda^{2})\mathbb{P}[A]$ actually holds for all $\lambda > 2$ with factor $(1 - 4/\lambda^{2})^{-1}$, which is $< 2$ when $\lambda > 2\sqrt{2}$ ($4/\lambda^{2} < 1/2$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 350-356; proof lines 1054-1084; manuscript p. 985.

**Note (references).** (1) Billingsley, Patrick (1968): *Convergence of Probability Measures*, Wiley. · [ISBN 0-471-07242-7](https://openlibrary.org/books/OL5615634M) (2) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (3) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L5165-L5211). Also: [`result_billingsley_s_inequality_b_fin`](../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L5213-L5286)
