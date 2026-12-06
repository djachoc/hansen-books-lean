[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.4 p-norm monotonicity)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (Norm Monotonicity B.8)

**Regime.** Deterministic; real vector and p >= 1.

**Delivers.** Monotone ordering of 1-norm, 2-norm, and sup-norm.

**Statement.**
The p-norms for $p \geq 1$ satisfy norm monotonicity. In particular

$$
    \Vert a\Vert _ {1} \geq\Vert a\Vert _ {2} \geq\Vert a\Vert _ {\infty} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $\ell _ {p}$ monotonicity): Assume $k \ge 1$ and $a \in ℝ^{k}$; more generally, $\Vert a\Vert _ {\infty} \le \Vert a\Vert _ {s} \le \Vert a\Vert _ {t}$ for all $0 \lt t \le s \lt \infty$ (`Result (Norm Monotonicity B.8)`; `hansen_2022_probabilitystatistics :: Theorem 2.15`). If $a = 0$, all norms vanish. If $a \ne 0$, first observe $\Vert a\Vert _ {\infty} = \max _ {1 \le j \le k} \vert a _ {j}\vert = (\max _ {1 \le j \le k} \vert a _ {j}\vert^{s})^{1/s} \le (\sum _ {j=1}^{k} \vert a _ {j}\vert^{s})^{1/s} = \Vert a\Vert _ {s}$ (with $\lim _ {s \to \infty} \Vert a\Vert _ {s} = \Vert a\Vert _ {\infty}$ since $\Vert a\Vert _ {\infty} \le \Vert a\Vert _ {s} \le k^{1/s}\Vert a\Vert _ {\infty}$). Next, for $0 \lt t \le s \lt \infty$, set $u _ {j} := \vert a _ {j}\vert/\Vert a\Vert _ {t} \in [0, 1]$ so $\sum _ {j=1}^{k} u _ {j}^{t} = 1$; because $s - t \ge 0$ and $0 \le u _ {j} \le 1$, we have $u _ {j}^{s} = u _ {j}^{t}u _ {j}^{s-t} \le u _ {j}^{t}$ for each $j$, hence $\sum _ {j=1}^{k} (\vert a _ {j}\vert/\Vert a\Vert _ {t})^{s} \le \sum _ {j=1}^{k} u _ {j}^{t} = 1$, and raising both sides to the power $1/s \gt 0$ yields $\Vert a\Vert _ {s} \le \Vert a\Vert _ {t}$. Specializing to $t = 1, s = 2$ gives $\Vert a\Vert _ {1} \ge \Vert a\Vert _ {2} \ge \Vert a\Vert _ {\infty}$, with equality iff $a$ has at most one nonzero entry (and dimension-dependent reverse bounds $\Vert a\Vert _ {1} \le \sqrt{k}\thinspace\Vert a\Vert _ {2} \le k\Vert a\Vert _ {\infty}$).

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 96-100; manuscript p. 924.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L43-L67)
