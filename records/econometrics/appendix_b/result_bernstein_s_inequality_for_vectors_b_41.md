[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Bernstein's Inequality for Vectors B.41)

**Depends on:** Result (Triangle Inequality B.9), Result (Boole's Inequality (Union Bound) B.24), Result (Bernstein's Inequality B.40)

**Regime.** independent random vectors X_i in R^m; E[X_i] = 0; &#124;X\_{ji}&#124; <= M < infty; bar{sigma}^2 = max_j sum\_{i=1}^n E[X\_{ji}^2]; threshold epsilon > 0

**Delivers.** exponential tail bound for the Euclidean norm of sums of bounded independent mean-zero random vectors

**Statement.**
**Bernstein's Inequality for Vectors**. If $X _ {i}=\left(X _ {1 i}, \ldots, X _ {m i}\right)^{\prime}$ are independent random vectors, $𝔼\left[X _ {i}\right]=0$, $\bar{\sigma}^{2}=\max _ {j} \sum _ {i=1}^{n} 𝔼\left[X _ {j i}^{2}\right]$, and $\left\vert X _ {j i}\right\vert \leq M\lt\infty$, then for all ${\epsilon\gt0}$,

$$
    ℙ\left[\left\Vert\sum _ {i=1}^{n} X _ {i}\right\Vert\gt\epsilon\right] \leq 2 m \exp \left(-\frac{\epsilon^{2}}{4 m^{2} \bar{\sigma}^{2}+4 m M \epsilon}\right) . \qquad (\text{B.41})
$$

**Referenced equations:**

$$
    \Vert 𝒂\Vert \leq \sum _ {j=1}^{m}\left\vert a _ {j}\right\vert . \qquad (\text{B.9})
$$

$$
    ℙ[A \cup B] \leq ℙ[A]+ℙ[B] . \qquad (\text{B.24})
$$

$$
    ℙ\left[\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert\gt\epsilon\right] \leq 2 \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \qquad (\text{B.40})
$$

**Proof.**
**Proof of Bernsteins's Inequality for Vectors (B.41)**. By the triangle inequality (B.9), Boole's inequality (B.24), and then Bernstein's inequality (B.40)

$$
    \begin{aligned}
    ℙ\left[\left\Vert\sum _ {i=1}^{n} X _ {i}\right\Vert\gt\epsilon\right] & \leq ℙ\left[\sum _ {j=1}^{m}\left\vert\sum _ {i=1}^{n} X _ {j i}\right\vert\gt\epsilon\right] \cr
    & \leq ℙ\left[\bigcup _ {j=1}^{m} \mathbb{1}\left\lbrace\left\vert\sum _ {i=1}^{n} X _ {j i}\right\vert\gt\epsilon / m\right\rbrace\right] \cr
    & \leq \sum _ {j=1}^{m} ℙ\left[\left\vert\sum _ {i=1}^{n} X _ {j i}\right\vert\gt\epsilon / m\right] \cr
    & \leq 2 m \exp \left(-\frac{(\epsilon / m)^{2}}{4 \bar{\sigma}^{2}+4 M(\epsilon / m)}\right)
    \end{aligned}
$$

which is (B.41).

**Note (printed slip).** The second line of the proof's display writes the union of indicator functions $\bigcup _ {j=1}^m \mathbb{1}\lbrace\vert\sum _ {i=1}^n X _ {ji}\vert \gt \epsilon/m\rbrace$ inside $ℙ[\cdot]$; read the union of events $\bigcup _ {j=1}^m \lbrace\vert\sum _ {i=1}^n X _ {ji}\vert \gt \epsilon/m\rbrace$.

**Note (addendum).** Mathematical completion: Assume $m, n \ge 1$, $M \gt 0$, ${\epsilon \gt 0}$, and $X _ {1}, \dots, X _ {n}$ are *mutually* independent $ℝ^{m}$-valued random vectors with $𝔼[X _ {i}] = 𝟎$ and $\vert X _ {ji}\vert \le M$ $ℙ$-a.s. for all $j, i$ (coordinates $(X _ {1i}, \dots, X _ {mi})$ within the same vector $X _ {i}$ may be arbitrarily dependent; only independence across $i = 1, \dots, n$ is used). In the printed proof: $\vert X _ {ji}\vert \le M$ $ℙ$-a.s. gives bounded scalar summands for each coordinate $j$; `Result (Triangle Inequality B.9)` gives $\Vert\sum _ {i=1}^{n} X _ {i}\Vert \le \sum _ {j=1}^{m} \vert\sum _ {i=1}^{n} X _ {ji}\vert$; the inclusion $\lbrace\sum _ {j=1}^{m} \vert\sum _ {i=1}^{n} X _ {ji}\vert \gt \epsilon\rbrace \subseteq \bigcup _ {j=1}^{m} \lbrace\vert\sum _ {i=1}^{n} X _ {ji}\vert \gt \epsilon/m\rbrace$ holds by contraposition (if $\vert\sum _ {i=1}^{n} X _ {ji}\vert \le \epsilon/m$ for all $1 \le j \le m$, summing yields $\sum _ {j=1}^{m} \vert\sum _ {i=1}^{n} X _ {ji}\vert \le \epsilon$); applying the $m$-event union bound (`Result (Boole's Inequality (Union Bound) B.24)`), `Result (Bernstein's Inequality B.40)` at threshold $\epsilon/m$ to each coordinate variance $\sigma _ {(j)}^{2} := \sum _ {i=1}^{n} 𝔼[X _ {ji}^{2}] \le \bar{\sigma}^{2}$, and monotonicity of $v \mapsto 2\exp(-\frac{\epsilon^{2}}{4m^{2}v + 4mM\epsilon})$ on $[0, \infty)$ yields (B.41) (using $\epsilon/\sqrt{m}$ rather than $\epsilon/m$ could tighten $4m^{2}\bar{\sigma}^{2}$ to $4m\bar{\sigma}^{2}$ since $\lbrace\Vert S\Vert \gt \epsilon\rbrace = \lbrace\sum _ {j=1}^{m} S _ {j}^{2} \gt \epsilon^{2}\rbrace \subseteq \bigcup _ {j=1}^{m} \lbrace\vert S _ {j}\vert \gt \epsilon/\sqrt{m}\rbrace$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 265-269; proof lines 627-638; manuscript p. 983.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L546-L706)
