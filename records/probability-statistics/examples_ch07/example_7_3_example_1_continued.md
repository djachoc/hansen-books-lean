[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.3 Example 1 continued)

**Depends on:** Example (7.3 Example 1), Definition 7.2

**Statement.**
**Example 1**: Take any ${\delta\gt0}$. If $a _ {n} \rightarrow 0$ then for $n$ large enough, $a _ {n}\lt\delta$. Then $ℙ\left[\left\vert Z _ {n}\right\vert \leq \delta\right]=1$ so (7.1) holds. If $p _ {n} \rightarrow 0$ then regardless of the sequence $a _ {n}, ℙ\left[\left\vert Z _ {n}\right\vert \leq \delta\right] \geq 1-p _ {n} \rightarrow 1$. Hence we see that either $a _ {n} \rightarrow 0$ or $p _ {n} \rightarrow 0$ is sufficient for (7.1) as we had intuitively expected.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the two-point law requires $p _ {n} \in [0, 1]$ and $a _ {n} \in ℝ$ for all $n \ge 1$. In the case $a _ {n} \to 0$, one needs $\vert a _ {n}\vert \le \delta$ (rather than the printed $a _ {n} \lt \delta$, which holds for $a _ {n} = -2\delta$ while $\vert Z _ {n}\vert = 2\delta \gt \delta$) for $n$ sufficiently large, so that $\lbrace Z _ {n} \in \lbrace0, a _ {n}\rbrace\rbrace \subseteq \lbrace\vert Z _ {n}\vert \le \delta\rbrace$ gives $ℙ[\vert Z _ {n}\vert \le \delta] = 1$. In the case $p _ {n} \to 0$, event inclusion $\lbrace Z _ {n} = 0\rbrace \subseteq \lbrace\vert Z _ {n}\vert \le \delta\rbrace$ gives $1 - p _ {n} \le ℙ[Z _ {n} = 0] \le ℙ[\vert Z _ {n}\vert \le \delta] \le 1$ (including when $a _ {n} = 0$, where $ℙ[Z _ {n} = 0] = 1$), so $ℙ[\vert Z _ {n}\vert \le \delta] \to 1$ by the squeeze theorem. More generally, $Z _ {n} \xrightarrow{p} 0$ holds for this family if and only if $\min(\vert a _ {n}\vert, p _ {n}) \to 0$ as $n \to \infty$.

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 77-77; manuscript p. 151.
