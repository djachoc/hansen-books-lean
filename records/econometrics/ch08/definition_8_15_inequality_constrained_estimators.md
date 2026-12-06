[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.15 inequality-constrained estimators)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.5 minimum distance estimator)

**Statement.**
Inequality constraints on the parameter vector $\beta$ take the form

$$
    r(\beta) \geq 0 \qquad (8.49)
$$

for some function $r: ℝ^{k} \rightarrow ℝ^{q}$. The most common example is a non-negative constraint $\beta _ {1} \geq 0$.

The constrained least squares and minimum distance estimators can be written as

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{r(\beta) \geq 0}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.50)
$$

and

$$
    \widetilde{\beta} _ {\mathrm{md}}=\underset{r(\beta) \geq 0}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) . \qquad (8.51)
$$

**Note (addendum).** Mathematical completion: In (8.49), $r(\beta) \ge 0$ denotes the coordinatewise partial order $r _ {j}(\beta) \ge 0$ for all $j = 1, \dots, q$. When $r : ℝ^{k} \to ℝ^{q}$ is continuous with nonempty feasible set $B _ {\ge} := \lbrace\beta \in ℝ^{k} : r(\beta) \ge 0\rbrace$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\widehat{𝑾} \gt 0$, coercivity of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $J(\beta)$ ensures global minimizers exist on the closed set $B _ {\ge}$. Note that (8.50) and (8.51) are convex **quadratic programming** problems—with a *unique* global minimizer characterized by Karush–Kuhn–Tucker conditions (`hansen_2022_probabilitystatistics :: Definition (12.7 inequality-constrained minimum)`)—specifically when $r(\beta) = 𝑹^{\prime}\beta - 𝒄$ is affine (more generally, convex programs when each $r _ {j}$ is concave so $B _ {\ge}$ is convex), whereas non-concave $r _ {j}$ (e.g. $\beta _ {1}^{2} - 1 \ge 0$) produce nonconvex feasible sets that can admit multiple minimizers.

**Note.** Section 8.15 Inequality Restrictions. Source passage: Ch_08/Ch_08.md, lines 1000-1018; manuscript p. 216.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
