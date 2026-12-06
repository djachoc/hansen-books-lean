[Econometrics: records](../README.md) / [`ch08`](README.md)

### Assumption 8.3

**Depends on:** Definition (8.14 nonlinear equality constraint)

**Statement.**
**Assumption 8.3**

1. $r(\beta)=0$.
2. $r(\beta)$ is continuously differentiable at the true $\beta$.
3. $\mathop{\mathrm{rank}}\nolimits(𝑹)=q$, where $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$.

**Note (addendum).** Mathematical completion: For rigorous application of both the Lagrange multiplier theorem and the coordinatewise Mean Value Theorem (8.52) near the true parameter $\beta$, item 2 requires $r : ℝ^{k} \to ℝ^{q}$ to be Fréchet differentiable on an open ball $B(\beta, \delta _ {0}) \subset ℝ^{k}$ with transposed Jacobian $𝑹(b) := \frac{\partial}{\partial b}r(b)^{\prime} \in ℝ^{k \times q}$ continuous on $B(\beta, \delta _ {0})$ (at minimum differentiable on $B(\beta, \delta _ {0})$ and continuous at $\beta$), while item 3 assumes $1 \le q \le k$ and $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta)) = q$. Because $\lbrace M \in ℝ^{k \times q} : \mathop{\mathrm{rank}}\nolimits(M) = q\rbrace$ (characterized by $\det(M^{\prime}M) \gt 0$) is open, continuity of $b \mapsto 𝑹(b)$ at $\beta$ implies the existence of $\delta _ {1} \in (0, \delta _ {0}]$ such that $\mathop{\mathrm{rank}}\nolimits(𝑹(b)) = q$ (LICQ) holds for every $b \in B(\beta, \delta _ {1})$.

**Note.** Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 964-968; manuscript p. 215.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L2236-L2246)
