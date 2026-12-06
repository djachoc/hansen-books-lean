[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Result (10.7 score at an interior maximum)

**Depends on:** Definition 10.4, Definition (10.7 likelihood score)

**Regime.** Differentiable log-likelihood with an interior maximizer, no moment condition.

**Delivers.** The likelihood score vanishes at an interior MLE.

**Statement.**
A property of the score is that it is algebraically zero at the MLE, $S _ {n}(\widehat{\theta})=0$, when $\widehat{\theta}$ is an interior solution.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $S _ {n}(\widehat{\theta}) = 0$): Assume $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta) \subseteq ℝ^{m}$ maximizes $\ell _ {n}$ over $\Theta$, $f(X _ {i} \mid \widehat{\theta}) \gt 0$ for every $i = 1, \dots, n$, and each $\theta \mapsto f(X _ {i} \mid \theta)$ admits partial derivatives at $\widehat{\theta}$ (note that $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ alone without differentiability of $\ell _ {n}$ at $\widehat{\theta}$ is insufficient, as shown by `Example (10.6 uniform upper endpoint)` on $(0, \infty)$ and `Example (10.6 double exponential location)` on $ℝ$). Fix any coordinate $j \in \lbrace1, \dots, m\rbrace$ with standard basis vector $e _ {j} \in ℝ^{m}$. Because $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and $t \mapsto f(X _ {i} \mid \widehat{\theta} + t e _ {j})$ is differentiable—hence continuous—at $t = 0$ with $f(X _ {i} \mid \widehat{\theta}) \gt 0$ for each $i = 1, \dots, n$, there exists $r _ {j} \gt 0$ such that $\widehat{\theta} + t e _ {j} \in \Theta$ and $f(X _ {i} \mid \widehat{\theta} + t e _ {j}) \gt 0$ for all $\vert t\vert \lt r _ {j}$ and $i = 1, \dots, n$. For every $t \in (0, r _ {j})$, global maximization gives $\ell _ {n}(\widehat{\theta} + t e _ {j}) - \ell _ {n}(\widehat{\theta}) \le 0$ and $\ell _ {n}(\widehat{\theta} - t e _ {j}) - \ell _ {n}(\widehat{\theta}) \le 0$. Dividing the first inequality by $t \gt 0$ and letting $t \downarrow 0$ yields $[S _ {n}(\widehat{\theta})] _ {j} = \lim _ {t \downarrow 0} t^{-1}(\ell _ {n}(\widehat{\theta} + t e _ {j}) - \ell _ {n}(\widehat{\theta})) \le 0$, whereas dividing the second by $-t \lt 0$ and letting $t \downarrow 0$ yields $[S _ {n}(\widehat{\theta})] _ {j} = \lim _ {t \downarrow 0} (-t)^{-1}(\ell _ {n}(\widehat{\theta} - t e _ {j}) - \ell _ {n}(\widehat{\theta})) \ge 0$. Thus $[S _ {n}(\widehat{\theta})] _ {j} = 0$ for each $j = 1, \dots, m$, so $S _ {n}(\widehat{\theta}) = 0$ (`Definition A.13` coordinatewise).

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 438-438; manuscript p. 202.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L341-L352). Also: [`result_10_7_score_at_interior_maximum_gradient`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L354-L363)
