[Econometrics: records](../README.md) / [`ch07`](README.md)

### Assumption 7.3

**Depends on:** Definition (7.10 plug-in parameter transformation)

**Statement.**
**Assumption 7.3** $r(\beta): ℝ^{k} \rightarrow ℝ^{q}$ is continuously differentiable at the true value of $\beta$ and $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$ has rank $q$.

**Note (addendum).** Mathematical completion: Because $𝑹 = (\nabla r _ {1}(\beta), \dots, \nabla r _ {q}(\beta)) \in ℝ^{k \times q}$ (whose transpose $𝑹' = Dr(\beta) \in ℝ^{q \times k}$ is the Jacobian matrix with $(j, \ell)$ entry $\partial r _ {j}(\beta)/\partial\beta _ {\ell}$) satisfies $\mathop{\mathrm{rank}}\nolimits(𝑹) \le \min(k, q)$, requiring $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ forces $q \le k$ (while $q \ge 1$ is a standing convention, since for $q = 0$ the rank condition holds trivially). Formally, "continuously differentiable at the true value of $\beta$" means $r$ is differentiable on an open neighborhood $U \subseteq ℝ^{k}$ of $\beta$ and $b \mapsto Dr(b)$ is continuous at $\beta$: total Fréchet differentiability at $\beta$ alone already suffices for the Delta Method in `Theorem 7.9` (van der Vaart (1998, Theorem 3.1)), continuity of $D r$ at $\beta$ is needed for plug-in Jacobian consistency $\widehat{𝑹} \xrightarrow{p} 𝑹$ in `Theorem 7.10`, and full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ is needed only when inverting $𝑽 _ {\theta} = 𝑹'𝑽 _ {\beta}𝑹$ in `Assumption 7.4`, `Theorem 7.11`, `Theorem 7.13`, and `Theorem 7.14`.

**Note.** The derivative matrix R has k rows and q columns. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 641-641; manuscript p. 175.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L133-L141)
