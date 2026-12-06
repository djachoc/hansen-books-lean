[Econometrics: records](../README.md) / [`ch26`](README.md)

### Result (26.11 global concavity of Poisson log-likelihood)

**Depends on:** Definition (26.11 count data and Poisson regression)

**Regime.** Poisson regression log-likelihood ell_n(beta) on sample {(Y_i, X_i)}\_{i=1}^n with positive definite weighted design sum\_{i=1}^n X_i X_i' exp(X_i'beta) > 0; deterministic optimization property.

**Delivers.** Negative definiteness of the Hessian -(sum\_{i=1}^n X_i X_i' exp(X_i'beta)) and global concavity of ell_n(beta).

**Statement.**
Since the second derivative is globally negative definite the log-likelihood function is globally concave. Hence numerical optimization to find the MLE is computationally straightforward.

**Proof.**
Its first and second derivatives are

$$
    \begin{aligned}
    \frac{\partial}{\partial \beta} \ell _ {n}(\beta) & =\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-\exp \left(X _ {i}^{\prime} \beta\right)\right) \cr
    \frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}(\beta) & =-\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \exp \left(X _ {i}^{\prime} \beta\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For any sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and any $v \in ℝ^{k}$, $v'\bigl(\frac{\partial^{2}\ell _ {n}(\beta)}{\partial\beta\partial\beta'}\bigr)v = -\sum _ {i=1}^{n}(X _ {i}'v)^{2}\exp(X _ {i}'\beta) \le 0$ holds unconditionally, so $\ell _ {n}(\beta)$ is always globally concave (negative semidefinite Hessian). However, the Hessian is strictly *negative definite* ($\frac{\partial^{2}\ell _ {n}(\beta)}{\partial\beta\partial\beta'} \lt 0$ everywhere on $ℝ^{k}$, yielding strict concavity and uniqueness of any finite MLE) if and only if the design matrix $𝑿 = [X _ {1}, \dots, X _ {n}]' \in ℝ^{n \times k}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$: since $\exp(X _ {i}'\beta) \gt 0$ for every $i$, $\sum _ {i=1}^{n}(X _ {i}'v)^{2}\exp(X _ {i}'\beta) = 0 \iff 𝑿v = 0$ (counterexample: if $𝑿v = 0$ for some $v \ne 0$, the Hessian is singular everywhere and $\ell _ {n}(\beta + tv) = \ell _ {n}(\beta) + t\sum _ {i=1}^{n} Y _ {i}X _ {i}'v = \ell _ {n}(\beta)$ for all $t \in ℝ$). Moreover, even when $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, *existence* of a finite maximizer $\widehat{\beta} \in ℝ^{k}$ additionally requires absence of data separation: by Correia, Guimarães, and Zylkin (2026, Proposition 1) (extending Santos Silva and Tenreyro (2010)), a finite maximizer exists if and only if there is no $v \in ℝ^{k} \setminus \lbrace0\rbrace$ such that $X _ {i}'v = 0$ whenever $Y _ {i} \gt 0$ and $X _ {i}'v \le 0$ whenever $Y _ {i} = 0$ (e.g., if $Y _ {i} = 0$ for all $i$ with an intercept, $\ell _ {n}(\beta _ {0}) = -ne^{\beta _ {0}}$ increases strictly toward ${0}$ as $\beta _ {0} \to -\infty$ and has no finite argmax).

**Note.** Section 26.11 computes the gradient and Hessian of the Poisson log-likelihood immediately before concluding global concavity. Section 26.11 Count Data. Source passage: Ch_26/Ch_26.md, lines 599-599; proof lines 590-597; manuscript p. 846.

**Note (references).** (1) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989) (2) Santos Silva, J. M. C. and Silvana Tenreyro (2010): “On the existence of the maximum likelihood estimates in Poisson regression,” *Economics Letters*, 107, 310-312. · [DOI 10.1016/j.econlet.2010.02.020](https://doi.org/10.1016/j.econlet.2010.02.020)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/OrderedAndPoissonCore.lean#L71-L122)
