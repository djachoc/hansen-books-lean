[Econometrics: records](../README.md) / [`ch28`](README.md)

### Procedure (28.15 backward stepwise regression)

**Depends on:** Definition (28.15 best subset model)

**Statement.**
**Backward Stepwise Regression**

1. Start with all regressors $\left\lbrace X _ {1}, \ldots, X _ {K}\right\rbrace$ included in the "active set".
2. For $m=0, \ldots, K-1$
    (a) Estimate the regression of $Y$ on the active set.
    (b) Identify the regressor whose omission will have the smallest impact on $C(m)$.
    (c) Put this regressor in slot $K-m$ and delete from the active set.
    (d) Calculate $C(m)$ and store in slot $K-m$.
3. The model with the smallest value of $C(m)$ is the selected model.

**Note (addendum).** Mathematical completion: Feasibility of Step 1 requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = K \le n$ (and strictly $K \lt n$ with $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿)$ for unknown-variance $\mathrm{AIC}$, $\mathrm{BIC}$, $\mathrm{FPE}$, or $\mathrm{GCV}$). Note two algorithmic details: (1) to include the full $K$-regressor model in Step 3's comparison across all $K + 1$ subset sizes $\lbrace K, K - 1, \dots, 0\rbrace$, $C$ for the initial active set of size $K$ must also be recorded prior to the first deletion in Step 2(c)–(d); and (2) backward elimination evaluates $1 + \sum _ {j=1}^{K}j - 1 \le \frac{K(K + 1)}{2} + 1$ fits rather than $2^{K}$, and is a greedy heuristic that need not recover the global `Definition (28.15 best subset model)` minimizer when predictors are correlated.

**Note.** Greedy backward elimination path starting from all $K$ regressors ($K\lt n$) and sequentially deleting the regressor with smallest impact on the selection criterion $C(m)$. Section 28.15 Best Subset and Stepwise Regression. Source passage: Ch_28/Ch_28.md, lines 820-828; manuscript p. 889-890.
