[Econometrics: records](../README.md) / [`ch28`](README.md)

### Procedure (28.15 forward stepwise regression)

**Depends on:** Definition (28.15 best subset model)

**Statement.**
**Forward Stepwise Regression**

1. Start with the null set $\lbrace\varnothing\rbrace$ as the "active set" and all regressors $\left\lbrace X _ {1}, \ldots, X _ {K}\right\rbrace$ as the "inactive set".
2. For $m=1, \ldots, \min (n-1, K)$
    (a) Estimate the regression of $Y$ on the active set.
    (b) Identify the regressor in the inactive set whose inclusion will have the largest impact on $C(m)$.
    (c) Put this regressor in slot $m$ and move it from the inactive to the active set.
    (d) Calculate $C(m)$ and store in slot $m$.
3. The model with the smallest value of $C(m)$ is the selected model.

**Note (addendum).** Mathematical completion: Starting from $S _ {0} = \varnothing$ ($\widehat{𝒎} _ {0} = 0$, or intercept-only if an intercept is always retained), unique OLS estimation along the forward path up to size $\bar{m} = \min(n - 1, K)$ requires that at each step $m$ at least one inactive regressor lies outside $\mathop{\mathrm{col}}\nolimits(𝑿 _ {S _ {m-1}})$ (and recording $C(0)$ for $S _ {0}$ includes the null model in Step 3), requiring at most $\sum _ {m=1}^{\bar{m}}(K - m + 1) \le \frac{K(K + 1)}{2}$ regressions even when $K \ge n$. Note also a numerical slip in the text's Stata remark at the end of Section 28.15: for a single added/deleted regressor ($r = 1$), AIC's asymptotic threshold $t^{2} \gt 2$ (`Result (28.11 AIC and BIC selection via likelihood ratio statistic)`) corresponds to two-sided significance level $p = 2(1 - \Phi(\sqrt{2})) \approx 0.1573$, whereas the printed $p = 0.32$ corresponds to $t^{2} \gt 1$ ($2(1 - \Phi(1)) \approx 0.3173$, which maximizes adjusted $\bar{R}^{2}$ rather than minimizing AIC).

**Note.** Greedy forward addition path starting from the null active set and sequentially adding up to $\min(n-1,K)$ regressors with largest impact on the selection criterion $C(m)$. Section 28.15 Best Subset and Stepwise Regression. Source passage: Ch_28/Ch_28.md, lines 832-840; manuscript p. 890.
