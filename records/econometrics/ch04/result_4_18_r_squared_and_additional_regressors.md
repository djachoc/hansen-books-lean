[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.18 R-squared and additional regressors)

**Depends on:** Definition (4.18 regression R-squared), Definition (4.18 adjusted R-squared), Definition (4.18 leave-one-out cross validation)

**Regime.** Deterministic comparison of least-squares fits to the same response sample as regressors are added.

**Delivers.** Ordinary R-squared is nondecreasing in nested models. Adjusted and prediction-based R-squared can fall.

**Statement.**
One problem with $R^{2}$ which is partially corrected by $\bar{R}^{2}$ and fully corrected by $\widetilde{R}^{2}$ is that $R^{2}$ necessarily increases when regressors are added to a regression model.

In contrast, $\bar{R}^{2}$ and $\widetilde{R}^{2}$ are non-monotonic in the number of regressors. $\widetilde{R}^{2}$ can even be negative, which occurs when an estimated model predicts worse than a constant-only model.

**Proof.**
This occurs because $R^{2}$ is a negative function of the sum of squared residuals which cannot increase when a regressor is added.

**Note (addendum).** Mathematical completion (rigorous nested-subspace proof and explicit non-monotonicity criteria): Assume $n \gt k = k _ {1} + k _ {2}$ ($k _ {1}, k _ {2} \ge 1$) and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$ for nested designs $𝑿 _ {1} \in ℝ^{n \times k _ {1}}$ and $𝑿 = [𝑿 _ {1}\mkern5mu 𝑿 _ {2}] \in ℝ^{n \times k}$. (1) *Weak monotonicity of* $R^{2}$: Because $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \subseteq \mathop{\mathrm{col}}\nolimits(𝑿)$, minimizing $\Vert 𝒀 - 𝒗\Vert^{2}$ over the larger subspace $\mathop{\mathrm{col}}\nolimits(𝑿)$ cannot yield a larger minimum: explicitly, when $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, `Theorem 3.5` (FWL) gives $\widehat{𝒆} _ {1} = 𝑴 _ {1}𝒀 = 𝑴 _ {1}𝑿 _ {2}\widehat{\beta} _ {2} + \widehat{𝒆}$ with $\widehat{𝒆}'𝑴 _ {1}𝑿 _ {2} = \widehat{𝒆}'𝑿 _ {2} = 𝟎$, so $\mathrm{SSE}(𝑿 _ {1}) - \mathrm{SSE}(𝑿) = \widehat{\beta} _ {2}'(𝑿 _ {2}'𝑴 _ {1}𝑿 _ {2})\widehat{\beta} _ {2} \ge 0$, whence $R^{2}(𝑿) \ge R^{2}(𝑿 _ {1})$ (note "necessarily increases" means **weakly** increases: $R^{2}(𝑿) = R^{2}(𝑿 _ {1})$ holds iff $𝑿 _ {2}'𝑴 _ {1}𝒀 = 𝟎$, as in `Exercise 3.16`). (2) *Exact condition for* $\bar{R}^{2}$ *to fall*: When $k _ {2} = 1$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k _ {1} + 1$) and $T _ {2} := \widehat{\beta} _ {2}/s(\widehat{\beta} _ {2})$ is the homoskedastic $t$-ratio on the added regressor, $\mathrm{SSE}(𝑿 _ {1}) - \mathrm{SSE}(𝑿) = s^{2}(𝑿)T _ {2}^{2}$ gives $s^{2}(𝑿 _ {1}) = \frac{n - k + T _ {2}^{2}}{n - k + 1}s^{2}(𝑿)$, so $s^{2}(𝑿) \gt s^{2}(𝑿 _ {1})$—and hence $\bar{R}^{2}(𝑿) \lt \bar{R}^{2}(𝑿 _ {1})$—**if and only if** $\vert T _ {2}\vert \lt 1$! (3) *Explicit decrease and negativity of* $\widetilde{R}^{2}$: Take $n = 4$, $𝒀 = (1, -1, 0, 0)'$ ($\bar{Y} = 0$, $\sum(Y _ {i} - \bar{Y})^{2} = 2$), $𝑿 _ {1} = 𝟏 _ {4}$, and $𝑿 _ {2} = (1, 1, -1, -1)'$: then $\widehat{\beta} _ {2} = 0$ leaves $\widehat{𝒆} = (1, -1, 0, 0)'$ unchanged while leverages rise from $h _ {i i}^{(1)} = 1/4$ to $h _ {i i} = 1/2$, increasing $\sum _ {i=1}^{4}\widetilde{e} _ {i}^{2}$ from $(4/3)^{2}(2) = 32/9$ to $2^{2}(2) = 8$ and dropping $\widetilde{R}^{2}$ from ${1} - 16/9 = -7/9$ to $1 - 8/2 = -3 \lt 0$.

**Note.** The intervening sentence explains the monotonicity of ordinary R-squared using the residual sum of squares. The passage then states the contrast with the modified measures. Section 4.18 Measures of Fit. Source passage: Ch_04/Ch_04.md, lines 1243-1243, 1245-1245; proof lines 1244-1244; manuscript p. 121.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2204-L2592)
