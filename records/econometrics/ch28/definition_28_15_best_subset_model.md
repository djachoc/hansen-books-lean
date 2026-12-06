[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.15 best subset model)

**Depends on:** none

**Statement.**
Suppose that we have a set of potential regressors $\left\lbrace X _ {1}, \ldots, X _ {K}\right\rbrace$ and we want to select a subset of the regressors to use in a regression. Let $S _ {m}$ denote a subset of the regressors, and let $m=1, \ldots, M$ denote the set of potential subsets. Given a model selection criterion (e.g. AIC, Mallows, or CV) the **best subset model** is the one which minimizes the criterion across the $M$ models. This is implemented by estimating the $M$ models and comparing the model selection criteria.

**Note (addendum).** Mathematical completion: Counting $M = 2^{K}$ subsets of $\lbrace X _ {1}, \dots, X _ {K}\rbrace$ includes the empty subset $S _ {m} = \varnothing$ ($\widehat{𝒎} = 0$, or an intercept-only fit when an intercept is forced into all specifications alongside $K$ candidate slope regressors). Evaluating OLS across all $2^{K}$ subsets requires $K \le n$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = K$ (and $K \lt n$ with $\widehat{\sigma} _ {m}^{2} \gt 0$ for unknown-variance $\mathrm{AIC}/\mathrm{BIC}$); when $K \ge n$, best-subset search must restrict subset cardinality $\vert S _ {m}\vert \le \bar{k} \lt n$, and exact combinatorial minimization of $\ell _ {0}$-penalized least squares is NP-hard in general (Natarajan (1995)).

**Note.** Defines best subset regression selection over $M=2^K$ candidate regressor subsets. Section 28.15 Best Subset and Stepwise Regression. Source passage: Ch_28/Ch_28.md, lines 812-812; manuscript p. 889.

**Note (references).** (1) Natarajan, B. K. (1995): “Sparse approximate solutions to linear systems,” *SIAM Journal on Computing*, 24, 227-234. · [DOI 10.1137/s0097539792240406](https://doi.org/10.1137/s0097539792240406)
