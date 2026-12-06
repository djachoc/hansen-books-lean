[Econometrics: records](../README.md) / [`ch28`](../ch28.md) / part 5 of 7

### Result (28.14 heuristic asymptotic motivation of FIC)

**Depends on:** Definition (28.14 Focused Information Criterion)

**Regime.** Parametric likelihood model under standard asymptotic normality conditions for unrestricted MLE $\widehat{\mu}$ and restricted MLE $\widetilde{\mu}$ with asymptotic variance matrix $𝑽 _ \theta=ℐ^{-1}$.

**Delivers.** Approximate unbiasedness of $\widehat{B}-2n^{-1}𝑮'𝑽 _ \theta 𝑹(𝑹'𝑽 _ \theta 𝑹)^{-1}𝑹'𝑽 _ \theta 𝑮$ for the Focus $\mathrm{F}$.

**Statement.**
It follows that an approximately unbiased estimator for F is

$$
    \widehat{B}-2 n^{-1} 𝑮^{\prime} 𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta} 𝑮 .
$$

The FIC is obtained by replacing the unknown $𝑮, 𝑹$, and $n^{-1} 𝑽 _ {\theta}$ by estimates.

**Proof.**
Claeskens and Hjort motivate the FIC using a local misspecification asymptotic framework. We use a simpler heuristic motivation. First take the unrestricted MLE. Under standard conditions $\widehat{\mu}$ has asymptotic variance $𝑮^{\prime} 𝑽 _ {\theta} 𝑮$ where $𝑽 _ {\theta}=ℐ^{-1}$. As the estimator is asymptotically unbiased it follows that

$$
    \mathop{\mathrm{mse}}\nolimits[\widehat{\mu}] \simeq \mathop{\mathrm{var}}\nolimits[\widehat{\mu}] \simeq n^{-1} 𝑮^{\prime} 𝑽 _ {\theta} 𝑮 .
$$

Second take the restricted MLE. Under standard conditions $\widetilde{\mu}$ has asymptotic variance

$$
    𝑮^{\prime}\left(𝑽 _ {\theta}-𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta}\right) 𝑮 .
$$

$\widetilde{\mu}$ also has a probability limit, say $\mu _ {R}$, which (generally) differs from $\mu$. Together we find that

$$
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}] \simeq B+n^{-1} 𝑮^{\prime}\left(𝑽 _ {\theta}-𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta}\right) 𝑮
$$

where $B=\left(\mu-\mu _ {R}\right)^{2}$. Subtracting, we find that the Focus is

$$
    \mathrm{F} \simeq B-n^{-1} 𝑮^{\prime} 𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta} 𝑮 .
$$

The plug-in estimator $\widehat{B}=(\widehat{\mu}-\widetilde{\mu})^{2}$ of $B$ is biased because

$$
    \begin{aligned}
    𝔼[\widehat{B}] & =(𝔼[\widehat{\mu}-\widetilde{\mu}])^{2}+\mathop{\mathrm{var}}\nolimits[\widehat{\mu}-\widetilde{\mu}] \cr
    & \simeq B+\mathop{\mathrm{var}}\nolimits[\widehat{\mu}]-\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] \cr
    & \simeq B+n^{-1} 𝑮^{\prime} 𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta} 𝑮 .
    \end{aligned}
$$

**Note (printed slip).** In all five displays of this derivation, the variance-reduction term prints $𝑹(𝑹'𝑽 _ \theta 𝑹)^{-1}𝑹𝑽 _ \theta$ without a transpose prime on the factor $𝑹$ following the inverse; read $𝑹(𝑹'𝑽 _ \theta 𝑹)^{-1}𝑹'𝑽 _ \theta$.

**Note (addendum).** Mathematical completion (Hausman orthogonality and local-misspecification derivation of Claeskens and Hjort (2003, Theorem 2.1)): Two steps underlie the heuristic derivation (with $𝑹^{\prime}$ restored after $(𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}$ per the printed-slip note): (1) *Why* $\mathop{\mathrm{var}}\nolimits[\widehat{\mu} - \widetilde{\mu}] \simeq \mathop{\mathrm{var}}\nolimits[\widehat{\mu}] - \mathop{\mathrm{var}}\nolimits[\widetilde{\mu}]$ *holds*: Under a correctly specified full model ($𝑽 _ {\theta} = ℐ^{-1} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$), the first-order asymptotic expansion of the restricted MLE gives $\widehat{\theta} - \widetilde{\theta} \simeq 𝑷 _ {𝑹}(\widehat{\theta} - \theta _ {0}) + \text{bias}$ where $𝑷 _ {𝑹} := 𝑽 _ {\theta}𝑹(𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}𝑹^{\prime}$ satisfies $𝑷 _ {𝑹}𝑽 _ {\theta}(𝑰 _ {K} - 𝑷 _ {𝑹}^{\prime}) = 0$, so $\mathop{\mathrm{cov}}\nolimits _ {\mathrm{asym}}(\widehat{\mu} - \widetilde{\mu}, \widetilde{\mu}) = 0$ by the asymptotic Hausman Equality (`Result (8.4 finite-sample Hausman Equality)`), giving $\mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}[\widehat{\mu}] = \mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}[\widetilde{\mu}] + \mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}[\widehat{\mu} - \widetilde{\mu}]$ (note this fails if the full model is misspecified so $\mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}[\sqrt{n}(\widehat{\theta} - \theta _ {\ast})] = 𝑯^{-1}\boldsymbol{\Omega}𝑯^{-1} \ne 𝑯^{-1}$). (2) *Rigorous Pitman local-misspecification limit* (Claeskens and Hjort (2003, Theorem 2.1)): Under fixed misspecification $r(\theta _ {0}) \ne 0$, $B = (\mu - \mu _ {R})^{2} = \Theta(1)$ dominates the $O(n^{-1})$ variance term. Balancing squared bias and variance at $O(n^{-1})$ sets $\theta _ {n} = \theta _ {0} + n^{-1/2}\vartheta$ with $r(\theta _ {0}) = 0$ and $\sqrt{n}r(\theta _ {n}) \to \delta = 𝑹^{\prime}\vartheta \in ℝ^{q}$. Under local asymptotic normality, $\sqrt{n}(\widehat{\theta} - \theta _ {n}) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\theta})$ and $\sqrt{n}(\widetilde{\theta} - \theta _ {n}) \xrightarrow{d} (𝑰 _ {K} - 𝑷 _ {𝑹})Z - 𝑽 _ {\theta}𝑹(𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}\delta$. Setting $\mu _ {n} = g(\theta _ {n})$, $\omega := (𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\theta}𝑮$, and $\tau _ {R}^{2} := 𝑮^{\prime}𝑽 _ {\theta}𝑹(𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\theta}𝑮 \ge 0$, the Delta Method yields $\sqrt{n}(\widehat{\mu} - \mu _ {n}) \xrightarrow{d} 𝑮^{\prime}Z \sim \mathrm{N}(0, 𝑮^{\prime}𝑽 _ {\theta}𝑮)$, $\sqrt{n}(\widetilde{\mu} - \mu _ {n}) \xrightarrow{d} \mathrm{N}(-\omega^{\prime}\delta, 𝑮^{\prime}𝑽 _ {\theta}𝑮 - \tau _ {R}^{2})$, and $\sqrt{n}(\widehat{\mu} - \widetilde{\mu}) \xrightarrow{d} 𝑮^{\prime}𝑷 _ {𝑹}Z + \omega^{\prime}\delta \sim \mathrm{N}(\omega^{\prime}\delta, \tau _ {R}^{2})$. Thus the limiting scaled Focus is $n\mathrm{F} _ {\mathrm{lim}} = (\omega^{\prime}\delta)^{2} - \tau _ {R}^{2}$, while $n(\widehat{\mu} - \widetilde{\mu})^{2}$ converges in distribution to a scaled noncentral $\chi _ {1}^{2}$ variable with expectation $(\omega^{\prime}\delta)^{2} + \tau _ {R}^{2}$, so $n\mathrm{FIC}$ is asymptotically unbiased (though non-consistent) for $n\mathrm{F} _ {\mathrm{lim}}$.

**Note.** The heuristic derivation precedes the concluding display, approximating $\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}]$, $\mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}]$, and $𝔼[(\widehat{\mu}-\widetilde{\mu})^2]$ to correct the plug-in squared-bias estimator $\widehat{B}$. Section 28.14 Focused Information Criterion. Source passage: Ch_28/Ch_28.md, lines 802-808; proof lines 768-800; manuscript p. 888-889.

**Note (references).** (1) Claeskens, Gerda and Nils Lid Hjort (2003): “The focused information criterion,” *Journal of the American Statistical Association*, 98, 900-945. · [DOI 10.1198/016214503000000819](https://doi.org/10.1198/016214503000000819)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/FocusedRisk.lean#L15-L81)

---

### Definition (28.15 best subset model)

**Depends on:** none

**Statement.**
Suppose that we have a set of potential regressors $\left\lbrace X _ {1}, \ldots, X _ {K}\right\rbrace$ and we want to select a subset of the regressors to use in a regression. Let $S _ {m}$ denote a subset of the regressors, and let $m=1, \ldots, M$ denote the set of potential subsets. Given a model selection criterion (e.g. AIC, Mallows, or CV) the **best subset model** is the one which minimizes the criterion across the $M$ models. This is implemented by estimating the $M$ models and comparing the model selection criteria.

**Note (addendum).** Mathematical completion: Counting $M = 2^{K}$ subsets of $\lbrace X _ {1}, \dots, X _ {K}\rbrace$ includes the empty subset $S _ {m} = \varnothing$ ($\widehat{𝒎} = 0$, or an intercept-only fit when an intercept is forced into all specifications alongside $K$ candidate slope regressors). Evaluating OLS across all $2^{K}$ subsets requires $K \le n$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = K$ (and $K \lt n$ with $\widehat{\sigma} _ {m}^{2} \gt 0$ for unknown-variance $\mathrm{AIC}/\mathrm{BIC}$); when $K \ge n$, best-subset search must restrict subset cardinality $\vert S _ {m}\vert \le \bar{k} \lt n$, and exact combinatorial minimization of $\ell _ {0}$-penalized least squares is NP-hard in general (Natarajan (1995)).

**Note.** Defines best subset regression selection over $M=2^K$ candidate regressor subsets. Section 28.15 Best Subset and Stepwise Regression. Source passage: Ch_28/Ch_28.md, lines 812-812; manuscript p. 889.

**Note (references).** (1) Natarajan, B. K. (1995): “Sparse approximate solutions to linear systems,” *SIAM Journal on Computing*, 24, 227-234. · [DOI 10.1137/s0097539792240406](https://doi.org/10.1137/s0097539792240406)

---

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

---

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

---

### Definition (28.16 post-model-selection estimator)

**Depends on:** none

**Statement.**
To keep things simple consider an estimator with an exact normal distribution and known covariance matrix. Normalizing the latter to the identity we consider the setting

$$
    \widehat{\theta} \sim \mathrm{N}\left(\theta, 𝑰 _ {K}\right)
$$

and the class of model selection estimators

$$
    \widehat{\theta} _ {\mathrm{pms}}=\left\lbrace\begin{array}{lll}
    \widehat{\theta} & \text { if } & \widehat{\theta}^{\prime} \widehat{\theta}\gt c \cr
    0 & \text { if } & \widehat{\theta}^{\prime} \widehat{\theta} \leq c
    \end{array}\right.
$$

for some $c$. AIC sets $c=2 K$, BIC sets $c=K \log (n)$, and 5\% significance testing sets $c$ to equal the 95\% quantile of the $\chi _ {K}^{2}$ distribution. It is common to call $\widehat{\theta} _ {\text {pms }}$ a **post-model-selection (PMS)** estimator

**Note (addendum).** Mathematical completion: Here $c \ge 0$ is a deterministic threshold (for $c \lt 0$, $\widehat{\theta} _ {\mathrm{pms}} \equiv \widehat{\theta}$). Because $\widehat{\theta} _ {\mathrm{pms}} = \widehat{\theta}\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \gt c\rbrace$ satisfies $\Vert\widehat{\theta} _ {\mathrm{pms}}\Vert \le \Vert\widehat{\theta}\Vert$, it is Borel measurable and lies in $L^{p}(ℙ; ℝ^{K})$ for every $p \in [1, \infty)$ under $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑰 _ {K})$, while for $c \gt 0$ it has a jump discontinuity of Euclidean magnitude $\sqrt{c}$ across the sphere $\lbrace\Vert\widehat{\theta}\Vert^{2} = c\rbrace$ (a Lebesgue-null set). For general $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, transforming $Z = 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(𝑽^{-1/2}\theta, 𝑰 _ {K})$ immediately extends all results of Section 28.16 to $\widehat{\theta} _ {\mathrm{pms}} = \widehat{\theta}\mathbb{1}\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \gt c\rbrace$ under $𝑽^{-1}$-weighted MSE with $\lambda = \theta^{\prime}𝑽^{-1}\theta$.

**Note.** Defines the canonical normal post-model-selection (PMS) threshold estimator $\widehat{\theta} _ {\mathrm{pms}}=\widehat{\theta}\mathbb{1}\lbrace\widehat{\theta}'\widehat{\theta}\gt c\rbrace$ under $\widehat{\theta}\sim\mathrm{N}(\theta,𝑰 _ K)$. Section 28.16 The MSE of Model Selection Estimators. Source passage: Ch_28/Ch_28.md, lines 854-869; manuscript p. 891.

---

### Theorem 28.10

**Depends on:** Definition (28.16 post-model-selection estimator), Theorem 28.17

**Regime.** Exact finite-sample normal model $\widehat{\theta}\sim\mathrm{N}(\theta,𝑰 _ K)$ with threshold $c$ and non-centrality parameter $\lambda=\theta'\theta$.

**Delivers.** Exact closed-form MSE $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}]=K+(2\lambda-K)F _ {K+2}(c,\lambda)-\lambda F _ {K+4}(c,\lambda)$ in terms of non-central chi-square CDFs.

**Statement.**
**Theorem 28.10** If $\widehat{\theta} \sim \mathrm{N}\left(\theta, 𝑰 _ {K}\right)$ then

$$
    \mathop{\mathrm{mse}}\nolimits\left[\hat{\theta} _ {\mathrm{pms}}\right]=K+(2 \lambda-K) F _ {K+2}(c, \lambda)-\lambda F _ {K+4}(c, \lambda)
$$

where $F _ {r}(x, \lambda)$ is the non-central chi-square distribution function with $r$ degrees of freedom and non-centrality parameter $\lambda=\theta^{\prime} \theta$.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[X h\left(X^{\prime} X\right)\right] & =\theta 𝔼\left[h\left(Q _ {K+2}\right)\right]  \qquad (28.38)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[X^{\prime} X h\left(X^{\prime} X\right)\right] & =K 𝔼\left[h\left(Q _ {K+2}\right)\right]+\lambda 𝔼\left[h\left(Q _ {K+4}\right)\right] \qquad (28.39)
    \end{aligned}
$$

**Proof.**
By the quadratic structure we can calculate that

$$
    \begin{aligned}
    \mathop{\mathrm{MSE}}\nolimits\left[\widehat{\theta}^{\ast}\right] & =𝔼\left[\left(\widehat{\theta}-\theta-\widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{\prime} \widehat{\theta} \leq c\right\rbrace\right)^{\prime}\left(\widehat{\theta}-\theta-\widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{\prime} \widehat{\theta} \leq c\right\rbrace\right)\right] \cr
    & =𝔼\left[(\widehat{\theta}-\theta)^{\prime}(\widehat{\theta}-\theta)\right]-𝔼\left[\widehat{\theta}^{\prime} \widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{\prime} \widehat{\theta} \leq c\right\rbrace\right]+2 𝔼\left[\theta^{\prime} \widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{\prime} \widehat{\theta} \leq c\right\rbrace\right] \cr
    & =K-K 𝔼\left[\mathbb{1}\left\lbrace Q _ {K+2} \leq c\right\rbrace\right]-\lambda 𝔼\left[\mathbb{1}\left\lbrace Q _ {K+4} \leq c\right\rbrace\right]+2 \lambda 𝔼\left[\mathbb{1}\left\lbrace Q _ {K+2} \leq c\right\rbrace\right] \cr
    & =K+(2 \lambda-K) F _ {K+2}(c, \lambda)-\lambda F _ {K+4}(c, \lambda) .
    \end{aligned}
$$

The third equality uses the two results from Theorem 28.17, setting $h(u)=\mathbb{1}\lbrace u \leq c\rbrace$.

**Note (addendum).** Mathematical completion (exact algebra, limiting regimes, and Leeb and Pötscher (2005) worst-case risk divergence): (1) *Proof details*: Assume $K \ge 1$ and $c \ge 0$ (for $c \lt 0$, $F _ {r}(c, \lambda) = 0$ and $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}] = K$ trivially). Using $(\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace)^{2} = \mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace$, expanding $\Vert\widehat{\theta} - \theta - \widehat{\theta}\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace\Vert^{2}$ yields $\Vert\widehat{\theta} - \theta\Vert^{2} + (\Vert\widehat{\theta}\Vert^{2} - 2\widehat{\theta}^{\prime}(\widehat{\theta} - \theta))\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace = \Vert\widehat{\theta} - \theta\Vert^{2} - \Vert\widehat{\theta}\Vert^{2}\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace + 2\theta^{\prime}\widehat{\theta}\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace$, and applying `Theorem 28.17` with bounded Borel $h(u) = \mathbb{1}\lbrace u \le c\rbrace$ yields $K + (2\lambda - K)F _ {K+2}(c, \lambda) - \lambda F _ {K+4}(c, \lambda)$ (Judge and Bock (1978, Theorem 3.2.1)). (2) *Limiting cases*: For fixed $c \ge 0$ as $\lambda = \Vert\theta\Vert^{2} \to \infty$, representing $Q _ {r} = \Vert Z + \mu _ {r}\Vert^{2}$ ($Z \sim \mathrm{N}(0, 𝑰 _ {r})$, $\Vert\mu _ {r}\Vert^{2} = \lambda$) gives $F _ {r}(c, \lambda) \le ℙ[\Vert Z\Vert \ge \sqrt{\lambda} - \sqrt{c}] \le 2e^{-(\sqrt{\lambda} - \sqrt{c})^{2}/(4r)}$ for $\lambda \gt c$, so $\lambda F _ {K+2}(c, \lambda) \to 0$, $\lambda F _ {K+4}(c, \lambda) \to 0$, and $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}] \to K$ (for $K = 1, c = 2$ [AIC], the exact maximum MSE is ${\approx 1.6505}$ at ${\lambda \approx 3.55}$, slightly above the text's rough ${1.5}$). (3) *Pointwise vs uniform asymptotics for BIC*: In the text's remark "As $c \to \infty$, $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}] \to \lambda$. The latter fact implies that the PMS estimator based on the BIC has $\mathrm{MSE} \to \infty$ as $n \to \infty$", note that at a *fixed* $\lambda$ in $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑰 _ {K})$, $c _ {n} = K\log n \to \infty$ sends $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}] \to \lambda \lt \infty$, whereas in an $n$-observation model $\widehat{\theta} _ {n} = \sqrt{n}\widehat{\beta} _ {n} \sim \mathrm{N}(\sqrt{n}\beta, 𝑰 _ {K})$ ($\lambda _ {n} = n\Vert\beta\Vert^{2}$), for every *fixed* $\beta \in ℝ^{K}$, $n\thinspace\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{pms,BIC}}] \to K\mathbb{1}\lbrace\beta \ne 0\rbrace$, *yet* worst-case scaled risk over $\beta \in ℝ^{K}$ diverges to $+\infty$ (Leeb and Pötscher (2005, Section 2.1); Yang (2005, Theorem 1)): evaluating at Pitman/moderate local parameters $\beta _ {n}$ with $\lambda _ {n} = n\Vert\beta _ {n}\Vert^{2} = c _ {n}/2 = \frac{K}{2}\log n$, Chebyshev's inequality on $Q _ {r} \sim \chi _ {r}^{2}(c _ {n}/2)$ ($𝔼[Q _ {r}] = r + c _ {n}/2$, $\mathop{\mathrm{var}}\nolimits[Q _ {r}] = 2r + 2c _ {n}$) gives $F _ {K+2}(c _ {n}, c _ {n}/2) \to 1$ and $F _ {K+4}(c _ {n}, c _ {n}/2) \to 1$, whence $\sup _ {\beta \in ℝ^{K}} n\thinspace\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{pms,BIC}}] \ge K + (c _ {n} - K)(1 + o(1)) - \frac{c _ {n}}{2}(1 + o(1)) = \frac{K}{2}\log n\thinspace(1 + o(1)) \to \infty$.

**Note.** In the proof in Section 28.32, $\widehat{\theta}^\ast$ denotes $\widehat{\theta} _ {\mathrm{pms}}$. Section 28.16 The MSE of Model Selection Estimators. Source passage: Ch_28/Ch_28.md, lines 873-879; proof lines 1917-1928; manuscript p. 891.

**Note (references).** (1) Judge, George G. and M. E. Bock (1978): *The Statistical Implications of Pre-Test and Stein-Rule Estimators in Econometrics*, North-Holland. · [ISBN 0-7204-0729-X](https://openlibrary.org/isbn/072040729X) (2) Leeb, Hannes and Benedikt M. Pötscher (2005): “Model selection and inference: Facts and fiction,” *Econometric Theory*, 21, 21-59. · [DOI 10.1017/s0266466605050036](https://doi.org/10.1017/s0266466605050036) (3) Yang, Yuhong (2005): “Can the strengths of AIC and BIC be shared? A conflict between model identification and regression estimation,” *Biometrika*, 92, 937-950. · [DOI 10.1093/biomet/92.4.937](https://doi.org/10.1093/biomet/92.4.937)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/NoncentralMoments.lean#L437-L505)

---

### Result (28.19 bias variance and WMSE of linear shrinkage estimator)

**Depends on:** Definition (28.2 weighted mean-squared error), Exercise 28.6

**Regime.** Estimator $\widehat{\theta}$ with mean $\theta$ and covariance matrix $𝑽$, linear shrinkage estimator $\widetilde{\theta}=(1-w)\widehat{\theta}$ with fixed scalar weight $w\in[0,1]$, and WMSE weight matrix $𝑾=𝑽^{-1}$.

**Delivers.** Exact bias $-w\theta$, covariance $(1-w)^2𝑽$, and weighted MSE $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K(1-w)^2+w^2\lambda$.

**Statement.**
The simplest shrinkage estimator takes the form $\widetilde{\theta}=(1-w) \widehat{\theta}$ for some shrinkage weight $w \in[0,1]$. Setting $w=0$ we obtain $\widetilde{\theta}=\widehat{\theta}$ (no shrinkage) and setting $w=1$ we obtain $\widetilde{\theta}=0$ (full shrinkage). It is straightforward to calculate the MSE of this estimator. Assume $\widehat{\theta} \sim(\theta, 𝑽)$. Then $\widetilde{\theta}$ has bias

$$
    \mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}]=𝔼[\widetilde{\theta}]-\theta=-w \theta, \qquad (28.21)
$$

variance

$$
    \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]=(1-w)^{2} 𝑽, \qquad (28.22)
$$

and weighted mean squared error (using the weight matrix $𝑾=𝑽^{-1}$ )

$$
    \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K(1-w)^{2}+w^{2} \lambda \qquad (28.23)
$$

where $\lambda=\theta^{\prime} 𝑽^{-1} \theta$.

**Proof.** Not proved in source. Exercise 28.6 asks the reader to verify (28.21), (28.22), and (28.23).

**Note (addendum).** Mathematical completion (omitted proof of (28.21)–(28.23)): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$, and deterministic scalar $w \in ℝ$ (`hansen_2022_probabilitystatistics :: Result (15.3 fixed-weight shrinkage risk)`). By linearity of expectation, $𝔼[\widetilde{\theta}] = 𝔼[(1 - w)\widehat{\theta}] = (1 - w)\theta$, giving $\mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}] = (1 - w)\theta - \theta = -w\theta$ (28.21). Subtracting $𝔼[\widetilde{\theta}]$ gives $\widetilde{\theta} - 𝔼[\widetilde{\theta}] = (1 - w)(\widehat{\theta} - \theta)$, so $\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] = 𝔼[(1 - w)^{2}(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}] = (1 - w)^{2}𝑽$ (28.22). Writing $\widetilde{\theta} - \theta = (1 - w)(\widehat{\theta} - \theta) - w\theta$ and using $𝔼[\widehat{\theta} - \theta] = 0$, the cross term $-2w(1 - w)\theta^{\prime}𝑽^{-1}𝔼[\widehat{\theta} - \theta]$ vanishes, yielding $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = (1 - w)^{2}\mathop{\mathrm{tr}}\nolimits(𝑽𝑽^{-1}) + (-w\theta)^{\prime}𝑽^{-1}(-w\theta) = K(1 - w)^{2} + w^{2}\lambda$ (28.23) for every $w \in ℝ$.

**Note.** The book leaves verification of (28.21)-(28.23) to Exercise 28.6, which is marked UNVERIFIED (an exercise posed without a solution). Section 28.19 Shrinkage Methods. Source passage: Ch_28/Ch_28.md, lines 960-978; manuscript p. 895-896.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L34-L57)

---

### Theorem 28.11

**Depends on:** Definition (28.2 weighted mean-squared error), Result (28.19 bias variance and WMSE of linear shrinkage estimator), Exercise 28.6

**Regime.** Estimator $\widehat{\theta}\sim(\theta,𝑽)$ with fixed-weight linear shrinkage estimator $\widetilde{\theta}=(1-w)\widehat{\theta}$ and $𝑾=𝑽^{-1}$.

**Delivers.** Range $0\lt w\lt2K/(K+\lambda)$ of WMSE dominance over $\widehat{\theta}$, oracle optimal weight $w _ 0=K/(K+\lambda)$, and minimized oracle WMSE $K\lambda/(K+\lambda)$.

**Statement.**
**Theorem 28.11** If $\widehat{\theta} \sim(\theta, 𝑽)$ and $\widetilde{\theta}=(1-w) \widehat{\theta}$ then

1. wmse $[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ if $0\lt w\lt2 K /(K+\lambda)$.
2. wmse $[\widetilde{\theta}]$ is minimized by the shrinkage weight $w _ {0}=K /(K+\lambda)$.
3. The minimized WMSE is wmse $[\widetilde{\theta}]=K \lambda /(K+\lambda)$.

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

$$
    \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K(1-w)^{2}+w^{2} \lambda \qquad (28.23)
$$

**Proof.** Not proved in source. The book says: "For the proof see Exercise 28.6."

**Note (addendum).** Mathematical completion (omitted proof of parts 1–3): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and $𝑽 \gt 0$, so $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$ and $K + \lambda \ge K \ge 1 \gt 0$ (`hansen_2022_probabilitystatistics :: Theorem 15.2`). Combining `Result (28.2 WMSE under exclusion restriction)` ($\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = K$) with (28.23) ($\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = K(1 - w)^{2} + w^{2}\lambda$): (1) over $w \in ℝ$, $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] - \mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = (K + \lambda)w^{2} - 2Kw = w((K + \lambda)w - 2K) \lt 0$ if and only if $0 \lt w \lt 2K/(K + \lambda)$ (note that when $0 \le \lambda \lt K$, $2K/(K + \lambda) \gt 1$, so within $w \in [0, 1]$ strict improvement holds on $(0, 1]$); (2) completing the square gives $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = (K + \lambda)(w - w _ {0})^{2} + \frac{K\lambda}{K + \lambda}$ where $w _ {0} = \frac{K}{K + \lambda} \in (0, 1]$, which is the unique global minimizer on $ℝ$ and on $[0, 1]$ because $K + \lambda \gt 0$; and (3) substituting $w = w _ {0}$ yields $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = \frac{K\lambda}{K + \lambda}$.

**Note.** The book defers the proof to Exercise 28.6, which is marked UNVERIFIED (an exercise posed without a solution). Result (28.19 bias variance and WMSE of linear shrinkage estimator) also rests on Exercise 28.6, which is UNVERIFIED. Section 28.19 Shrinkage Methods. Source passage: Ch_28/Ch_28.md, lines 980-984; manuscript p. 896.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L118-L142). Also: [`theorem_28_11_iff_unique`](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L88-L116), [`theorem_28_11`](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L59-L86)

---

### Definition (28.19 Stein-Rule estimator)

**Depends on:** Definition (28.2 weighted mean-squared error)

**Statement.**
To construct the optimal shrinkage weight we need the unknown $\lambda$. An unbiased estimator is $\widehat{\lambda}=$ $\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}-K$ (see Exercise 28.7) implying the shrinkage weight

$$
    \widehat{w}=\frac{K}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}} . \qquad (28.24)
$$

Replacing $K$ with a free parameter $c$ (which we call the shrinkage coefficient) we obtain

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (28.25)
$$

This is often called a **Stein-Rule** estimator.

**Note (addendum).** Mathematical completion: Requires $𝑽 \gt 0$ and $\widehat{\theta} \ne 0$ so $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \gt 0$; whenever $\widehat{\theta}$ has an absolutely continuous distribution on $ℝ^{K}$ (such as $\mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$), $ℙ[\widehat{\theta} = 0] = 0$, and setting $\widetilde{\theta} := 0$ at $\widehat{\theta} = 0$ defines a Borel-measurable estimator everywhere on $ℝ^{K}$ (`hansen_2022_probabilitystatistics :: Definition (15.3 Stein-Rule estimators)`). Note that unbiasedness $𝔼[\widehat{\lambda}] = \lambda$ for $\widehat{\lambda} = \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} - K$ requires only $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ (`Example (28.2 stylized exclusion-restriction selection)`), and substituting $\widehat{\lambda}$ into $w _ {0} = K/(K + \lambda)$ produces $\widehat{w} = K/(\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}) \gt 1$ whenever $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K$.

**Note.** Defines the plug-in shrinkage weight $\widehat{w}=K/(\widehat{\theta}'𝑽^{-1}\widehat{\theta})$ (28.24) and the general Stein-Rule shrinkage estimator $\widetilde{\theta}=(1-c/(\widehat{\theta}'𝑽^{-1}\widehat{\theta}))\widehat{\theta}$ (28.25) with shrinkage constant $c$. Section 28.19 Shrinkage Methods. Source passage: Ch_28/Ch_28.md, lines 990-1002; manuscript p. 896.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 28.12

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.19 Stein-Rule estimator), hansen_2022_probabilitystatistics :: Theorem 15.3

**Regime.** Exact finite-sample normal estimator $\widehat{\theta}\sim\mathrm{N}(\theta,𝑽)$ of dimension $K\gt2$, Stein-Rule estimator $\widetilde{\theta}$ in (28.25), and $𝑾=𝑽^{-1}$.

**Delivers.** Uniform WMSE dominance $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ for $0\lt c\lt2(K-2)$, optimal constant $c=K-2$, and exact WMSE $K-(K-2)^2𝔼[Q _ K^{-1}]$ with $Q _ K\sim\chi _ K^2(\lambda)$.

**Statement.**
**Theorem 28.12** Assume that $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽), \widetilde{\theta}$ is defined in (28.25), and $K\gt2$.

1. If $0\lt c\lt2(K-2)$ then wmse $[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$.
2. The WMSE is minimized by setting $c=K-2$ and equals

$$
    \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K-(K-2)^{2} 𝔼\left[Q _ {K}^{-1}\right]
$$

where $Q _ {K} \sim \chi _ {K}^{2}(\lambda)$.

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (28.25)
$$

**Proof.** Not proved in source. The book says: "See Theorem 15.3 of Probability and Statistics for Economists."

**Note (addendum).** Mathematical completion (complete regularized Stein's Lemma proof of James and Stein (1961) and general weight-matrix $𝑾$ extension): Assume $𝑽 \gt 0$ and $K \gt 2$ ($K \ge 3$), and set $Z := 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ ($\mu = 𝑽^{-1/2}\theta$, $\lambda = \Vert\mu\Vert^{2} = \theta^{\prime}𝑽^{-1}\theta$) so $Q _ {K} := \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = \Vert Z\Vert^{2} \sim \chi _ {K}^{2}(\lambda)$ (`hansen_2022_probabilitystatistics :: Theorem 15.3`; Tsybakov (2009, Theorem 3.3)). (1) *Sharpness of* $K \gt 2$: Since the Gaussian density $\phi(z - \mu)$ is bounded and strictly positive at $z = 0$, in spherical coordinates ($dz = r^{K-1}\thinspace d\sigma\thinspace dr$) $𝔼[Q _ {K}^{-1}] = 𝔼[\Vert Z\Vert^{-2}]$ is finite if and only if $\int _ {0}^{1}r^{K-3}\thinspace dr \lt \infty$, i.e. $K \gt 2$ (for $K \in \lbrace1, 2\rbrace$ and $c \ne 0$, $𝔼[Q _ {K}^{-1}] = +\infty$ and $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = +\infty$; for $K \gt 2$, Poisson-mixture integration `hansen_2022_probabilitystatistics :: Theorem 15.5` gives $0 \lt \frac{e^{-\lambda/2}}{K - 2} \le 𝔼[Q _ {K}^{-1}] = \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!(K + 2i - 2)} \le \frac{1}{K - 2} \lt \infty$). (2) *Regularized Stein's Lemma derivation*: Expanding $(\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta) = \Vert Z - \mu - cZ/\Vert Z\Vert^{2}\Vert^{2} = \Vert Z - \mu\Vert^{2} + c^{2}\Vert Z\Vert^{-2} - 2c\frac{Z^{\prime}(Z - \mu)}{\Vert Z\Vert^{2}}$, Cauchy–Schwarz gives $𝔼[\Vert Z\Vert^{-1}\Vert Z - \mu\Vert] \le (𝔼[Q _ {K}^{-1}]K)^{1/2} \lt \infty$. To bypass the origin pole of $z/\Vert z\Vert^{2}$, define $g _ {\epsilon}(z) := z/(\Vert z\Vert^{2} + \epsilon) \in C^{\infty}(ℝ^{K})$ (${\epsilon \gt 0}$), which is bounded with bounded Jacobian $Dg _ {\epsilon}(z) = (\Vert z\Vert^{2} + \epsilon)^{-1}𝑰 _ {K} - 2(\Vert z\Vert^{2} + \epsilon)^{-2}zz^{\prime}$. Coordinatewise integration by parts against $\phi(z - \mu)$ (Stein (1981, Lemma 1); `hansen_2022_probabilitystatistics :: Theorem 15.4`) gives $𝔼[g _ {\epsilon}(Z)^{\prime}(Z - \mu)] = 𝔼[\mathop{\mathrm{tr}}\nolimits(Dg _ {\epsilon}(Z))] = 𝔼[\frac{K(\Vert Z\Vert^{2} + \epsilon) - 2\Vert Z\Vert^{2}}{(\Vert Z\Vert^{2} + \epsilon)^{2}}]$. Since $\vert g _ {\epsilon}(Z)^{\prime}(Z - \mu)\vert \le \Vert Z\Vert^{-1}\Vert Z - \mu\Vert \in L^{1}$ and $\vert\mathop{\mathrm{tr}}\nolimits(Dg _ {\epsilon}(Z))\vert \le (K + 2)\Vert Z\Vert^{-2} \in L^{1}$, Dominated Convergence as ${\epsilon \downarrow 0}$ yields $𝔼[\frac{Z^{\prime}(Z - \mu)}{\Vert Z\Vert^{2}}] = (K - 2)𝔼[Q _ {K}^{-1}]$. Hence $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = K - c(2(K - 2) - c)𝔼[Q _ {K}^{-1}]$, which is strictly $\lt K$ iff $0 \lt c \lt 2(K - 2)$ and uniquely minimized at $c = K - 2$ with minimum $K - (K - 2)^{2}𝔼[Q _ {K}^{-1}]$. (3) *General weight matrix* $𝑾 \gt 0$ (Bock (1975, Theorem 2); Hansen (2016, Theorem 1)): Under arbitrary quadratic loss $(\widetilde{\theta} - \theta)^{\prime}𝑾(\widetilde{\theta} - \theta)$, applying Stein's Lemma to $g _ {\epsilon}(z) = 𝑽^{1/2}𝑾𝑽^{1/2}z/(\Vert z\Vert^{2} + \epsilon)$ and `Result (Quadratic Inequality B.18)` ($z^{\prime}𝑽^{1/2}𝑾𝑽^{1/2}z \le \lambda _ {\max}(𝑽𝑾)\Vert z\Vert^{2}$) yields $\mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widetilde{\theta}] - \mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widehat{\theta}] = 𝔼[\frac{(c^{2} + 4c)Z^{\prime}𝑽^{1/2}𝑾𝑽^{1/2}Z - 2c\mathop{\mathrm{tr}}\nolimits(𝑽𝑾)\Vert Z\Vert^{2}}{\Vert Z\Vert^{4}}] \le c[(c + 4)\lambda _ {\max}(𝑽𝑾) - 2\mathop{\mathrm{tr}}\nolimits(𝑽𝑾)]𝔼[Q _ {K}^{-1}] \lt 0$ whenever the effective dimension satisfies $d _ {\mathrm{eff}}(𝑽𝑾) := \mathop{\mathrm{tr}}\nolimits(𝑽𝑾)/\lambda _ {\max}(𝑽𝑾) \gt 2$ and $0 \lt c \lt 2(d _ {\mathrm{eff}}(𝑽𝑾) - 2)$.

**Note.** Section 28.20 James-Stein Shrinkage Estimator. Source passage: Ch_28/Ch_28.md, lines 1010-1017; manuscript p. 896.

**Note (references).** (1) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (2) Hansen, Bruce E. (2016): “Efficient shrinkage in parametric models,” *Journal of Econometrics*, 190, 115-132. · [DOI 10.1016/j.jeconom.2015.09.003](https://doi.org/10.1016/j.jeconom.2015.09.003) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) James, William and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (5) Stein, Charles M. (1981): “Estimation of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 9, 1135-1151. · [DOI 10.1214/aos/1176345632](https://doi.org/10.1214/aos/1176345632) (6) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L193-L211). Also: [`theorem_28_12`](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L156-L191)

---

[Previous part](part_04.md) · [Next part](part_06.md)
