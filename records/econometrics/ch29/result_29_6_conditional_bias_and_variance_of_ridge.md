[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.6 conditional bias and variance of ridge)

**Depends on:** Definition (29.5 ridge regression estimator), Exercise 29.3

**Regime.** Random sampling; linear regression model Y = X'beta + e with E[e &#124; X] = 0, conditional variance sigma^2(X) = E[e^2 &#124; X], and fixed lambda > 0.

**Delivers.** Exact conditional bias vector and conditional covariance matrix of the ridge regression estimator given X.

**Statement.**
Under the assumptions of the linear regression model it is straightforward to calculate the exact bias and variance of the ridge regression estimator. Take the linear regression model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0 .
    \end{aligned}
$$

The bias of the ridge estimator with fixed $\lambda$ is

$$
    \mathop{\mathrm{bias}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=-\lambda\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \beta . \qquad (29.8)
$$

Under random sampling its covariance matrix is

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.9)
$$

where $𝑫=\mathop{\mathrm{diag}}\nolimits\left\lbrace\sigma^{2}\left(X _ {1}\right), \ldots, \sigma^{2}\left(X _ {n}\right)\right\rbrace$ and $\sigma^{2}(X)=𝔼\left[e^{2} \mid X\right]$. For a derivation of (29.8) and (29.9) see Exercise 29.3. Under cluster or serial dependence the central component modifies in the standard way.

**Proof.** Not proved in source. The book says: "For a derivation of (29.8) and (29.9) see Exercise 29.3."

**Note (addendum).** Mathematical completion (omitted proof of conditional ridge bias and covariance): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent across $i = 1, \dots, n$ with $Y _ {i} = X _ {i}^{\prime}\beta + e _ {i}$, $𝔼[\vert e _ {i}\vert \mid X _ {i}] \lt \infty$, $𝔼[e _ {i} \mid X _ {i}] = 0$ a.s. (for (29.8)), additionally $\sigma^{2}(X _ {i}) := 𝔼[e _ {i}^{2} \mid X _ {i}] \lt \infty$ a.s. (for (29.9)), and ${\lambda \gt 0}$ deterministic (or $\sigma(𝑿)$-measurable; both formulas hold for arbitrary $p$, including $p \gt n$). *Proof*: Set $𝑨 _ {\lambda} := 𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p} \gt 0$. Substituting $𝒀 = 𝑿\beta + 𝒆$ and $𝑿^{\prime}𝑿 = 𝑨 _ {\lambda} - \lambda 𝑰 _ {p}$ gives $\widehat{\beta} _ {\mathrm{ridge}} = 𝑨 _ {\lambda}^{-1}𝑿^{\prime}𝑿\beta + 𝑨 _ {\lambda}^{-1}𝑿^{\prime}𝒆 = \beta - \lambda 𝑨 _ {\lambda}^{-1}\beta + 𝑨 _ {\lambda}^{-1}𝑿^{\prime}𝒆$. Mutual independence across $i = 1, \dots, n$ implies $𝔼[e _ {i} \mid 𝑿] = 𝔼[e _ {i} \mid X _ {i}] = 0$ a.s., so $\sigma(𝑿)$-linearity of conditional expectation yields $𝔼[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿] = \beta - \lambda 𝑨 _ {\lambda}^{-1}\beta$ and hence $\mathop{\mathrm{bias}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿] = -\lambda(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}\beta$, proving (29.8). Next, $\widehat{\beta} _ {\mathrm{ridge}} - 𝔼[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿] = 𝑨 _ {\lambda}^{-1}𝑿^{\prime}𝒆$; by cross-sectional independence, for $i \ne j$, $𝔼[e _ {i}e _ {j} \mid 𝑿] = 𝔼[e _ {i} \mid X _ {i}]𝔼[e _ {j} \mid X _ {j}] = 0$ a.s., while for $i = j$, $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma^{2}(X _ {i})$ a.s., so $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = 𝑫$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿] = 𝑨 _ {\lambda}^{-1}𝑿^{\prime}𝔼[𝒆𝒆^{\prime} \mid 𝑿]𝑿𝑨 _ {\lambda}^{-1} = (𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}(𝑿^{\prime}𝑫𝑿)(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}$, proving (29.9) (with $𝑫$ replaced by $\Omega(𝑿) := 𝔼[𝒆𝒆^{\prime} \mid 𝑿]$ under clustering or serial correlation provided $𝔼[𝒆 \mid 𝑿] = 0$). Both cross-sectional strict exogeneity $𝔼[𝒆 \mid 𝑿] = 0$ and $𝒀$-independence of $\lambda$ are essential: if $\lambda = \lambda _ {\mathrm{cv}}(𝒀, 𝑿)$ is data-driven, $\widehat{\beta} _ {\mathrm{ridge}}(\lambda _ {\mathrm{cv}})$ is nonlinear in $𝒀$ and neither (29.8) nor (29.9) holds.

**Note.** The book defers the derivation to Exercise 29.3, which is marked UNVERIFIED (an exercise posed without a solution). Section 29.6 Statistical Properties of Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 241-262; manuscript p. 928.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/RidgeMoments.lean#L10-L62)
