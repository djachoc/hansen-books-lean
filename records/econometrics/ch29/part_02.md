[Econometrics: records](../README.md) / [`ch29`](../ch29.md) / part 2 of 6

### Theorem 29.1

**Depends on:** Definition (29.5 group-penalized ridge regression), Definition (29.5 cross-validation ridge estimator), Exercise 29.1

**Regime.** Deterministic; linear sample with invertible X'X + Lambda and non-unit ridge leverages.

**Delivers.** Exact algebraic formula expressing leave-one-out ridge prediction errors in terms of full-sample ridge residuals.

**Statement.**
**Theorem 29.1** The leave-one-out ridge regression prediction errors are

$$
    \widetilde{e} _ {i}(\lambda)=\left(1-X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1} X _ {i}\right)^{-1} \widehat{e} _ {i}(\lambda) \qquad (29.6)
$$

where $\widehat{e} _ {i}(\lambda)=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\text {ridge }}(\lambda)$ are the ridge regression residuals.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 29.1."

**Note (addendum).** Mathematical completion (omitted proof of leave-one-out ridge prediction error formula): Correcting $\sum _ {j \ne i} X _ {j}Y _ {i}$ to $\sum _ {j \ne i} X _ {j}Y _ {j}$, assume $𝑨 := 𝑿^{\prime}𝑿 + \Lambda \gt 0$ and $h _ {ii}(\lambda) := X _ {i}^{\prime}𝑨^{-1}X _ {i} \lt 1$ (equivalently $𝑨 _ {-i} := 𝑨 - X _ {i}X _ {i}^{\prime} \gt 0$; both hold automatically for *every* $𝑿 \in ℝ^{n \times p}$ whenever ${\Lambda \gt 0}$ strictly, since $𝑨 \ge 𝑨 _ {-i} \ge \Lambda \gt 0$ and the Sherman–Morrison formula (`Result (A.6 Sherman-Morrison formula)`; Horn and Johnson (2012, Section 0.7.4)) gives $(𝑨 - X _ {i}X _ {i}^{\prime})^{-1} = 𝑨^{-1} + (1 - h _ {ii}(\lambda))^{-1}𝑨^{-1}X _ {i}X _ {i}^{\prime}𝑨^{-1}$ with $1 - h _ {ii}(\lambda) = (1 + X _ {i}^{\prime}𝑨 _ {-i}^{-1}X _ {i})^{-1} \in (0, 1]$). *Proof*: Premultiplying the leave-one-out normal equations $𝑨 _ {-i}\widehat{\beta} _ {-i}(\lambda) = 𝑿^{\prime}𝒀 - X _ {i}Y _ {i}$ by $𝑨^{-1}$ and substituting $𝑨 _ {-i} = 𝑨 - X _ {i}X _ {i}^{\prime}$ yields $\widehat{\beta} _ {-i}(\lambda) - 𝑨^{-1}X _ {i}X _ {i}^{\prime}\widehat{\beta} _ {-i}(\lambda) = 𝑨^{-1}𝑿^{\prime}𝒀 - 𝑨^{-1}X _ {i}Y _ {i} = \widehat{\beta} _ {\mathrm{ridge}}(\lambda) - 𝑨^{-1}X _ {i}Y _ {i}$. Rearranging gives the exact coefficient-deletion identity $\widehat{\beta} _ {-i}(\lambda) = \widehat{\beta} _ {\mathrm{ridge}}(\lambda) - 𝑨^{-1}X _ {i}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {-i}(\lambda)) = \widehat{\beta} _ {\mathrm{ridge}}(\lambda) - 𝑨^{-1}X _ {i}\widetilde{e} _ {i}(\lambda)$ (matching `Theorem 3.7`). Premultiplying by $X _ {i}^{\prime}$ and subtracting from $Y _ {i}$ yields $\widetilde{e} _ {i}(\lambda) = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {-i}(\lambda) = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {\mathrm{ridge}}(\lambda) + X _ {i}^{\prime}𝑨^{-1}X _ {i}\widetilde{e} _ {i}(\lambda) = \widehat{e} _ {i}(\lambda) + h _ {ii}(\lambda)\widetilde{e} _ {i}(\lambda)$, so $(1 - h _ {ii}(\lambda))\widetilde{e} _ {i}(\lambda) = \widehat{e} _ {i}(\lambda)$, and dividing by $1 - h _ {ii}(\lambda) \gt 0$ proves (29.6). When $\Lambda$ leaves a group unpenalized ($\lambda _ {1} = 0$), $h _ {ii}(\lambda) \lt 1$ cannot be dropped: for $n = p = 2$, $X _ {1} = (1, 0)^{\prime}, X _ {2} = (0, 1)^{\prime}$, and $\Lambda = \mathop{\mathrm{diag}}\nolimits(0, 1)$, $𝑨 = \mathop{\mathrm{diag}}\nolimits(1, 2) \gt 0$ yet $h _ {11}(\lambda) = 1$ and $𝑨 _ {-1} = \mathop{\mathrm{diag}}\nolimits(0, 2)$ is singular.

**Note.** The book defers the proof to Exercise 29.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 217-223; manuscript p. 927.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/RidgeLeaveOneOut.lean#L104-L119). Also: [`theorem_29_1`](../../../lean/Hansen_METRICS/Ch29/RidgeLeaveOneOut.lean#L76-L102)

---

### Definition (29.5 Mallows ridge criterion)

**Depends on:** Definition (29.5 group-penalized ridge regression)

**Statement.**
An alternative method for selection of $\lambda$ is to minimize the Mallows criterion which equals

$$
    C(\lambda)=\sum _ {i=1}^{n} \widehat{e} _ {i}(\lambda)^{2}+2 \widehat{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1}\left(𝑿^{\prime} 𝑿\right)\right) . \qquad (29.7)
$$

where $\widehat{\sigma}^{2}$ is the variance estimator from least squares estimation. For a derivation of (29.7) see Exercise 29.2. The Mallows-selected ridge parameter $\lambda _ {\mathrm{m}}$ minimizes $C(\lambda)$. The Mallows-selected ridge estimator is calculated using $\lambda _ {\mathrm{m}}$. Li (1986) showed that in the normal regression model the ridge estimator with the Mallows-selected ridge parameter is asymptotically equivalent to the infeasible best ridge parameter in terms of regression fit. I am unaware of a similar optimality result for cross-validated-selected ridge estimation.

**Note (addendum).** Mathematical completion: Well-posedness of (29.7) requires $𝑿^{\prime}𝑿 + \Lambda \gt 0$ and—crucially for high-dimensional $\text{applications—}n \gt \mathop{\mathrm{rank}}\nolimits(𝑿) = p$ whenever $\widehat{\sigma}^{2}$ is the full-model least squares variance estimator: if $p \ge n$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = n$, OLS interpolates $𝒀$ exactly ($\widehat{𝒆} _ {\mathrm{ols}} = 0$), forcing $\widehat{\sigma}^{2} = 0$ so the complexity penalty in (29.7) vanishes! For $\Lambda = \lambda 𝑰 _ {p}$ (${\lambda \gt 0}$), the effective degrees of freedom $\mathop{\mathrm{df}}\nolimits(\lambda) := \mathop{\mathrm{tr}}\nolimits((𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}𝑿^{\prime}𝑿) = \sum _ {j=1}^{r} \frac{d _ {j}^{2}}{d _ {j}^{2} + \lambda} \in (0, r]$ ($r = \mathop{\mathrm{rank}}\nolimits(𝑿){}$) is strictly decreasing in $\lambda$. Note also that Li (1986, Theorem 2.1) establishes asymptotic loss efficiency $\frac{\Vert 𝑿\widehat{\beta}(\lambda _ {\mathrm{m}}) - 𝑿\beta\Vert _ {2}^{2}}{\inf _ {\lambda \ge 0}\Vert 𝑿\widehat{\beta}(\lambda) - 𝑿\beta\Vert _ {2}^{2}} \xrightarrow{p} 1$ (and Li (1987, Theorem 3.2) proves the analogous optimality for generalized cross-validation) under homoskedastic errors and the divergence condition $\inf _ {\lambda \ge 0} 𝔼[\Vert 𝑿\widehat{\beta}(\lambda) - 𝑿\beta\Vert _ {2}^{2} \mid 𝑿] \to \infty$ as $n \to \infty$.

**Note.** The passage notes that Exercise 29.2 (UNVERIFIED) derives (29.7) as the Mallows criterion for ridge regression and cites Li (1986) for asymptotic optimality in the normal regression model. Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 227-233; manuscript p. 927-928.

**Note (references).** (1) Li, Ker-Chau (1986): “Asymptotic optimality of $C _ L$ and generalized cross-validation in ridge regression with application to spline smoothing,” *Annals of Statistics*, 14, 1101-1112. · [DOI 10.1214/aos/1176350052](https://doi.org/10.1214/aos/1176350052) (2) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486)

---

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

---

### Definition (29.6 conditional MSE matrix)

**Depends on:** none

**Statement.**
We can measure estimation efficiency by the mean squared error (MSE) matrix

$$
    \mathop{\mathrm{mse}}\nolimits[\widehat{\beta} \mid 𝑿]=𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} \mid 𝑿\right] .
$$

Define $\underline{\sigma}^{2}=\min _ {x \in 𝒳} \sigma^{2}(x)$ where $𝒳$ is the support of $X$.

**Note (addendum).** Mathematical completion: Well-posedness of $\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} \mid 𝑿]$ requires $𝔼[\Vert\widehat{\beta}\Vert _ {2}^{2} \mid 𝑿] \lt \infty$ a.s., under which $\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] + \mathop{\mathrm{bias}}\nolimits[\widehat{\beta} \mid 𝑿]\mathop{\mathrm{bias}}\nolimits[\widehat{\beta} \mid 𝑿]^{\prime} \ge 0$ (`hansen_2022_probabilitystatistics :: Result (15.2 weighted bias-variance decomposition)`). In matrix inequalities such as `Theorem 29.2`, $𝑴 _ {1} \lt 𝑴 _ {2}$ denotes the strict Loewner order ($𝑴 _ {2} - 𝑴 _ {1}$ symmetric positive definite), which is equivalent to $c^{\prime}𝑴 _ {1}c \lt c^{\prime}𝑴 _ {2}c$ for every $c \in ℝ^{p} \setminus \lbrace0\rbrace$ (and implies $\mathop{\mathrm{tr}}\nolimits(𝑾𝑴 _ {1}) \lt \mathop{\mathrm{tr}}\nolimits(𝑾𝑴 _ {2})$ for every nonzero symmetric $𝑾 \ge 0$). Also write $\underline{\sigma}^{2} := \inf _ {x \in 𝒳} \sigma^{2}(x)$ (or $\min _ {1 \le i \le n} \sigma^{2}(X _ {i})$ conditional on $𝑿$), since $\sigma^{2}(\cdot)$ need not attain a minimum on a non-compact support $𝒳$.

**Note.** Section 29.6 Statistical Properties of Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 264-270; manuscript p. 928.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 29.2

**Depends on:** Definition (29.5 ridge regression estimator), Result (29.6 conditional bias and variance of ridge), Definition (29.6 conditional MSE matrix)

**Regime.** Random sampling; linear regression model with E[e &#124; X] = 0, full-rank X'X, positive minimum conditional error variance sigma-bar_lower^2 > 0, and 0 < lambda < 2 sigma-bar_lower^2 / (beta'beta).

**Delivers.** Strict matrix mean squared error dominance of ridge regression over ordinary least squares conditional on X.

**Statement.**
**Theorem 29.2** In the linear regression model, if $0\lt\lambda\lt2 \underline{\sigma}^{2} / \beta^{\prime} \beta$,

$$
    \mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]\lt\mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ols }} \mid 𝑿\right] .
$$

**Referenced equations:**

$$
    \mathop{\mathrm{bias}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=-\lambda\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \beta . \qquad (29.8)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.9)
$$

**Proof.**
Combining (29.8) and (29.9) we find that

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right] & =\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]+\text { bias }\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right] \text { bias }\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]^{\prime} \cr
    & =\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿+\lambda^{2} \beta \beta^{\prime}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}
    \end{aligned}
$$

The MSE of the least squares estimator is

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿\right] & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿+\lambda\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)+\lambda\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\right. \cr
    & \left.+\lambda^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \cr
    & \geq\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿+\lambda\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)+\lambda\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} .
    \end{aligned}
$$

Their difference is

$$
    \mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ols }} \mid 𝑿\right]-\mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right] \geq \lambda\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} 𝑨\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.28)
$$

where

$$
    𝑨=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)+\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}-\lambda \beta \beta^{\prime} .
$$

The right-hand-side of (29.28) is positive definite if $𝑨\gt0$. Its smallest eigenvalue satisfies

$$
    \lambda _ {\min }(𝑨)=2 \min _ {\alpha^{\prime} \alpha=1} \alpha^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1 / 2}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1 / 2} \alpha-\lambda \beta^{\prime} \beta \geq 2 \min _ {h^{\prime} h=1} h^{\prime} 𝑫 h-\lambda \beta^{\prime} \beta=2 \underline{\sigma}^{2}-\lambda \beta^{\prime} \beta
$$

which is strictly positive when $0\lt\lambda\lt2 \underline{\sigma}^{2} / \beta^{\prime} \beta$ as assumed. This shows that (29.28) is positive definite.

**Note (addendum).** Mathematical completion (heteroskedastic matrix-commutativity gap, counterexample, and exact homoskedastic and trace-MSE repairs): First, comparing with $\widehat{\beta} _ {\mathrm{ols}}$ implicitly requires $n \ge p$, $𝑸 := 𝑿^{\prime}𝑿 \gt 0$, independent sampling with $𝔼[e _ {i} \mid X _ {i}] = 0$ and $\underline{\sigma}^{2} = \inf _ {x \in 𝒳} \sigma^{2}(x) \gt 0$, and ${\beta \ne 0}$ in the ratio $2\underline{\sigma}^{2}/\beta^{\prime}\beta$ (when $\beta = 0$, the upper bound is $+\infty$). Second, in line 989 of the printed proof, writing $\lambda _ {\min}(𝑨) = 2\min _ {\alpha^{\prime}\alpha=1}\alpha^{\prime}𝑸^{-1/2}𝑾𝑸^{-1/2}\alpha - \lambda\beta^{\prime}\beta$ ($𝑾 := 𝑿^{\prime}𝑫𝑿$) conflates the asymmetric Jordan quadratic form $\alpha^{\prime}(𝑸^{-1}𝑾 + 𝑾𝑸^{-1})\alpha = 2\alpha^{\prime}𝑸^{-1}𝑾\alpha$ with the symmetric sandwich $2\alpha^{\prime}𝑸^{-1/2}𝑾𝑸^{-1/2}\alpha$: when $𝑸$ and $𝑾$ do *not* commute under conditional heteroskedasticity, $𝑸^{-1}𝑾 + 𝑾𝑸^{-1}$ can have strictly *negative* eigenvalues, falsifying Loewner matrix dominance! *Explicit counterexample*: take $n = p = 2$, $𝑿 = \bigl[\substack{1\cr 0}\mkern4mu \substack{1\cr 1/10}\bigr]$, $𝑫 = \mathop{\mathrm{diag}}\nolimits(100, 1)$ ($\underline{\sigma}^{2} = 1$), $\beta = (1, 0)^{\prime}$ ($2\underline{\sigma}^{2}/\beta^{\prime}\beta = 2$), and $\lambda = 0.01 \in (0, 2)$; then $\lambda _ {\min}(𝑸^{-1}𝑾 + 𝑾𝑸^{-1}) \approx -39.01 \lt 0$ and $\lambda _ {\min}(\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿] - \mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿]) \approx -4.34 \lt 0$. *Two exact Lean-4-valid formulations*: (1) *Loewner matrix MSE dominance under homoskedasticity* (Theobald (1974, Theorem 2))—or more generally whenever $\lambda _ {\min}(𝑸^{-1}𝑾 + 𝑾𝑸^{-1}) =: 2c _ {0} \gt 0$ with $0 \lt \lambda \lt 2c _ {0}/\beta^{\prime}\beta$: when $𝑫 = \sigma^{2}𝑰 _ {n}$ ($\sigma^{2} \gt 0$), $𝑾 = \sigma^{2}𝑸$ commutes with $𝑸$, so $𝑸^{-1}𝑾 + 𝑾𝑸^{-1} = 2\sigma^{2}𝑰 _ {p}$ and Weyl's inequality gives $\lambda _ {\min}(𝑨) = 2\sigma^{2} - \lambda\beta^{\prime}\beta \gt 0$ for all $0 \lt \lambda \lt 2\sigma^{2}/\beta^{\prime}\beta$, establishing $\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿] \lt \mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿]$. (2) *Scalar Euclidean trace-MSE dominance under arbitrary heteroskedasticity with* $\underline{\sigma}^{2} \gt 0$ (extending Hoerl and Kennard (1970, Theorem 4.3)): for $R(\lambda) := \mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}}(\lambda) \mid 𝑿]) = 𝔼[\Vert\widehat{\beta} _ {\mathrm{ridge}}(\lambda) - \beta\Vert _ {2}^{2} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits((𝑸 + \lambda 𝑰 _ {p})^{-2}(𝑾 + \lambda^{2}\beta\beta^{\prime}))$, cyclic trace invariance gives $R^{\prime}(0^{+}) = -2\mathop{\mathrm{tr}}\nolimits(𝑸^{-3}𝑾) = -2\mathop{\mathrm{tr}}\nolimits(𝑸^{-3/2}𝑾𝑸^{-3/2}) \le -2\underline{\sigma}^{2}\mathop{\mathrm{tr}}\nolimits(𝑸^{-2}) \lt 0$ (and under homoskedasticity $𝑸 = 𝑯^{\prime}\mathop{\mathrm{diag}}\nolimits(r _ {1}, \dots, r _ {p})𝑯$ with $\theta = 𝑯\beta$, $R^{\prime}(\lambda) = 2\sum _ {j=1}^{p}\frac{r _ {j}(\lambda\theta _ {j}^{2} - \sigma^{2})}{(r _ {j} + \lambda)^{3}} \lt 0$ for all $0 \lt \lambda \lt \sigma^{2}/\max _ {1 \le j \le p}\theta _ {j}^{2}$, Hoerl and Kennard (1970, Theorem 4.3)), so there always exists $\lambda^{\ast} \gt 0$ such that $R(\lambda) \lt R(0) = 𝔼[\Vert\widehat{\beta} _ {\mathrm{ols}} - \beta\Vert _ {2}^{2} \mid 𝑿]$ for all $\lambda \in (0, \lambda^{\ast})$.

**Note.** The proof combines the conditional bias and covariance formulas (29.8)–(29.9), whose derivation is deferred to Exercise 29.3 (UNVERIFIED). Section 29.6 Statistical Properties of Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 272-276; proof lines 953-992; manuscript p. 928.

**Note (references).** (1) Hoerl, Arthur E. and Robert W. Kennard (1970): “Ridge regression: Biased estimation for nonorthogonal problems,” *Technometrics*, 12, 55-67. · [DOI 10.1080/00401706.1970.10488634](https://doi.org/10.1080/00401706.1970.10488634) (2) Theobald, C. M. (1974): “Generalizations of mean square error applied to ridge regression,” *Journal of the Royal Statistical Society, Series B*, 36, 103-106. · [DOI 10.1111/j.2517-6161.1974.tb00990.x](https://doi.org/10.1111/j.2517-6161.1974.tb00990.x)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/RidgeMSE.lean#L35-L89)

---

### Definition (29.6 ridge covariance matrix estimators)

**Depends on:** Definition (29.5 ridge regression estimator), Definition (29.5 cross-validation ridge estimator)

**Statement.**
Given (29.9) it is straightforward to construct estimators of $V _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]$. I suggest the HC3 analog

$$
    \widetilde{V} _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widetilde{e} _ {i}(\lambda)^{2}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.10)
$$

where $\widetilde{e} _ {i}(\lambda)$ are the ridge regression prediction errors (29.6). Alternatively, the ridge regression residuals $\widehat{e} _ {i}(\lambda)$ can be used but it is unclear how to make an appropriate degree-of-freedom correction. Under clustering or serial dependence the central component of $\widetilde{V} _ {\widehat{\beta}}$ can be modified as usual. If the regressors are highly sparse (as in a sparse dummy variable regression) it may be prudent to use the homoskedastic estimator

$$
    \widetilde{V} _ {\widehat{\beta}}^{0}=\widetilde{\sigma}^{2}(\lambda)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}
$$

with $\widetilde{\sigma}^{2}(\lambda)=n^{-1} \sum _ {i=1}^{n} \widetilde{e} _ {i}(\lambda)^{2}$.

**Referenced equations:**

$$
    \widetilde{e} _ {i}(\lambda)=\left(1-X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1} X _ {i}\right)^{-1} \widehat{e} _ {i}(\lambda) \qquad (29.6)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.9)
$$

**Note (addendum).** Mathematical completion: For any fixed ${\lambda \gt 0}$, $h _ {ii}(\lambda) = X _ {i}^{\prime}(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}X _ {i} \in [0, 1)$ for all $i = 1, \dots, n$ (`Theorem 29.1`, even when $p \gt n$, avoiding the $h _ {i i} = 1$ singularity that can afflict OLS HC3), so $\widetilde{e} _ {i}(\lambda)$ is always finite and both $\widetilde{V} _ {\widehat{\beta}}$ and $\widetilde{V} _ {\widehat{\beta}}^{0}$ are symmetric positive semidefinite (${\ge 0}$) in finite samples. Regarding the subsequent undersmoothing remark: writing $\widehat{\beta} _ {\mathrm{ridge}} - \beta = (\widehat{\beta} _ {\mathrm{ridge}} - \beta^{\ast}) + \mathop{\mathrm{bias}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿]$ with $\beta^{\ast} = (𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}𝑿^{\prime}𝑿\beta$, for fixed $p$ and $n^{-1}𝑿^{\prime}𝑿 \xrightarrow{p} 𝑸 \gt 0$, $\sqrt{n}\thinspace\mathop{\mathrm{bias}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿] = -(\lambda/\sqrt{n})(n^{-1}𝑿^{\prime}𝑿 + (\lambda/n)𝑰 _ {p})^{-1}\beta = o _ {p}(1)$ iff $\lambda = o(\sqrt{n})$, under which $(\widetilde{V} _ {\widehat{\beta}})^{-1/2}(\widehat{\beta} _ {\mathrm{ridge}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {p})$.

**Note.** Section 29.6 Statistical Properties of Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 282-294; manuscript p. 929.

---

### Definition (29.8 Lasso estimator)

**Depends on:** Definition (29.4 vector p-norms and 0-norm)

**Statement.**
In the previous section we learned that ridge regression minimizes the sum of squared errors plus a 2-norm penalty on the coefficient vector. Model selection (e.g. Mallows) minimizes the sum of squared errors plus the 0-norm penalty (the number of non-zero coefficients). An intermediate case uses the 1-norm penalty. This was proposed by Tibshirani (1996) and is known as the **Lasso** (for **Least Absolute Shrinkage and Selection Operator**). The least squares criterion with a 1-norm penalty is

$$
    \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)=(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda \sum _ {j=1}^{p}\left\vert\beta _ {j}\right\vert=\Vert 𝒀-𝑿 \beta\Vert _ {2}^{2}+\lambda\Vert\beta\Vert _ {1} .
$$

The Lasso estimator is its minimizer

$$
    \widehat{\beta} _ {\text {Lasso }}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) .
$$

Except for special cases the solution must be found numerically. Fortunately, computational algorithms are surprisingly simple and fast. An important property is that when ${\lambda\gt0}$ the Lasso estimator is well-defined even if $p\gt n$.

**Note (addendum).** Mathematical completion: For any $(𝒀, 𝑿) \in ℝ^{n} \times ℝ^{n \times p}$ and ${\lambda \gt 0}$, $\beta \mapsto \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) = \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} + \lambda\Vert\beta\Vert _ {1}$ is continuous, convex, and coercive on $ℝ^{p}$ ($\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) \ge \lambda\Vert\beta\Vert _ {1} \to \infty$ as $\Vert\beta\Vert _ {1} \to \infty$, restricting minimizers to the compact $\ell _ {1}$-ball $\lbrace\beta \in ℝ^{p} : \Vert\beta\Vert _ {1} \le \lambda^{-1}\Vert 𝒀\Vert _ {2}^{2}\rbrace$ since $\mathop{\mathrm{SSE}}\nolimits _ {1}(0, \lambda) = \Vert 𝒀\Vert _ {2}^{2}$), so the solution set $ℳ(\lambda) := \mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{p}} \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ is always nonempty, convex, and compact (even when $p \gt n$) and admits a Borel-measurable selector (Aliprantis and Border (2006, Theorem 18.19)). Moreover, by strict convexity of $u \mapsto \Vert 𝒀 - u\Vert _ {2}^{2}$ on $ℝ^{n}$, *every* $\widehat{\beta}^{(1)}, \widehat{\beta}^{(2)} \in ℳ(\lambda)$ produces the *same* fitted vector $𝑿\widehat{\beta}^{(1)} = 𝑿\widehat{\beta}^{(2)}$ and hence the *same* penalty $\Vert\widehat{\beta}^{(1)}\Vert _ {1} = \Vert\widehat{\beta}^{(2)}\Vert _ {1}$ (Tibshirani (2013, Lemma 1)); however, when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt p$ (in particular $p \gt n$), $\mathop{\mathrm{SSE}}\nolimits _ {1}(\cdot, \lambda)$ is not strictly convex and $ℳ(\lambda)$ need not be a singleton (`Exercise 29.7`) unless the columns of $𝑿$ lie in general position, under which $\widehat{\beta} _ {\mathrm{Lasso}}$ is unique with $\Vert\widehat{\beta} _ {\mathrm{Lasso}}\Vert _ {0} \le \min(n, p)$ (Tibshirani (2013, Lemma 3)).

**Note.** Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 311-323; manuscript p. 930.

**Note (references).** (1) Aliprantis, Charalambos D. and Kim C. Border (2006): *Infinite Dimensional Analysis: A Hitchhiker’s Guide*, Third Edition, Springer. · [DOI 10.1007/3-540-29587-9](https://doi.org/10.1007/3-540-29587-9) · [ISBN 978-3-540-32696-0](https://openlibrary.org/books/OL9056336M) (2) Tibshirani, Robert (1996): “Regression shrinkage and selection via the lasso,” *Journal of the Royal Statistical Society, Series B*, 58, 267-288. · [DOI 10.1111/j.2517-6161.1996.tb02080.x](https://doi.org/10.1111/j.2517-6161.1996.tb02080.x) (3) Tibshirani, Ryan J. (2013): “The lasso problem and uniqueness,” *Electronic Journal of Statistics*, 7, 1456-1490. · [DOI 10.1214/13-EJS815](https://doi.org/10.1214/13-EJS815)

---

### Result (29.8 dual constrained Lasso minimization)

**Depends on:** Definition (29.8 Lasso estimator)

**Regime.** Deterministic; 1-norm penalized and 1-norm constrained least squares problems.

**Delivers.** Equivalence of 1-norm constrained least squares and the penalized Lasso estimator.

**Statement.**
The Lasso minimization problem has the dual constrained minimization problem

$$
    \widehat{\beta} _ {\text {Lasso }}=\underset{\Vert\beta\Vert _ {1} \leq \tau}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta) .
$$

**Proof.**
To see that the two problems are the same observe that the constrained minimization problem has the Lagrangian

$$
    \min _ {\beta}(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda\left(\sum _ {j=1}^{p}\left\vert\beta _ {j}\right\vert-\tau\right)
$$

which has first order conditions

$$
    -2 𝑿 _ {j}^{\prime}(𝒀-𝑿 \beta)+\lambda \mathop{\mathrm{sgn}}\nolimits\left(\beta _ {j}\right)=0 .
$$

This is the same as those for minimization of the penalized criterion. Thus the solutions are identical.

**Note (printed slip).** The constrained minimization display prints $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta)$, whereas $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ was defined to include the 1-norm penalty; as shown in the Lagrangian display below, the objective is the unpenalized sum of squared errors $(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)$.

**Note (addendum).** Mathematical completion (subdifferential KKT optimality and constrained duality): Because $\beta _ {j} \mapsto \vert\beta _ {j}\vert$ is nondifferentiable at $\beta _ {j} = 0$, the printed stationarity display $-2𝑿 _ {j}^{\prime}(𝒀 - 𝑿\beta) + \lambda\mathop{\mathrm{sgn}}\nolimits(\beta _ {j}) = 0$ must be formulated via the convex subdifferential $\partial\Vert\beta\Vert _ {1} = \lbrace s \in [-1, 1]^{p} : s _ {j} = \mathop{\mathrm{sgn}}\nolimits(\beta _ {j}) \text{ whenever } \beta _ {j} \ne 0\rbrace$ (Bühlmann and van de Geer (2011, Lemma 2.1); Wainwright (2019, Theorem 7.21) proof, eq. (7.48)): for ${\lambda \gt 0}$, $\widehat{\beta} \in ℝ^{p}$ minimizes $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ iff there exists $s \in \partial\Vert\widehat{\beta}\Vert _ {1}$ such that $-2𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) + \lambda s = 0$ (equivalently, $2𝑿 _ {j}^{\prime}(𝒀 - 𝑿\widehat{\beta}) = \lambda\mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {j})$ if $\widehat{\beta} _ {j} \ne 0$ and $\vert2𝑿 _ {j}^{\prime}(𝒀 - 𝑿\widehat{\beta})\vert \le \lambda$ if $\widehat{\beta} _ {j} = 0$; in particular $\widehat{\beta} = 0$ is optimal iff $\Vert2𝑿^{\prime}𝒀\Vert _ {\infty} \le \lambda$, and dividing by $n$ gives the normalized KKT form $-\frac{1}{n}𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) + \widetilde{\lambda}s = 0$ with $\widetilde{\lambda} = \lambda/(2n){}$). For the dual $\ell _ {1}$-ball problem $\min _ {\Vert\beta\Vert _ {1} \le \tau} \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2}$ (${\tau \ge 0}$), let $\tau _ {\min}^{\mathrm{ols}} := \min\lbrace\Vert\beta\Vert _ {1} : 𝑿^{\prime}𝑿\beta = 𝑿^{\prime}𝒀\rbrace$. By KKT complementarity (Slater's condition holding for ${\tau \gt 0}$ at $\beta = 0$): for any ${\lambda \gt 0}$ and $\widehat{\beta} \in ℳ(\lambda)$, $\widehat{\beta}$ solves the constrained problem at $\tau = \Vert\widehat{\beta}\Vert _ {1}$; conversely, for $0 \lt \tau \lt \tau _ {\min}^{\mathrm{ols}}$ there exists ${\lambda \gt 0}$ such that the solution sets coincide with binding constraint $\Vert\widehat{\beta}\Vert _ {1} = \tau$ (while at $\tau = 0$ the unique solution is ${0}$, and for $\tau \ge \tau _ {\min}^{\mathrm{ols}}$ the KKT multiplier is $\lambda = 0$).

**Note.** The Lagrangian argument immediately follows the statement. Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 325-329; proof lines 331-343; manuscript p. 930.

**Note (references).** (1) Bühlmann, Peter and Sara van de Geer (2011): *Statistics for High-Dimensional Data: Methods, Theory and Applications*, Springer-Verlag. · [DOI 10.1007/978-3-642-20192-9](https://doi.org/10.1007/978-3-642-20192-9) (2) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/LassoAlgebra.lean#L17-L29)

---

### Result (29.8 Lasso under orthogonal regressors)

**Depends on:** Definition (29.8 Lasso estimator)

**Regime.** Deterministic; orthogonal design matrix X'X = I_p and penalty lambda > 0.

**Delivers.** Closed-form soft-thresholding formula expressing each Lasso coordinate in terms of the OLS coordinate.

**Statement.**
One case where we can explicitly calculate the Lasso estimates is when the regressors are orthogonal, e.g., $𝑿^{\prime} 𝑿=𝑰 _ {p}$.

which has the explicit solution

$$
    \widehat{\beta} _ {\text {Lasso }, j}=\left\lbrace\begin{array}{cc}
    \widehat{\beta} _ {\text {ols }, j}-\lambda / 2 & \widehat{\beta} _ {\text {ols }, j}\gt\lambda / 2 \cr
    0 & \left\vert\widehat{\beta} _ {\text {ols }, j}\right\vert \leq \lambda / 2 \cr
    \widehat{\beta} _ {\text {ols }, j}+\lambda / 2 & \widehat{\beta} _ {\text {ols }, j}\lt-\lambda / 2 .
    \end{array}\right.
$$

This shows that theLasso estimate is a continuous transformation of the least squares estimate. For small values of the least squares estimate the Lasso estimate is set to zero. For all other values the Lasso estimate moves the least squares estimate towards zero by $\lambda / 2$.

**Proof.**
Then the first order condition for minimization simplifies to

$$
    -2\left(\widehat{\beta} _ {\text {ols }, j}-\widehat{\beta} _ {\text {Lasso }, j}\right)+\lambda \mathop{\mathrm{sgn}}\nolimits\left(\widehat{\beta} _ {\text {Lasso }, j}\right)=0
$$

**Note (addendum).** Mathematical completion: Orthonormality $𝑿^{\prime}𝑿 = 𝑰 _ {p}$ implicitly requires $n \ge p$ (since $p = \mathop{\mathrm{rank}}\nolimits(𝑰 _ {p}) = \mathop{\mathrm{rank}}\nolimits(𝑿) \le n$) and yields $\widehat{\beta} _ {\mathrm{ols}} = 𝑿^{\prime}𝒀$ (if instead $n^{-1}𝑿^{\prime}𝑿 = 𝑰 _ {p}$ as in `Theorem 29.3`, replace $\lambda/2$ by $\lambda/(2n){}$). Using $𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta} _ {\mathrm{ols}}) = 0$ and $𝑿^{\prime}𝑿 = 𝑰 _ {p}$, the objective decouples into $p$ strictly convex univariate problems: $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) = \Vert 𝒀 - 𝑿\widehat{\beta} _ {\mathrm{ols}}\Vert _ {2}^{2} + \sum _ {j=1}^{p} \bigl\lbrace(\beta _ {j} - \widehat{\beta} _ {\mathrm{ols},j})^{2} + \lambda\vert\beta _ {j}\vert\bigr\rbrace$. Applying the exact scalar subdifferential KKT condition $0 \in 2(\widehat{\beta} _ {\mathrm{Lasso},j} - \widehat{\beta} _ {\mathrm{ols},j}) + \lambda\partial\vert\widehat{\beta} _ {\mathrm{Lasso},j}\vert$ (avoiding undefined $\mathop{\mathrm{sgn}}\nolimits(0)$ in the printed equation): (i) if $\vert\widehat{\beta} _ {\mathrm{ols},j}\vert \le \lambda/2$, $\widehat{\beta} _ {\mathrm{Lasso},j} = 0$ satisfies $s _ {j} := (2/\lambda)\widehat{\beta} _ {\mathrm{ols},j} \in [-1, 1] = \partial\vert0\vert$; (ii) if $\widehat{\beta} _ {\mathrm{ols},j} \gt \lambda/2$, $\widehat{\beta} _ {\mathrm{Lasso},j} = \widehat{\beta} _ {\mathrm{ols},j} - \lambda/2 \gt 0$ satisfies $2(\widehat{\beta} _ {\mathrm{Lasso},j} - \widehat{\beta} _ {\mathrm{ols},j}) + \lambda = 0$; (iii) if $\widehat{\beta} _ {\mathrm{ols},j} \lt -\lambda/2$, $\widehat{\beta} _ {\mathrm{Lasso},j} = \widehat{\beta} _ {\mathrm{ols},j} + \lambda/2 \lt 0$ satisfies $2(\widehat{\beta} _ {\mathrm{Lasso},j} - \widehat{\beta} _ {\mathrm{ols},j}) - \lambda = 0$. Compactly, $\widehat{\beta} _ {\mathrm{Lasso},j} = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {\mathrm{ols},j})\max(\vert\widehat{\beta} _ {\mathrm{ols},j}\vert - \lambda/2, 0)$ (Wainwright (2019, Example 7.2)), which is ${1}$-Lipschitz on $ℝ$.

**Note.** The simplified coordinate-wise first-order condition sits between the opening hypothesis sentence and the explicit piecewise formula. Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 354-354, 361-371; proof lines 355-359; manuscript p. 931-932.

**Note (references).** (1) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/LassoAlgebra.lean#L67-L101)

---

[Previous part](part_01.md) · [Next part](part_03.md)
