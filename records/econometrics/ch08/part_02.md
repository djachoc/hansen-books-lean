[Econometrics: records](../README.md) / [`ch08`](../ch08.md) / part 2 of 5

### Definition (8.4 homoskedastic CLS variance estimator)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.2 CLS residuals)

**Statement.**
For inference we need an estimate of $𝑽 _ {\widetilde{\beta}}^{0}$. A natural estimator is

$$
    \widehat{𝑽} _ {\widetilde{\beta}}^{0}=\left(\left(𝑿^{\prime} 𝑿\right)^{-1}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}\right) s _ {\mathrm{cls}}^{2}
$$

where

$$
    s _ {\mathrm{cls}}^{2}=\frac{1}{n-k+q} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} \qquad (8.16)
$$

is a biased-corrected estimator of $\sigma^{2}$. Standard errors for the components of $\beta$ are then found by taking the squares roots of the diagonal elements of $\widehat{𝑽} _ {\widetilde{\beta}}$, for example

$$
    s\left(\widehat{\beta} _ {j}\right)=\sqrt{\left[\widehat{𝑽} _ {\widetilde{\beta}}^{0}\right] _ {j j}} .
$$

**Note (printed slip).** In the prose the estimated covariance lacks the superscript 0 shown in the formulas. The standard-error display uses a hat on the coefficient in this discussion of CLS.

**Note (addendum).** Mathematical completion: Well-posedness of (8.16) and $\widehat{𝑽} _ {\widetilde{\beta}}^{0}$ requires $n - k + q \ge 1$ (automatic whenever $n \ge k$ and $q \ge 1$, and requiring $n \gt k$ at $q = 0$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$. Because $s _ {\mathrm{cls}}^{2} \ge 0$ and $(𝑿^{\prime}𝑿)^{-1} - 𝑨 \ge 0$ (it equals $𝑵^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑵$ with $𝑵 = 𝑰 _ {k} - 𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}$, so `Theorem A.4` applies; `Result (8.4 finite-sample Hausman Equality)` gives only $𝑨 \ge 0$), $\widehat{𝑽} _ {\widetilde{\beta}}^{0} \ge 0$ has nonnegative diagonal entries so $s(\widetilde{\beta} _ {\mathrm{cls},j}) = \sqrt{[\widehat{𝑽} _ {\widetilde{\beta}}^{0}] _ {jj}}$ is always real; however, $[\widehat{𝑽} _ {\widetilde{\beta}}^{0}] _ {jj} = 0$ identically whenever the $j$-th coordinate unit vector satisfies $e _ {j} \in \mathop{\mathrm{col}}\nolimits(𝑹)$ (for example, when constraint (8.1) fixes $\beta _ {j}$ to a constant, as for $\beta _ {2} = 0$ in Section 8.3), where $\widetilde{\beta} _ {\mathrm{cls},j}$ has zero sampling variance and studentization divides by zero.

**Note.** The population covariance appearing here is given in Theorem 8.3. Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 233-249; manuscript p. 200-201.

---

### Theorem 8.4

**Depends on:** Definition (8.4 homoskedastic CLS variance estimator), Theorem 8.1, Theorem 8.3, Exercise 8.9

**Regime.** Homoskedastic linear regression with conditional mean-zero errors, conditional second moment σ² and the correct linear restriction (8.1).

**Delivers.** Conditional unbiasedness of the restricted residual variance and the homoskedastic CLS covariance estimator.

**Statement.**
**Theorem 8.4** In the homoskedastic linear regression model (8.14)-(8.15) with $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$, under (8.1), $𝔼\left[s _ {\text {cls }}^{2} \mid 𝑿\right]=\sigma^{2}$ and $𝔼\left[\widehat{𝑽} _ {\widetilde{\beta}}^{0} \mid 𝑿\right]=𝑽 _ {\widetilde{\beta}}^{0}$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (8.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (8.15)
    \end{aligned}
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

$$
    s _ {\mathrm{cls}}^{2}=\frac{1}{n-k+q} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} \qquad (8.16)
$$

**Proof.**
The estimator (8.16) has the property that it is unbiased for $\sigma^{2}$ under conditional homoskedasticity. To see this, using the properties of Theorem 8.1,

$$
    \begin{aligned}
    (n-k+q) s _ {\mathrm{cls}}^{2} & =\widetilde{𝒆}^{\prime} \widetilde{𝒆} \cr
    & =𝒆^{\prime}\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right)\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆 \cr
    & =𝒆^{\prime}\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆 . \qquad (8.17)
    \end{aligned}
$$

We defer the remainder of the proof to Exercise 8.9.

**Note (addendum).** Mathematical completion (completion of proof deferred to `Exercise 8.9`): Assume $n \ge k \ge 1$, $n - k + q \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝑹^{\prime}\beta = 𝒄$, $𝔼[𝒆 \mid 𝑿] = 0$ a.s., and $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ ($\sigma^{2} \in [0, \infty){}$) under independent observations (`Assumption 4.1`). Note that `Assumption 8.1` ($𝑹^{\prime}\beta = 𝒄$) is indispensable: if $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, then $\widetilde{𝒆} = 𝑴 _ {\mathrm{cls}}𝒆 + 𝑿(𝑿^{\prime}𝑿)^{-1}𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝒄^{\ast} - 𝒄)$ gives $𝔼[s _ {\mathrm{cls}}^{2} \mid 𝑿] = \sigma^{2} + (n - k + q)^{-1}(𝒄^{\ast} - 𝒄)^{\prime}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝒄^{\ast} - 𝒄) \gt \sigma^{2}$. To finish the proof from (8.17), set $𝑴 _ {\mathrm{cls}} := 𝑰 _ {n} - 𝑷 + 𝑿𝑨𝑿^{\prime}$ (which is $\sigma(𝑿)$-measurable on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$). Since a scalar equals its ${1 \times 1}$ trace and trace is linear and cyclically invariant (`Definition (A.5 trace)`; `Result (A.5 trace of a matrix product)`), $(n - k + q)s _ {\mathrm{cls}}^{2} = \mathop{\mathrm{tr}}\nolimits(𝒆^{\prime}𝑴 _ {\mathrm{cls}}𝒆) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{cls}}𝒆𝒆^{\prime}) = \sum _ {i=1}^{n}\sum _ {\ell=1}^{n}[𝑴 _ {\mathrm{cls}}] _ {i\ell}e _ {\ell}e _ {i}$. Because $𝔼\vert e _ {\ell}e _ {i}\vert \le (𝔼[e _ {\ell}^{2}]𝔼[e _ {i}^{2}])^{1/2} = \sigma^{2} \lt \infty$, taking conditional expectations given $𝑿$ term-by-term (`Theorem 2.3`) and applying part 5 of `Theorem 8.1` yields $𝔼[(n - k + q)s _ {\mathrm{cls}}^{2} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{cls}}𝔼[𝒆𝒆^{\prime} \mid 𝑿]) = \sigma^{2}\mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{cls}}) = (n - k + q)\sigma^{2}$. Dividing by $n - k + q \ge 1$ gives $𝔼[s _ {\mathrm{cls}}^{2} \mid 𝑿] = \sigma^{2}$, and multiplying by the $\sigma(𝑿)$-measurable matrix $(𝑿^{\prime}𝑿)^{-1} - 𝑨$ gives $𝔼[\widehat{𝑽} _ {\widetilde{\beta}}^{0} \mid 𝑿] = ((𝑿^{\prime}𝑿)^{-1} - 𝑨)\sigma^{2} = 𝑽 _ {\widetilde{\beta}}^{0}$.

**Note.** The argument before the box obtains the residual quadratic form (8.17). The book defers the remainder of the proof to Exercise 8.9, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 263-263; proof lines 251-261; manuscript p. 201.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1060-L1103)

---

### Theorem 8.5

**Depends on:** Definition (8.4 homoskedastic CLS variance estimator), Theorem 8.1, Theorem 8.2, Theorem 8.3

**Regime.** Normal linear regression with constant conditional variance and the correct full-rank linear restriction (8.1), conditional on the design.

**Delivers.** Normal CLS coefficients, a chi-square scaled residual variance and a Student t statistic with n − k + q degrees of freedom.

**Statement.**
**Theorem 8.5** In the normal linear regression model (8.14)-(8.15) with constraint (8.1),

$$
    \begin{aligned}
    \widetilde{\beta} _ {\mathrm{cls}} & \sim \mathrm{\nobreakspace N}\left(\beta, 𝑽 _ {\widetilde{\beta}}^{0}\right) \cr
    \frac{(n-k+q) s _ {\mathrm{cls}}^{2}}{\sigma^{2}} & \sim \chi _ {n-k+q}^{2} \cr
    T & \sim t _ {n-k+q} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (8.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (8.15)
    \end{aligned}
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

$$
    \begin{aligned}
    (n-k+q) s _ {\mathrm{cls}}^{2} & =\widetilde{𝒆}^{\prime} \widetilde{𝒆} \cr
    & =𝒆^{\prime}\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right)\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆 \cr
    & =𝒆^{\prime}\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆 . \qquad (8.17)
    \end{aligned}
$$

**Proof.**
Now consider the distributional properties in the normal regression model $Y=X^{\prime} \beta+e$ with $e \sim \mathrm{N}\left(0, \sigma^{2}\right)$. By the linearity of Theorem 8.1.2, conditional on $𝑿, \widetilde{\beta} _ {\text {cls }}-\beta$ is normal. Given Theorems 8.2 and 8.3 we deduce that $\widetilde{\beta} _ {\text {cls }} \sim \mathrm{N}\left(\beta, 𝑽 _ {\widetilde{\beta}}^{0}\right)$.

Similarly, from Exericise 8.1 we know $\widetilde{𝒆}=\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆$ is linear in $𝒆$ so is also conditionally normal. Furthermore, since $\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right)\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}-𝑿 𝑨\right)=0, \widetilde{𝒆}$ and $\widetilde{\beta} _ {\text {cls }}$ are uncorrelated and thus independent. Thus $s _ {\text {cls }}^{2}$ and $\widetilde{\beta} _ {\text {cls }}$ are independent.

From (8.17) and the fact that $𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}$ is idempotent with rank $n-k+q$ it follows that

$$
    s _ {\mathrm{cls}}^{2} \sim \sigma^{2} \chi _ {n-k+q}^{2} /(n-k+q) .
$$

It follows that the t-statistic has the exact distribution

$$
    T=\frac{\widehat{\beta} _ {j}-\beta _ {j}}{s\left(\widehat{\beta} _ {j}\right)} \sim \frac{\mathrm{N}(0,1)}{\sqrt{\chi _ {n-k+q}^{2} /(n-k+q)}} \sim t _ {n-k+q}
$$

a student $t$ distribution with $n-k+q$ degrees of freedom.

**Note (printed slip).** The proof prints “Exericise 8.1” for the residual identity in part 3 of Theorem 8.1.

**Note (printed slip).** The displayed t ratio prints a hat on the coefficient and on its standard error; the passage concerns the constrained estimator, written with a tilde elsewhere in the section, and the degrees of freedom n-k+q are those of CLS.

**Note (addendum).** Mathematical completion: Exact `Mathlib` / `StatLean` hypotheses require mutually independent observations in `Definition (5.5 normal regression model)` ($𝒆 \mid 𝑿 \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n}){}$) with $n \ge k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and $𝑹^{\prime}\beta = 𝒄$; the $\chi _ {n-k+q}^{2}$ and $t _ {n-k+q}$ statements additionally require $n - k + q \ge 1$ and $\sigma^{2} \gt 0$, and the $t$-ratio $T = (\widetilde{\beta} _ {\mathrm{cls},j} - \beta _ {j})/s(\widetilde{\beta} _ {\mathrm{cls},j})$ *crucially requires* that the $j$-th unit vector satisfy $e _ {j} \notin \mathop{\mathrm{col}}\nolimits(𝑹)$, equivalently $[(𝑿^{\prime}𝑿)^{-1} - 𝑨] _ {jj} \gt 0$ (counterexample: under $\beta _ {2} = 0$ with $k = 2, q = 1$, for $j = 2$ we have $\widetilde{\beta} _ {\mathrm{cls},2} = 0 = \beta _ {2}$ and $s(\widetilde{\beta} _ {\mathrm{cls},2}) = 0$, making $T = 0/0$ undefined). *Completing the proof steps*: (1) Conditional on $𝑿$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, `Theorem 5.2` gives $\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿 \sim \mathrm{N}(\beta, 𝑽 _ {\widetilde{\beta}}^{0})$ (a singular Gaussian law on $B$ when $q \ge 1$). (2) Stacking $(\widetilde{\beta} _ {\mathrm{cls}} - \beta, \widetilde{𝒆})$ as a joint linear image of $𝒆 \mid 𝑿$ yields *joint* conditional normality (`Theorem 5.2`); using $𝑷𝑿 = 𝑿$ and $𝑨(𝑿^{\prime}𝑿)𝑨 = 𝑨$, $(𝑰 _ {n} - 𝑷 + 𝑿𝑨𝑿^{\prime})(𝑿(𝑿^{\prime}𝑿)^{-1} - 𝑿𝑨) = 𝑿𝑨(𝑰 _ {k} - 𝑿^{\prime}𝑿𝑨) = 0$, so item 2 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.13`, valid for singular covariances via characteristic functions) gives $\widetilde{\beta} _ {\mathrm{cls}} \perp \widetilde{𝒆} \mid 𝑿$ and hence $\widetilde{\beta} _ {\mathrm{cls}} \perp s _ {\mathrm{cls}}^{2} \mid 𝑿$. (3) By parts 4–5 of `Theorem 8.1` and `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`, $𝑴 _ {\mathrm{cls}} = 𝑯\mathop{\mathrm{diag}}\nolimits(𝑰 _ {n-k+q}, 0 _ {k-q})𝑯^{\prime}$ for an orthogonal $𝑯 = 𝑯(𝑿)$, so $𝒖 := \sigma^{-1}𝑯^{\prime}𝒆 \mid 𝑿 \sim \mathrm{N}(0, 𝑰 _ {n})$ gives $Q := (n - k + q)s _ {\mathrm{cls}}^{2}/\sigma^{2} = \sum _ {\ell=1}^{n-k+q}u _ {\ell}^{2} \mid 𝑿 \sim \chi _ {n-k+q}^{2}$ (item 4 of `Theorem 5.3`). (4) When $e _ {j} \notin \mathop{\mathrm{col}}\nolimits(𝑹)$, $e _ {j}^{\prime}((𝑿^{\prime}𝑿)^{-1} - 𝑨)e _ {j} = \Vert(𝑿^{\prime}𝑿)^{-1/2}(𝑰 _ {k} - 𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1})e _ {j}\Vert^{2} \gt 0$, so $Z _ {j} := (\widetilde{\beta} _ {\mathrm{cls},j} - \beta _ {j})/\sqrt{[𝑽 _ {\widetilde{\beta}}^{0}] _ {jj}} \mid 𝑿 \sim \mathrm{N}(0, 1)$ is independent of $Q \mid 𝑿$ and item 7 of `Theorem 5.3` gives $T = Z _ {j}/\sqrt{Q/(n - k + q)} \mid 𝑿 \sim t _ {n-k+q}$; because neither $\chi _ {n-k+q}^{2}$ nor $t _ {n-k+q}$ depends on $𝑿$, iterated expectations show both pivotal distributions hold unconditionally as well.

**Note.** Section 8.4 derives the conditional distributions, independence and resulting t ratio on the page preceding the theorem. Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 287-295; proof lines 265-281; manuscript p. 202.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1216-L1492). Also: [`theorem_8_5_diag_pos_iff`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1494-L1509)

---

### Result (8.4 finite-sample Hausman Equality)

**Depends on:** Theorem 8.1, Theorem 8.2, Theorem 8.3

**Regime.** Homoskedastic linear regression with the correct linear restriction, conditional on the design.

**Delivers.** The conditional variance of OLS minus CLS equals the difference of their conditional variances, a positive semidefinite matrix.

**Statement.**
A second corollary is

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right] & =\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿\right]-\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right]  \qquad (8.18)\cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} .
    \end{aligned}
$$

This also shows that the difference between the CLS and OLS variances matrices equals

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ols }} \mid 𝑿\right]-\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {cls }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} \geq 0
$$

the final equality meaning positive semi-definite. It follows that $\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ols }} \mid 𝑿\right] \geq \mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {cls }} \mid 𝑿\right]$ in the positive definite sense, and thus CLS is more efficient than OLS. Both estimators are unbiased (in the linear regression model) and CLS has a lower covariance matrix (in the linear homoskedastic regression model).

The relationship (8.18) is rather interesting and will appear again. The expression says that the variance of the difference between the estimators is equal to the difference between the variances. This is rather special. It occurs generically when we are comparing an efficient and an inefficient estimator. We call (8.18) the **Hausman Equality** as it was first pointed out in econometrics by Hausman (1978).

**Proof.**
An interesting relationship is that in the homoskedastic regression model

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{cls}}, \widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right) & =𝔼\left[\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{cls}}\right)\left(\widetilde{\beta} _ {\mathrm{cls}}-\beta\right)^{\prime} \mid 𝑿\right] \cr
    & =𝔼\left[𝑨 𝑿^{\prime} 𝒆 𝒆^{\prime}\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}-𝑿 𝑨\right) \mid 𝑿\right] \cr
    & =𝑨 𝑿^{\prime}\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}-𝑿 𝑨\right) \sigma^{2}=0 .
    \end{aligned}
$$

This means that $\widehat{\beta} _ {\text {ols }}-\widetilde{\beta} _ {\text {cls }}$ and $\widetilde{\beta} _ {\text {cls }}$ are conditionally uncorrelated and hence independent. A corollary is

$$
    \mathop{\mathrm{cov}}\nolimits\left(\widehat{\beta} _ {\text {ols }}, \widetilde{\beta} _ {\text {cls }} \mid 𝑿\right)=\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {cls }} \mid 𝑿\right] .
$$

**Note (printed slip).** The sentence after the second display calls its closing relation an “equality”; it is the inequality “≥ 0”, in the positive semi-definite sense.

**Note (addendum).** The text concludes “conditionally uncorrelated and hence independent” from a zero conditional covariance. That step holds under joint conditional normality (the normal regression model of Theorem 8.5), not under homoskedasticity alone.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝑹^{\prime}\beta = 𝒄$, $𝔼[𝒆 \mid 𝑿] = 0$, and conditional homoskedasticity $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$. From $\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}} = 𝑨𝑿^{\prime}𝒆$ and $𝑨(𝑿^{\prime}𝑿)((𝑿^{\prime}𝑿)^{-1} - 𝑨) = 𝑨 - 𝑨 = 0$, we have $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}}, \widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿) = 0$; decomposing $\widehat{\beta} _ {\mathrm{ols}} = \widetilde{\beta} _ {\mathrm{cls}} + (\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}})$ then gives $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] + \mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿]$, proving (8.18) (cf. Hausman (1978, Lemma 2.1), the asymptotic zero-covariance result for an asymptotically efficient estimator; the finite-sample identity needs only the algebra above). Since $𝑪 := 𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹 \gt 0$ has inverse $𝑪^{-1} \gt 0$, $\sigma^{2}𝑨 = \sigma^{2}(𝑿^{\prime}𝑿)^{-1}𝑹𝑪^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1} \ge 0$ in the Loewner partial order (Horn and Johnson (2012, Observation 7.1.8); positive semidefinite of rank $q$, strictly positive definite iff $q = k$). Under conditional heteroskedasticity $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝑫 \ne \sigma^{2}𝑰 _ {n}$, $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}}, \widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿) = 𝑨𝑿^{\prime}𝑫𝑿((𝑿^{\prime}𝑿)^{-1} - 𝑨)$ need not vanish and $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿]$ can exceed $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿]$ (`Result (8.9 variance reversal under heteroskedasticity)`). Under misspecification $𝑹^{\prime}\beta - 𝒄 = \delta \ne 0$ with homoskedastic $\sigma^{2} \gt 0$, $\widetilde{\beta} _ {\mathrm{cls}}$ has conditional bias $𝒃 = -(𝑿^{\prime}𝑿)^{-1}𝑹𝑪^{-1}\delta$ and MSE matrix $\mathop{\mathrm{MSE}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] + 𝒃𝒃^{\prime}$, so $\mathop{\mathrm{MSE}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿] - \mathop{\mathrm{MSE}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = (𝑿^{\prime}𝑿)^{-1}𝑹𝑪^{-1/2}(\sigma^{2}𝑰 _ {q} - 𝑪^{-1/2}\delta\delta^{\prime}𝑪^{-1/2})𝑪^{-1/2}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1} \ge 0$ holds in the Loewner order if and only if $\sigma^{-2}\delta^{\prime}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}\delta \le 1$ (Toro-Vizcarrondo and Wallace (1968, Theorem 1)).

**Note.** Section 8.4 evaluates the conditional covariance of the OLS–CLS difference with CLS and obtains the covariance identity immediately before giving (8.18). The matrices P and A and the conditional residual representation used in the argument are defined in Theorem 8.1. Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 313-330; proof lines 297-311; manuscript p. 202.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Toro-Vizcarrondo, Carlos and T. D. Wallace (1968): “A test of the mean square error criterion for restrictions in linear regression,” *Journal of the American Statistical Association*, 63, 558-572. · [DOI 10.1080/01621459.1968.11009275](https://doi.org/10.1080/01621459.1968.11009275)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1105-L1184)

---

### Definition (8.5 minimum distance estimator)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
A minimum distance estimator tries to find a parameter value satisfying the constraint which is as close as possible to the unconstrained estimator. Let $\widehat{\beta}$ be the unconstrained least squares estimator, and for some $k \times k$ positive definite weight matrix $\widehat{𝑾}$ define the quadratic criterion function

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) . \qquad (8.19)
$$

This is a (squared) weighted Euclidean distance between $\widehat{\beta}$ and $\beta$. $J(\beta)$ is small if $\beta$ is close to $\widehat{\beta}$, and is minimized at zero only if $\beta=\widehat{\beta}$. A **minimum distance estimator** $\widetilde{\beta} _ {\text {md }}$ for $\beta$ minimizes $J(\beta)$ subject to the constraint (8.1), that is,

$$
    \widetilde{\beta} _ {\mathrm{md}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
$$

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $J(\beta)$ and uniqueness of $\widetilde{\beta} _ {\mathrm{md}}$ require $\widehat{\beta} \in ℝ^{k}$ to exist ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$), $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (so $B = \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$ is nonempty), and $\widehat{𝑾} \in ℝ^{k \times k}$ to be symmetric positive definite ($\widehat{𝑾} \gt 0$; any asymmetric weight matrix is first symmetrized via $\frac{1}{2}(\widehat{𝑾} + \widehat{𝑾}^{\prime}){}$). Under $\widehat{𝑾} \gt 0$, $J(\beta) = n\Vert\widehat{𝑾}^{1/2}(\widehat{\beta} - \beta)\Vert^{2}$ is strictly convex and coercive on $ℝ^{k}$ with $J(\beta) = 0 \iff \beta = \widehat{\beta}$, so $\widetilde{\beta} _ {\mathrm{md}}$ is uniquely defined as the $\widehat{𝑾}$-inner-product orthogonal projection of $\widehat{\beta}$ onto the affine subspace $B$ (if $\widehat{𝑾} \ge 0$ is only positive semidefinite as in Newey and McFadden (1994, Theorem 3.2), uniqueness on $B = \lbrace\beta _ {0} + 𝑹 _ {\perp}\theta\rbrace$ holds iff $𝑹 _ {\perp}^{\prime}\widehat{𝑾}𝑹 _ {\perp} \gt 0$).

**Note.** Section 8.5 Minimum Distance. Source passage: Ch_08/Ch_08.md, lines 336-346; manuscript p. 202-203.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Result (8.5 CLS as minimum distance)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.5 minimum distance estimator)

**Regime.** deterministic sample algebra with the indicated inverses, no moment condition, with the sample regressor second moment as weight

**Delivers.** Equality of the CLS estimator and the minimum distance estimator with the sample regressor second moment as weight.

**Statement.**
The CLS estimator is the special case when $\widehat{𝑾}=\widehat{𝑸} _ {X X}$ and we write this criterion function as

$$
    J^{0}(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑸} _ {X X}(\widehat{\beta}-\beta) . \qquad (8.20)
$$

**Proof.**
To see the equality of CLS and minimum distance rewrite the least squares criterion as follows. Substitute the unconstrained least squares fitted equation $Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}$ into $\mathop{\mathrm{SSE}}\nolimits(\beta)$ to obtain

$$
    \begin{aligned}
    \mathop{\mathrm{SSE}}\nolimits(\beta) & =\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n}\left(X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) \cr
    & =n \widehat{\sigma}^{2}+J^{0}(\beta) \qquad (8.21)
    \end{aligned}
$$

where the third equality uses the fact that $\sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i}=0$, and the last line uses $\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}=n \widehat{𝑸} _ {X X}$. The expression (8.21) only depends on $\beta$ through $J^{0}(\beta)$. Thus minimization of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $J^{0}(\beta)$ are equivalent, and hence $\widetilde{\beta} _ {\mathrm{md}}=\widetilde{\beta} _ {\mathrm{cls}}$ when $\widehat{𝑾}=\widehat{𝑸} _ {X X}$.

**Note (addendum).** Mathematical completion: Requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $\widehat{𝑸} _ {XX} = n^{-1}𝑿^{\prime}𝑿 \gt 0$ is symmetric positive definite and $\widehat{\beta} = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ is uniquely defined) and a nonempty constraint set ($B \ne \emptyset$, e.g. $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$). In the third line of (8.21), expanding $\sum _ {i=1}^{n}(\widehat{e} _ {i} + X _ {i}^{\prime}(\widehat{\beta} - \beta))^{2} = \sum _ {i=1}^{n}\widehat{e} _ {i}^{2} + 2(\widehat{\beta} - \beta)^{\prime}\sum _ {i=1}^{n}X _ {i}\widehat{e} _ {i} + (\widehat{\beta} - \beta)^{\prime}(\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime})(\widehat{\beta} - \beta)$ eliminates the cross term identically for *all* $\beta \in ℝ^{k}$ via the unrestricted OLS normal equation $\sum _ {i=1}^{n}X _ {i}\widehat{e} _ {i} = 𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) = 0$ (`Theorem 3.1`). Because $\mathop{\mathrm{SSE}}\nolimits(\beta) = n\widehat{\sigma}^{2} + J^{0}(\beta)$ holds on all of $ℝ^{k}$ with $n\widehat{\sigma}^{2}$ free of $\beta$, $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in S}\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{argmin}}\nolimits _ {\beta \in S}J^{0}(\beta)$ holds for *every* constraint subset $S \subseteq ℝ^{k}$, including the nonlinear equality constraints in (8.45)–(8.46) and inequality constraints in (8.50)–(8.51).

**Note.** Section 8.5 expands the residual sum of squares and uses the unrestricted least-squares normal equations. Section 8.5 Minimum Distance. Source passage: Ch_08/Ch_08.md, lines 348-352; proof lines 354-365; manuscript p. 203.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1513-L1537)

---

### Result (8.5 minimum distance solution)

**Depends on:** Definition (8.5 minimum distance estimator), Exercise 8.10

**Regime.** deterministic sample algebra with the indicated inverses, no moment condition, positive definite weight and full-column-rank constraint matrix

**Delivers.** Closed-form multiplier and constrained minimum distance coefficient estimates.

**Statement.**
We can solve for $\widetilde{\beta} _ {\text {md }}$ explicitly by the method of Lagrange multipliers. The Lagrangian is

$$
    ℒ(\beta, \lambda)=\frac{1}{2} J(\beta, \widehat{𝑾})+\lambda^{\prime}\left(𝑹^{\prime} \beta-𝒄\right) .
$$

The solution to the pair of first order conditions is

$$
    \begin{aligned}
    & \widetilde{\lambda} _ {\mathrm{md}}=n\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\boldsymbol{\beta}}-𝒄\right)  \qquad (8.22)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{md}}=\widehat{\boldsymbol{\beta}}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.23)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 8.10.)"

**Note (addendum).** Mathematical completion (omitted proof of (8.22)–(8.23) and global optimality): Assume $n \gt 0$, $\widehat{\beta} \in ℝ^{k}$, symmetric positive definite $\widehat{𝑾} \in ℝ^{k \times k}$ ($\widehat{𝑾} \gt 0$, so $\widehat{𝑾}^{-1} \gt 0$), and $𝑹 \in ℝ^{k \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, which ensures $𝑹^{\prime}\widehat{𝑾}^{-1}𝑹 \gt 0$ is nonsingular (`Theorem A.4`; Horn and Johnson (2012, Observation 7.1.8)). Differentiating $ℒ(\beta, \lambda) = \frac{n}{2}(\widehat{\beta} - \beta)^{\prime}\widehat{𝑾}(\widehat{\beta} - \beta) + \lambda^{\prime}(𝑹^{\prime}\beta - 𝒄)$ gives the first-order conditions $\frac{\partial ℒ}{\partial\beta}(\widetilde{\beta} _ {\mathrm{md}}, \widetilde{\lambda} _ {\mathrm{md}}) = -n\widehat{𝑾}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{md}}) + 𝑹\widetilde{\lambda} _ {\mathrm{md}} = 0$ and $\frac{\partial ℒ}{\partial\lambda}(\widetilde{\beta} _ {\mathrm{md}}, \widetilde{\lambda} _ {\mathrm{md}}) = 𝑹^{\prime}\widetilde{\beta} _ {\mathrm{md}} - 𝒄 = 0$. Solving the first equation for $\widehat{\beta} - \widetilde{\beta} _ {\mathrm{md}} = n^{-1}\widehat{𝑾}^{-1}𝑹\widetilde{\lambda} _ {\mathrm{md}}$, premultiplying by $𝑹^{\prime}$, and imposing $𝑹^{\prime}\widetilde{\beta} _ {\mathrm{md}} = 𝒄$ yields $𝑹^{\prime}\widehat{\beta} - 𝒄 = n^{-1}(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)\widetilde{\lambda} _ {\mathrm{md}}$, giving (8.22) $\widetilde{\lambda} _ {\mathrm{md}} = n(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} - 𝒄)$ and, upon back-substitution, (8.23). To prove unique global optimality over $B = \lbrace\beta : 𝑹^{\prime}\beta = 𝒄\rbrace$ without second-order calculus, take any $\beta \in B$: since $𝑹^{\prime}(\widetilde{\beta} _ {\mathrm{md}} - \beta) = 0$, we have $(\widetilde{\beta} _ {\mathrm{md}} - \beta)^{\prime}\widehat{𝑾}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{md}}) = n^{-1}[(\widetilde{\beta} _ {\mathrm{md}} - \beta)^{\prime}𝑹]\widetilde{\lambda} _ {\mathrm{md}} = 0$, so expanding $\widehat{\beta} - \beta = (\widehat{\beta} - \widetilde{\beta} _ {\mathrm{md}}) + (\widetilde{\beta} _ {\mathrm{md}} - \beta)$ yields $J(\beta) = J(\widetilde{\beta} _ {\mathrm{md}}) + n(\beta - \widetilde{\beta} _ {\mathrm{md}})^{\prime}\widehat{𝑾}(\beta - \widetilde{\beta} _ {\mathrm{md}}) \ge J(\widetilde{\beta} _ {\mathrm{md}})$ with equality iff $\beta = \widetilde{\beta} _ {\mathrm{md}}$, and minimized criterion value $J(\widetilde{\beta} _ {\mathrm{md}}) = n(𝑹^{\prime}\widehat{\beta} - 𝒄)^{\prime}(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} - 𝒄)$.

**Note.** The book gives the Lagrangian and defers verification of its solution to Exercise 8.10, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.5 Minimum Distance. Source passage: Ch_08/Ch_08.md, lines 367-385; manuscript p. 203.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1539-L1601). Also: [`result_8_5_minimum_distance_solution_value`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1603-L1632)

---

### Assumption 8.1

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
**Assumption 8.1** $𝑹^{\prime} \beta=𝒄$ where $𝑹$ is $k \times q$ with $\mathop{\mathrm{rank}}\nolimits(𝑹)=q$.

**Note (addendum).** Mathematical completion: In the semiparametric projection setup of Sections 8.6–8.11, $\beta = 𝑸 _ {XX}^{-1}𝔼[XY] \in ℝ^{k}$ is the unique population linear projection coefficient guaranteed by `Assumption 7.1`, and `Assumption 8.1` jointly imposes non-redundancy of the constraint matrix ($1 \le q \le k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$) and exact population validity $𝑹^{\prime}\beta = 𝒄$ (relaxed in Section 8.13 to $𝑹^{\prime}\beta = 𝒄^{\ast}$).

**Note.** Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 396-396; manuscript p. 203.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L63-L69)

---

### Assumption 8.2

**Depends on:** Definition (8.5 minimum distance estimator)

**Statement.**
**Assumption 8.2** $\widehat{𝑾} \underset{p}{\longrightarrow} 𝑾\gt0$.

**Note (addendum).** Mathematical completion: Formally, $\widehat{𝑾} = \widehat{𝑾} _ {n} \in ℝ^{k \times k}$ is a sequence of Borel-measurable symmetric random matrices converging entrywise in probability (`Definition 6.1`) to a deterministic symmetric positive definite matrix $𝑾 \gt 0$ ($\lambda _ {\min}(𝑾) \gt 0$). By Weyl's eigenvalue perturbation inequality $\vert\lambda _ {\min}(\widehat{𝑾} _ {n}) - \lambda _ {\min}(𝑾)\vert \le \Vert\widehat{𝑾} _ {n} - 𝑾\Vert _ {\mathrm{op}}$, the positive definite cone is open in the space of symmetric $k \times k$ matrices, so `Assumption 8.2` automatically implies $ℙ(\widehat{𝑾} _ {n} \gt 0) \to 1$ (permitting $\widehat{𝑾} _ {n}$ to be singular on an event of probability $o(1)$, where $\widetilde{\beta} _ {\mathrm{md}}$ may be completed measurably without affecting asymptotic limits) and $\widehat{𝑾} _ {n}^{-1} \xrightarrow{p} 𝑾^{-1} \gt 0$ by `Theorem 6.6`.

**Note.** Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 398-398; manuscript p. 204.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L71-L80)

---

[Previous part](part_01.md) · [Next part](part_03.md)
