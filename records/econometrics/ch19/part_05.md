[Econometrics: records](../README.md) / [`ch19`](../ch19.md) / part 5 of 6

### Definition (19.14 undersmoothing bandwidth)

**Depends on:** Definition (19.2 binned means estimator)

**Statement.**
The bias term in the asymptotic distribution of the kernel density estimator can be technically eliminated if the bandwidth is selected to converge to zero faster than the optimal rate $n^{-1 / 5}$, thus $h=o\left(n^{-1/ 5}\right)$. This is called an **under-smoothing** bandwidth. By using a small bandwidth the bias is reduced and the variance is increased. Thus the random component dominates the bias component (asymptotically).

**Note (printed slip).** The opening clause prints 'asymptotic distribution of the kernel density estimator'; read 'kernel regression estimator'.

**Note (addendum).** Mathematical completion: For an undersmoothing bandwidth sequence $h = h _ {n} \gt 0$ to remain consistent and asymptotically normal (`Theorem 19.8` and `Theorem 19.10`), it must satisfy the two-sided rate window $n h _ {n} \to \infty$ (`Assumption 19.1`, item 2) and $n h _ {n}^{5} \to 0$, i.e., $n^{-1} \ll h _ {n} \ll n^{-1/5}$ (cf. `hansen_2022_probabilitystatistics :: Definition (17.15 undersmoothing bandwidth)`). For power-law sequences $h _ {n} = c n^{-\gamma}$ ($c \gt 0$), this requires the strict exponent range $\frac{1}{5} \lt \gamma \lt 1$; equivalently, if one shrinks an AIMSE-rate bandwidth $h _ {\mathrm{rot}} \asymp n^{-1/5}$ via $h _ {n} = n^{-\alpha}h _ {\mathrm{rot}}$, one must enforce $0 \lt \alpha \lt \frac{4}{5}$, since $\alpha \ge \frac{4}{5}$ violates $nh _ {n} \to \infty$ and prevents estimation variance from vanishing.

**Note.** Section 19.14 Undersmoothing. Source passage: Ch_19/Ch_19.md, lines 596-596; manuscript p. 689.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 19.10

**Depends on:** Definition (19.14 undersmoothing bandwidth), Theorem 19.9

**Regime.** undersmoothing bandwidth n h^5 = o(1); inherited: Theorem 19.9, Definition (19.14 undersmoothing bandwidth)

**Delivers.** bias-free asymptotic normal limit sqrt(nh)(m-hat(x) - m(x)) ->\_d N(0, R_K sigma^2(x) / f(x)) for Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.10** Under the conditions of Theorem 19.9, and $n h^{5}=o(1)$,

$$
    \begin{aligned}
    & \sqrt{n h}\left(\widehat{m} _ {\mathrm{nw}}(x)-m(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K} \sigma^{2}(x)}{f(x)}\right) \cr
    & \sqrt{n h}\left(\widehat{m} _ {\mathrm{LL}}(x)-m(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K} \sigma^{2}(x)}{f(x)}\right) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof): Because $n h^{5} = o(1)$ implies $n h^{5} = O(1)$ (and $h = (n h^{5}/n)^{1/5} \to 0$), every hypothesis of `Theorem 19.9` holds, yielding $Z _ {n} := \sqrt{nh}(\widehat{m}(x) - m(x) - h^{2}B(x)) \xrightarrow{d} Z \sim \mathrm{N}(0, R _ {K}\sigma^{2}(x)/f(x))$ for $(\widehat{m}, B) \in \lbrace(\widehat{m} _ {\mathrm{nw}}, B _ {\mathrm{nw}}), (\widehat{m} _ {\mathrm{LL}}, B _ {\mathrm{LL}})\rbrace$ (note that variance normalization `Definition 19.2` is not even needed here, since any finite $\kappa _ {2}(K) = \int u^{2}K(u)\thinspace du$ merely multiplies $B(x)$ by $\kappa _ {2}(K){}$). Under the hypotheses of `Theorem 19.9`, $f(x) \gt 0$ and $m', m'', f'$ exist at $x$, so $\vert B(x)\vert \lt \infty$; therefore $n h^{5} \to 0$ implies $\vert\sqrt{nh}\thinspace h^{2}B(x)\vert = \vert B(x)\vert(n h^{5})^{1/2} \to 0$. Applying Slutsky's theorem (`Theorem 6.7` on $(Z _ {n}, \sqrt{nh}\thinspace h^{2}B(x)) \xrightarrow{d} (Z, 0)$ under addition) gives $\sqrt{nh}(\widehat{m}(x) - m(x)) = Z _ {n} + \sqrt{nh}\thinspace h^{2}B(x) \xrightarrow{d} \mathrm{N}(0, R _ {K}\sigma^{2}(x)/f(x))$.

**Note.** Section 19.14 Undersmoothing. Source passage: Ch_19/Ch_19.md, lines 599-606; manuscript p. 689.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/NormalLimits.lean#L276-L324)

---

### Definition (19.15 Nadaraya-Watson conditional variance estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.11 nonparametric residuals and leave-one-out prediction errors)

**Statement.**
Since $\sigma^{2}(x)$ is the CEF of $e^{2}$ given $X$ it can be estimated by nonparametric regression. For example, the ideal NW estimator (if $e$ were observed) is

$$
    \bar{\sigma}^{2}(x)=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) e _ {i}^{2}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} .
$$

Since the errors $e$ are not observed, we need to replace them with an estimator. A simple choice are the residuals $\widehat{e} _ {i}=Y _ {i}-\widehat{m}\left(X _ {i}\right)$. A better choice are the leave-one-out prediction errors $\widetilde{e} _ {i}=Y _ {i}-\widehat{m} _ {-i}\left(X _ {i}\right)$. The latter are recommended for variance estimation as they are not subject to overfitting. With this substitution the NW estimator of the conditional variance is

$$
    \widehat{\sigma}^{2}(x)=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) \widetilde{e} _ {i}^{2}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} . \qquad (19.17)
$$

**Note (addendum).** Mathematical completion: Repairing $\widehat{m} _ {-i}(X _ {i})$ to $\widetilde{m} _ {-i}(X _ {i})$ in the prose definition of $\widetilde{e} _ {i}$, formula (19.17) is well-defined and satisfies $\widehat{\sigma}^{2}(x) \ge 0$ deterministically whenever $\sum _ {i=1}^{n} K((X _ {i} - x)/h) \gt 0$ and each $\widetilde{m} _ {-i}(X _ {i})$ is finite. Let $h _ {1}$ denote the first-step bandwidth used to form $\widetilde{m} _ {-i}$ and $h _ {2}$ the second-step bandwidth in (19.17). To see why Fan and Yao (1998, Theorem 1) obtain first-order asymptotic equivalence $\sqrt{n h _ {2}}(\widehat{\sigma}^{2}(x) - \bar{\sigma}^{2}(x)) \xrightarrow{p} 0$ with the infeasible estimator $\bar{\sigma}^{2}(x)$: write $\widetilde{e} _ {i} = e _ {i} + \Delta _ {i}$ with $\Delta _ {i} := m(X _ {i}) - \widetilde{m} _ {-i}(X _ {i})$, so $\widetilde{e} _ {i}^{2} - e _ {i}^{2} = 2e _ {i}\Delta _ {i} + \Delta _ {i}^{2}$ and $\widehat{\sigma}^{2}(x) - \bar{\sigma}^{2}(x) = \widehat{f} _ {h _ {2}}(x)^{-1}\bigl(2(n h _ {2})^{-1}\sum _ {i=1}^{n} K((X _ {i} - x)/h _ {2})e _ {i}\Delta _ {i} + (n h _ {2})^{-1}\sum _ {i=1}^{n} K((X _ {i} - x)/h _ {2})\Delta _ {i}^{2}\bigr)$. Under $C^{2}$ smoothness, $f \gt 0$ on a neighborhood $𝒩$ of $x$, and $\sup _ {v \in 𝒩}𝔼[e^{4} \mid X = v] \lt \infty$, uniform local convergence gives $\max _ {X _ {i} \in 𝒩}\vert\Delta _ {i}\vert = O _ {p}(h _ {1}^{2} + (\log n / (n h _ {1}))^{1/2})$ (`Li and Racine (2007, Theorem 2.6 and Theorem 2.11)`), so the quadratic error $\Delta _ {i}^{2}$ contributes $O _ {p}(h _ {1}^{4} + (\log n)/(n h _ {1}))$, while the linear cross-term averages mean-zero noise $e _ {i}$ against $\Delta _ {i}$ and achieves smaller order $O _ {p}((n h _ {2})^{-1/2}(h _ {1}^{2} + (n h _ {1})^{-1/2})) = o _ {p}((n h _ {2})^{-1/2})$ whenever $h _ {1} \to 0$ and $n h _ {1} \to \infty$; hence $\sqrt{n h _ {2}}(\widehat{\sigma}^{2}(x) - \bar{\sigma}^{2}(x)) = o _ {p}(1)$ provided $n h _ {2}(h _ {1}^{4} + (\log n)/(n h _ {1}))^{2} \to 0$ (which holds automatically when $h _ {1} \asymp n^{-1/5}$ and $h _ {2} \asymp n^{-1/5}$, since $n^{-1/5}(n^{-4/5})^{2}\cdot n = n^{-4/5} \to 0$!).

**Note.** The bandwidth for $\widehat{\sigma}^2(x)$ may be selected separately from that for $\widehat{m}(x)$ using ROT or cross-validation on $\widetilde{e} _ i^2$. Nadaraya-Watson guarantees $\widehat{\sigma}^2(x) \geq 0$, and Fan and Yao (1998) show that $\widehat{\sigma}^2(x)$ shares the asymptotic distribution of the infeasible estimator $\bar{\sigma}^2(x)$. Section 19.15 Conditional Variance Estimation. Source passage: Ch_19/Ch_19.md, lines 620-630; manuscript p. 689-690.

**Note (references).** (1) Fan, Jianqing and Qiwei Yao (1998): “Efficient estimation of conditional variance functions in stochastic regression,” *Biometrika*, 85, 645-660. · [DOI 10.1093/biomet/85.3.645](https://doi.org/10.1093/biomet/85.3.645) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

---

### Result (19.16 exact conditional variance of local polynomial estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.5 local polynomial estimator)

**Regime.** independent observations conditional on regressor vector X with heteroskedastic error covariance D = diag(sigma^2(X_1), ..., sigma^2(X_n)); inherited: Definition (19.1 nonparametric regression model), Definition (19.5 local polynomial estimator)

**Delivers.** exact finite-sample conditional covariance matrix V\_{beta-hat}(x) = (Z'KZ)^{-1}(Z'KDKZ)(Z'KZ)^{-1}

**Statement.**

$$
    𝑽 _ {\widehat{\beta}}(x)=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑲 𝑫 𝑲 𝒁\right)\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}
$$

where $𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma^{2}\left(X _ {1}\right), \ldots \sigma^{2}\left(X _ {n}\right)\right)$.

**Proof.**
It is relatively straightforward to calculate the exact conditional variance of the Nadaraya-Watson, local linear, or local polynomial estimator. The estimators can be written as

$$
    \widehat{\beta}(x)=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑲 𝒀\right)=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑲 𝒎\right)+\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑲 𝒆\right)
$$

where $𝒎$ is the $n \times 1$ vector of means $m\left(X _ {i}\right)$. The first component is a function only of the regressors and the second is linear in the error $𝒆$. Thus conditionally on the regressors $𝑿$,

**Note (addendum).** Mathematical completion: Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent with $𝔼[e _ {i} \mid X _ {i}] = 0$ and $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i}) \lt \infty$ a.s., and evaluate on the $\sigma(𝑿)$-measurable event $\lbrace\det(𝒁^{\prime}𝑲𝒁) \gt 0\rbrace$ (which holds if and only if at least $p + 1$ observations have distinct $X _ {i}$ in $\lbrace v : K((v - x)/h) \gt 0\rbrace$). By mutual independence of $((e _ {i}, X _ {i})) _ {i=1}^{n}$, the error vector $𝒆 = (e _ {1}, \dots, e _ {n})^{\prime}$ satisfies $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s. and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \mathop{\mathrm{diag}}\nolimits(\sigma^{2}(X _ {1}), \dots, \sigma^{2}(X _ {n})) = 𝑫$ a.s. On $\lbrace\det(𝒁^{\prime}𝑲𝒁) \gt 0\rbrace$, the $(p + 1) \times n$ smoother matrix $𝑨(𝑿) := (𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲$ and conditional mean vector $𝑨(𝑿)𝒎$ are $\sigma(𝑿)$-measurable, so $\widehat{\beta}(x) - 𝔼[\widehat{\beta}(x) \mid 𝑿] = 𝑨(𝑿)𝒆$; since $𝑲^{\prime} = 𝑲$ and $(𝒁^{\prime}𝑲𝒁)^{-1}$ is symmetric, $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}(x) \mid 𝑿] = 𝑨(𝑿)𝔼[𝒆𝒆^{\prime} \mid 𝑿]𝑨(𝑿)^{\prime} = (𝒁^{\prime}𝑲𝒁)^{-1}(𝒁^{\prime}𝑲𝑫𝑲𝒁)(𝒁^{\prime}𝑲𝒁)^{-1}$. Because $𝑫 \ge 0$, $𝑽 _ {\widehat{\beta}}(x)$ is symmetric positive semidefinite, and $𝑽 _ {\widehat{\beta}}(x) \gt 0$ whenever at least $p + 1$ distinct $X _ {i}$ satisfy $K((X _ {i} - x)/h) \gt 0$ and $\sigma^{2}(X _ {i}) \gt 0$.

**Note.** Derived immediately before the statement by decomposing $\widehat{\beta}(x)$ into its nonrandom conditional-mean term $(𝒁'𝑲𝒁)^{-1}(𝒁'𝑲𝒎)$ and its linear-in-error term $(𝒁'𝑲𝒁)^{-1}(𝒁'𝑲𝒆)$. Section 19.16 Variance Estimation and Standard Errors. Source passage: Ch_19/Ch_19.md, lines 648-652; proof lines 640-646; manuscript p. 690.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/ConditionalVariance.lean#L303-L369). Also: [`result_19_16_exact_conditional_variance_local_ll`](../../../lean/Hansen_METRICS/Ch19/ConditionalVariance.lean#L433-L474)

---

### Definition (19.16 variance estimators and standard errors for kernel regression)

**Depends on:** Definition 19.1, Definition (19.5 local polynomial estimator), Definition (19.11 nonparametric residuals and leave-one-out prediction errors), Definition (19.15 Nadaraya-Watson conditional variance estimator)

**Statement.**
A White-type estimator can be formed by replacing $\sigma^{2}\left(X _ {i}\right)$ with the squared residuals $\widehat{e} _ {i}^{2}$ or prediction errors $\widetilde{e} _ {i}^{2}$

$$
    \widehat{𝑽} _ {\widehat{\beta}}(x)=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} Z _ {i}(x) Z _ {i}(x)^{\prime} \widetilde{e} _ {i}^{2}\right)\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} . \qquad (19.18)
$$

Alternatively, $\sigma^{2}\left(X _ {i}\right)$ could be replaced with an estimator such as (19.17) evaluated at $\widehat{\sigma}^{2}\left(X _ {i}\right)$ or $\widehat{\sigma}^{2}(x)$.

A simple option is the asymptotic formula

$$
    \widehat{V} _ {\widehat{m}(x)}=\frac{R _ {K} \widehat{\sigma}^{2}(x)}{n h \widehat{f}(x)}
$$

with $\widehat{\sigma}^{2}(x)$ from (19.17) and $\widehat{f}(x)$ a density estimator such as

$$
    \widehat{f}(x)=\frac{1}{n b} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{b}\right) \qquad (19.19)
$$

where $b$ is a bandwidth. (See Chapter 17 of *Probability and Statistics for Economists*.)

In general we recommend (19.18) calculated with prediction errors as this is the closest analog of the finite sample covariance matrix.

For local linear and local polynomial estimators the estimator $\widehat{V} _ {\widehat{m}(x)}$ is the first diagonal element of the matrix $\widehat{𝑽} _ {\widehat{\beta}}(x)$. For any of the variance estimators a standard error for $\widehat{m}(x)$ is the square root of $\widehat{V} _ {\widehat{m}(x)}$.

**Referenced equations:**

$$
    \widehat{\sigma}^{2}(x)=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) \widetilde{e} _ {i}^{2}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} . \qquad (19.17)
$$

**Note (addendum).** Mathematical completion: Whenever $\det(𝒁^{\prime}𝑲𝒁) \gt 0$ and $\widetilde{e} _ {i}$ are finite, the middle matrix $\sum _ {i=1}^{n} K((X _ {i} - x)/h)^{2}\widetilde{e} _ {i}^{2}Z _ {i}(x)Z _ {i}(x)^{\prime}$ in (19.18) is a sum of symmetric positive semidefinite outer products, guaranteeing $\widehat{𝑽} _ {\widehat{\beta}}(x) \ge 0$ and $\widehat{V} _ {\widehat{m}(x)} = e _ {1}^{\prime}\widehat{𝑽} _ {\widehat{\beta}}(x)e _ {1} \ge 0$ so $\sqrt{\widehat{V} _ {\widehat{m}(x)}}$ is real and nonnegative on every such sample. Under the hypotheses of `Theorem 19.9` with $nh/\log n \to \infty$ (so $\max _ {\vert X _ {i}-x\vert\le ah}\vert m(X _ {i}) - \widetilde{m} _ {-i}(X _ {i})\vert = o _ {p}(1){}$), expanding $\widetilde{e} _ {i}^{2} = e _ {i}^{2} + 2e _ {i}(m(X _ {i}) - \widetilde{m} _ {-i}(X _ {i})) + (m(X _ {i}) - \widetilde{m} _ {-i}(X _ {i}))^{2}$ inside (19.18) gives $(nh)^{-1}𝑨 _ {h}^{-1}\bigl(\sum _ {i=1}^{n} K(U _ {i})^{2}\widetilde{e} _ {i}^{2}Z _ {i}(x)Z _ {i}(x)^{\prime}\bigr)𝑨 _ {h}^{-1} = (nh)^{-1}\sum _ {i=1}^{n} K(U _ {i})^{2}e _ {i}^{2}(Z _ {i}^{\ast}(U _ {i})Z _ {i}^{\ast}(U _ {i})^{\prime}) + o _ {p}(1) \xrightarrow{p} \sigma^{2}(x)f(x)\mathop{\mathrm{diag}}\nolimits(R _ {K}, \int u^{2}K(u)^{2}\thinspace du)$ (for $p = 1$, since $𝔼[e^{2} \mid X = v] = \sigma^{2}(v)$ and $\sup _ {v\in 𝒩}𝔼[\vert e\vert^{r} \mid X = v] \lt \infty$, $r \gt 2$, yields a truncated WLLN for $e _ {i}^{2}$), proving ratio-consistency $nh\widehat{V} _ {\widehat{m}(x)} \xrightarrow{p} R _ {K}\sigma^{2}(x)/f(x)$. Crucially, the sandwich estimator (19.18) is also **automatically boundary-consistent** for local linear regression (`Theorem 19.6`), satisfying $nh\widehat{V} _ {\widehat{m} _ {\mathrm{LL}}(\underline{x})} \xrightarrow{p} R _ {K}^{\ast}\sigma^{2}(\underline{x}+)/f(\underline{x}+)$, whereas the naive asymptotic plug-in formula $R _ {K}\widehat{\sigma}^{2}(x)/(nh\widehat{f}(x))$ is *inconsistent* for $\widehat{m} _ {\mathrm{LL}}$ at a boundary point $\underline{x}$ because $\widehat{f}(\underline{x}) \xrightarrow{p} \frac{1}{2}f(\underline{x}+)$ produces $2R _ {K}\sigma^{2}(\underline{x}+)/f(\underline{x}+) \ne R _ {K}^{\ast}\sigma^{2}(\underline{x}+)/f(\underline{x}+)$ (for the Rectangular kernel at $\underline{x}$, $R _ {K}^{\ast} = 8R _ {K}$ is four times $2R _ {K}$; Ruppert and Wand (1994, Remark 4)).

**Note.** Section 19.16 Variance Estimation and Standard Errors. Source passage: Ch_19/Ch_19.md, lines 654-678; manuscript p. 690-691.

**Note (references).** (1) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

---

### Definition (19.17 pointwise confidence intervals)

**Depends on:** Definition (19.16 variance estimators and standard errors for kernel regression)

**Statement.**
We can construct asymptotic confidence intervals. An 95\% interval for $m(x)$ is

$$
    \widehat{m}(x) \pm 1.96 \sqrt{\widehat{V} _ {\widehat{m}(x)}} . \qquad (19.20)
$$

This confidence interval can be plotted along with $\widehat{m}(x)$ to assess precision.

It should be noted, however, that this confidence interval has two unusual properties. First, it is pointwise in $x$, meaning that it is designed to have coverage probability at each $x$ not uniformly across $x$. Thus they are typically called **pointwise confidence intervals**.

**Note (addendum).** Mathematical completion: Let $z _ {1-\alpha/2} = \Phi^{-1}(1 - \alpha/2)$ denote the standard normal quantile ($z _ {0.975} \approx 1.95996 \simeq 1.96$ for $1 - \alpha = 0.95$). Under `Theorem 19.9` with $\sigma^{2}(x) \gt 0$, ratio-consistent variance estimation $nh\widehat{V} _ {\widehat{m}(x)} \xrightarrow{p} V(x) := R _ {K}\sigma^{2}(x)/f(x) \gt 0$, and an AIMSE-rate bandwidth $h _ {n} = c n^{-1/5}$ ($c \gt 0$, so $\sqrt{nh _ {n}}\thinspace h _ {n}^{2} = c^{5/2}$), `Theorem 6.7` yields $\frac{\widehat{m}(x) - m(x)}{\sqrt{\widehat{V} _ {\widehat{m}(x)}}} \xrightarrow{d} \mathrm{N}(\mu _ {b}(x), 1)$ with asymptotic bias-to-standard-error shift $\mu _ {b}(x) := c^{5/2}B(x)/\sqrt{V(x)}$. Consequently, the exact limiting pointwise coverage probability of $\widehat{m}(x) \pm z _ {1-\alpha/2}\sqrt{\widehat{V} _ {\widehat{m}(x)}}$ for the true $m(x)$ is $\Phi(z _ {1-\alpha/2} - \mu _ {b}(x)) - \Phi(-z _ {1-\alpha/2} - \mu _ {b}(x))$, which is **strictly less than $1 - \alpha$** whenever $B(x) \ne 0$ (since $\mu \mapsto \Phi(z - \mu) - \Phi(-z - \mu)$ is strictly maximized at $\mu = 0$), whereas its limiting coverage for the smoothed pseudo-true target $m(x) + h _ {n}^{2}B(x)$—or for $m(x)$ itself under undersmoothing $n h _ {n}^{5} \to 0$ (`Theorem 19.10`)—equals $1 - \alpha$. Moreover, for any two distinct interior points $x _ {1} \ne x _ {2}$, $\mathop{\mathrm{cov}}\nolimits(\sqrt{nh}\widehat{g}(x _ {1}), \sqrt{nh}\widehat{g}(x _ {2})) = O(h) \to 0$ makes $\widehat{m}(x _ {1})$ and $\widehat{m}(x _ {2})$ asymptotically independent, so $\sup _ {x \in [\xi _ {1}, \xi _ {2}]}\vert\widehat{m}(x) - m(x) - h^{2}B(x)\vert/\sqrt{\widehat{V} _ {\widehat{m}(x)}}$ diverges at rate $\sqrt{2\log(1/h)}$ and (19.20) has asymptotic simultaneous coverage ${0}$ as a uniform band over $[\xi _ {1}, \xi _ {2}]$.

**Note.** Because smoothing bias $h^2 B(x)$ is not estimated in (19.20), at AIMSE-optimal bandwidths the interval covers the smoothed pseudo-true value $m(x) + h^2 B(x)$ rather than $m(x)$ pointwise. Section 19.17 Confidence Bands. Source passage: Ch_19/Ch_19.md, lines 682-690; manuscript p. 691.

---

### Definition (19.20 clustered local linear estimator and delete-cluster prediction errors)

**Depends on:** Definition 19.1, Definition (19.4 local linear estimator)

**Statement.**
Clustered observations are $\left(Y _ {i g}, X _ {i g}\right)$ for individuals $i=1, \ldots, n _ {g}$ in cluster $g=1, \ldots, G$. The model is

$$
    \begin{aligned}
    Y _ {i g} & =m\left(X _ {i g}\right)+e _ {i g} \cr
    𝔼\left[e _ {i g} \mid 𝑿 _ {g}\right] & =0
    \end{aligned}
$$

where $𝑿 _ {g}$ is the stacked $X _ {i g}$. The assumption is that the clusters are mutually independent. Dependence within each cluster is unstructured.

Write

$$
    Z _ {i g}(x)=\binom{1}{X _ {i g}-x} .
$$

Stack $Y _ {i g}, e _ {i g}$ and $Z _ {i g}(x)$ into cluster-level variables $𝒀 _ {g}, 𝒆 _ {g}$ and $𝒁 _ {g}(x)$. Let $𝑲 _ {g}(x)=\mathop{\mathrm{diag}}\nolimits\left\lbrace K\left(\frac{X _ {i g}-x}{h}\right)\right\rbrace$. The local linear estimator can be written as

$$
    \begin{aligned}
    \widehat{\beta}(x) & =\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} K\left(\frac{X _ {i g}-x}{h}\right) Z _ {i g}(x) Z _ {i g}(x)^{\prime}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} K\left(\frac{X _ {i g}-x}{h}\right) Z _ {i g}(x) Y _ {i g}\right) \cr
    & =\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒀 _ {g}\right) . \qquad (19.21)
    \end{aligned}
$$

The local linear estimator $\widehat{m}(x)=\widehat{\beta} _ {1}(x)$ is the intercept in (19.21).

The natural method to obtain prediction errors is by delete-cluster regression. The delete-cluster estimator of $\beta$ is

$$
    \widetilde{\beta} _ {(-g)}(x)=\left(\sum _ {j \neq g} 𝒁 _ {j}(x)^{\prime} 𝑲 _ {j}(x) 𝒁 _ {j}(x)\right)^{-1}\left(\sum _ {j \neq g} 𝒁 _ {j}(x)^{\prime} 𝑲 _ {j}(x) 𝒀 _ {j}\right) . \qquad (19.22)
$$

The delete-cluster estimator of $m(x)$ is the intercept $\widetilde{m} _ {1}(x)=\widetilde{\beta} _ {1(-g)}(x)$ from (19.22). The delete-cluster prediction error for observation $i g$ is

$$
    \widetilde{e} _ {i g}=Y _ {i g}-\widetilde{\beta} _ {1(-g)}\left(X _ {i g}\right) . \qquad (19.23)
$$

Let $\widetilde{𝒆} _ {g}$ be the stacked $\widetilde{e} _ {i g}$ for cluster $g$.

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{\beta}(x)$ in (19.21) requires at least two observations across all $G$ clusters with distinct $X _ {i g}$ in $\lbrace v : K((v - x)/h) \gt 0\rbrace$, while well-posedness of $\widetilde{\beta} _ {(-g)}(X _ {ig})$ in (19.22)–(19.23) requires $G \ge 2$ and at least two observations outside cluster $g$ ($j \ne g$) with distinct $X _ {\ell j}$ in $\lbrace v : K((v - X _ {ig})/h) \gt 0\rbrace$. Notice that the full-cluster conditional mean-independence condition $𝔼[e _ {ig} \mid 𝑿 _ {g}] = 0$ is strictly stronger than marginal $𝔼[e _ {ig} \mid X _ {ig}] = 0$ and is essential here: if $𝔼[e _ {ig} \mid X _ {ig}] = 0$ held while $e _ {i g}$ correlated with peer regressors $X _ {\ell g}$ ($\ell \ne i$) in the same cluster, conditioning on $𝑿$ would fail $𝔼[e _ {ig} \mid 𝑿] = 0$ and bias (19.21). Under mutual independence across clusters $g = 1, \dots, G$ and $𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$, $\widetilde{\beta} _ {1(-g)}(X _ {ig})$ is a function solely of $((𝒀 _ {j}, 𝑿 _ {j})) _ {j \ne g}$ and $X _ {i g}$, so $𝔼[e _ {ig} \mid 𝑿 _ {g}, ((𝒀 _ {j}, 𝑿 _ {j})) _ {j \ne g}] = 𝔼[e _ {ig} \mid 𝑿 _ {g}] = 0$ makes $m(X _ {ig}) - \widetilde{\beta} _ {1(-g)}(X _ {ig})$ conditionally orthogonal to $e _ {i g}$ (whereas leave-one-unit-out $\widetilde{m} _ {-ig}(X _ {ig})$ retains same-cluster outcomes $Y _ {\ell g}$, $\ell \ne i$, whose errors $e _ {\ell g}$ correlate with $e _ {i g}$). Computationally, letting $𝑴(x) := \sum _ {j=1}^{G}𝒁 _ {j}(x)^{\prime}𝑲 _ {j}(x)𝒁 _ {j}(x) \in ℝ^{2 \times 2}$ and $𝑴 _ {g}(x) := 𝒁 _ {g}(x)^{\prime}𝑲 _ {g}(x)𝒁 _ {g}(x) \in ℝ^{2 \times 2}$, $\widetilde{\beta} _ {(-g)}(x) = (𝑴(x) - 𝑴 _ {g}(x))^{-1}(𝑴(x)\widehat{\beta}(x) - 𝒁 _ {g}(x)^{\prime}𝑲 _ {g}(x)𝒀 _ {g})$ requires only subtracting cluster $g$'s ${2 \times 2}$ and ${2 \times 1}$ sufficient statistics at $x = X _ {i g}$.

**Note.** Section 19.20 Clustered Observations. Source passage: Ch_19/Ch_19.md, lines 728-768; manuscript p. 693-694.

---

### Definition (19.20 clustered variance estimator and delete-cluster cross-validation)

**Depends on:** Definition (19.20 clustered local linear estimator and delete-cluster prediction errors)

**Statement.**
The variance of (19.21), conditional on the regressors $𝑿$, is

$$
    𝑽 _ {\widehat{\beta}}(x)=\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝑺 _ {g}(x) 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1} \qquad (19.24)
$$

where $𝑺 _ {g}=𝔼\left[𝒆 _ {g} 𝒆 _ {g}^{\prime} \mid 𝑿 _ {g}\right]$. The covariance matrix (19.24) can be estimated by replacing $𝑺 _ {g}$ with an estimator of $𝒆 _ {g} 𝒆 _ {g}^{\prime}$. Based on analogy with regression estimation we suggest the delete-cluster prediction errors $\widetilde{𝒆} _ {g}$ as they are not subject to over-fitting. This covariance matrix estimator using this choice is

$$
    \widehat{𝑽} _ {\widehat{\beta}}(x)=\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x) 𝑲 _ {g}(x) \widetilde{𝒆} _ {g} \widetilde{𝒆} _ {g}^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x) 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1} . \qquad (19.25)
$$

The standard error for $\widehat{m}(x)$ is the square root of the first diagonal element of $\widehat{𝑽} _ {\widehat{\beta}}(x)$.

There is no current theory on how to select the bandwidth $h$ for nonparametric regression using clustered observations. The Fan-Ghybels ROT bandwidth $h _ {\text {rot }}$ is designed for independent observations so is likely to be a crude choice in the case of clustered observations. Standard cross-validation has similar limitations. A practical alternative is to select the bandwidth $h$ to minimize a delete-cluster cross-valiation criterion. While there is no formal theory to justify this choice, it seems like a reasonable option. The delete-cluster CV criterion is

$$
    \mathrm{CV}(h)=\frac{1}{n} \sum _ {g=1}^{G} \sum _ {i=1}^{n _ {g}} \widetilde{e} _ {i g}^{2}
$$

where $\widetilde{e} _ {i g}$ are the delete-cluster prediction errors (19.23). The delete-cluster CV bandwidth is the value which minimizes this function:

$$
    h _ {\mathrm{cv}}=\underset{h \geq h _ {\ell}}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(h) .
$$

As for the case of conventional cross-validation, it may be valuable to plot $\mathrm{CV}(h)$ against $h$ to verify that the minimum has been obtained and to assess sensitivity.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta}(x) & =\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} K\left(\frac{X _ {i g}-x}{h}\right) Z _ {i g}(x) Z _ {i g}(x)^{\prime}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} K\left(\frac{X _ {i g}-x}{h}\right) Z _ {i g}(x) Y _ {i g}\right) \cr
    & =\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒀 _ {g}\right) . \qquad (19.21)
    \end{aligned}
$$

$$
    \widetilde{e} _ {i g}=Y _ {i g}-\widetilde{\beta} _ {1(-g)}\left(X _ {i g}\right) . \qquad (19.23)
$$

**Note (printed slip).** In equation (19.25), the leading factor $𝒁 _ g(x)$ in both the middle sum $\sum _ {g=1}^G 𝒁 _ g(x) 𝑲 _ g(x) \widetilde{𝒆} _ g \widetilde{𝒆} _ g' 𝑲 _ g(x) 𝒁 _ g(x)$ and the final inverse $(\sum _ {g=1}^G 𝒁 _ g(x) 𝑲 _ g(x) 𝒁 _ g(x))^{-1}$ omits the transpose prime; read $𝒁 _ g(x)'$ in both places to match (19.24) and make the matrix products conformable.

**Note (addendum).** Mathematical completion: In (19.24), $𝑺 _ {g}(x)$ denotes $𝑺 _ {g}(𝑿 _ {g}) = 𝔼[𝒆 _ {g}𝒆 _ {g}^{\prime} \mid 𝑿 _ {g}]$ (which depends on the $n _ {g} \times 1$ cluster regressor vector $𝑿 _ {g}$ rather than the scalar evaluation point $x$); under mutual independence across clusters $g = 1, \dots, G$ and $𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$, $\mathop{\mathrm{cov}}\nolimits(𝒆 _ {g}, 𝒆 _ {j} \mid 𝑿) = 𝟎$ for $g \ne j$ yields (19.24) whenever $𝑴(x) := \sum _ {g=1}^{G}𝒁 _ {g}(x)^{\prime}𝑲 _ {g}(x)𝒁 _ {g}(x) \gt 0$. With the missing transpose primes restored on $𝒁 _ {g}(x)^{\prime}$ in (19.25), the meat matrix $\sum _ {g=1}^{G}𝒖 _ {g}(x)𝒖 _ {g}(x)^{\prime}$ ($𝒖 _ {g}(x) := 𝒁 _ {g}(x)^{\prime}𝑲 _ {g}(x)\widetilde{𝒆} _ {g}$) is a sum of outer products, ensuring $\widehat{𝑽} _ {\widehat{\beta}}(x) \ge 0$ in every finite sample. Asymptotic consistency and normality of $\widehat{m}(x)$ and $\widehat{𝑽} _ {\widehat{\beta}}(x)$ under clustering require the effective number of independent clusters in the local window to diverge: under uniformly bounded cluster sizes $\sup _ {g} n _ {g} \le \bar{N} \lt \infty$ (or the non-dominating cluster condition $(\max _ {1 \le g \le G} n _ {g}^{2})/(\sum _ {g=1}^{G} n _ {g}) \to 0$ of Hansen and Lee (2019, Theorem 2)), this holds when $h \to 0$ and $nh \to \infty$ (hence $Gh \to \infty$), with asymptotic variance of order $(G h)^{-1}$ when within-cluster regressors and errors are strongly correlated. Furthermore, although the text notes there is no asymptotic optimality theory yet for delete-cluster CV, the exact finite-sample expectation identity of `Theorem 19.7` **does** extend to delete-cluster CV: because $𝔼[e _ {ig} \mid 𝑿 _ {g}, ((𝒀 _ {j}, 𝑿 _ {j})) _ {j \ne g}] = 0$, the cross-term vanishes identically and $𝔼[\mathrm{CV} _ {\mathrm{cl}}(h)] = \frac{1}{n}\sum _ {g=1}^{G}\sum _ {i=1}^{n _ {g}}𝔼[e _ {ig}^{2}] + \frac{1}{n}\sum _ {g=1}^{G}\sum _ {i=1}^{n _ {g}}𝔼[(\widetilde{\beta} _ {1(-g)}(X _ {ig}) - m(X _ {ig}))^{2}]$ unbiasedly estimates average out-of-cluster MSE plus noise variance (whereas standard unit-level CV picks up a nonzero bias $-2n^{-1}\sum _ {g=1}^{G}\sum _ {i \ne \ell}𝔼[w _ {i\ell,-i}e _ {\ell g}e _ {ig}]$ from intra-cluster error covariance!).

**Note.** Section 19.20 Clustered Observations. Source passage: Ch_19/Ch_19.md, lines 770-796; manuscript p. 694-695.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

[Previous part](part_04.md) · [Next part](part_06.md)
