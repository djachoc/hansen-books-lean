[Econometrics: records](../README.md) / [`ch29`](README.md)

### Theorem 29.5

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (29.4 Holder inequality), Assumption 29.1, Theorem 29.3, Definition (29.20 high-dimensional treatment model and auxiliary reduced forms), Definition (29.21 partialing-out equation), Procedure (29.21 post-regularization Lasso estimator), Result (Schwarz Inequality B.12)

**Regime.** Linear model (29.22)-(29.23) with standardized regressors n^{-1} X_j'X_j = 1, conditional Gaussian errors e &#124; X and V &#124; X with uniformly bounded variances, lambda_1 = C_1 sqrt(n log p), lambda_2 = C_2 sqrt(n log p), p -> infinity, and (&#124;&#124;beta&#124;&#124;\_0 + &#124;&#124;gamma&#124;&#124;\_0)(log p)/sqrt(n) = o(1); inherited: Assumption 29.1.

**Delivers.** Root-n asymptotic normality and variance-estimator consistency for the post-regularization Lasso estimator theta-hat_PR.

**Statement.**
**Theorem 29.5** Suppose model (29.22)-(29.23) holds and Assumption 29.1 holds for both $\beta$ and $\gamma$. Assume that each regressor has been standardized so that $n^{-1} 𝑿 _ {j}^{\prime} 𝑿 _ {j}=1$. Suppose $e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma _ {e}^{2}(X)\right)$ and $V \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma _ {V}^{2}(X)\right)$ where $\sigma _ {e}^{2}(x) \leq \bar{\sigma} _ {e}^{2}\lt\infty$ and $\sigma _ {V}^{2}(x) \leq \bar{\sigma} _ {V}^{2}\lt\infty$. For some $C _ {1}$ and $C _ {2}$ sufficiently large the Lasso parameters satisfy $\lambda _ {1}=C _ {1} \sqrt{n \log p}$ and $\lambda _ {2}=C _ {2} \sqrt{n \log p}$. Assume $p \rightarrow \infty$ and

$$
    \left(\Vert\beta\Vert _ {0}+\Vert\gamma\Vert _ {0}\right) \frac{\log p}{\sqrt{n}}=o(1) . \qquad (29.26)
$$

Then

$$
    \sqrt{n}\left(\widehat{\theta} _ {\mathrm{PR}}-\theta\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, \frac{𝔼\left[V^{2} e^{2}\right]}{\left(𝔼\left[V^{2}\right]\right)^{2}}\right) .
$$

Furthermore, the standard variance estimator for $\widehat{\theta} _ {\mathrm{PR}}$ is consistent for the asymptotic variance.

**Referenced equations:**

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {1}\Vert b\Vert _ {\infty} . \qquad (29.2)
$$

$$
    \begin{aligned}
    Y & =D \theta+X^{\prime} \beta+e  \qquad (29.22)\cr
    𝔼[e \mid D, X] & =0
    \end{aligned}
$$

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    \left\Vert\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right\Vert _ {\infty}=O _ {p}(\sqrt{\log p}) . \qquad (29.39)
$$

**Proof.**
The idealized estimator $\widehat{\theta} _ {\mathrm{PR}}=\left(𝑽^{\prime} 𝑽\right)^{-1}\left(𝑽^{\prime} 𝑼\right)$ satisfies

$$
    \sqrt{n}\left(\widehat{\theta} _ {\mathrm{PR}}-\theta\right)=\left(n^{-1} 𝑽^{\prime} 𝑽\right)^{-1}\left(n^{-1 / 2} 𝑽^{\prime} 𝒆\right)
$$

which has the stated asymptotic distribution. The Theorem therefore holds if replacement of $(𝑽, 𝑼)$ by $(\widehat{𝑽}, \widehat{𝑼})$ is asymptotically negligible.

Since $𝒀=𝑿 \eta+\widehat{𝑽} \theta+𝑿(\widehat{\gamma}-\gamma) \theta+𝒆$,

$$
    \sqrt{n}\left(\widehat{\theta} _ {\mathrm{PR}}-\theta\right)=\sqrt{n} \frac{\widehat{𝑽}^{\prime} \widehat{𝑼}}{\widehat{𝑽}^{\prime} \widehat{𝑽}}=\frac{\frac{1}{\sqrt{n}} \widehat{𝑽}^{\prime}(\widehat{𝑽} \theta+𝑿(\widehat{\gamma}-\gamma) \theta-𝑿(\widehat{\eta}-\eta)+𝒆)}{\frac{1}{n} \widehat{𝑽}^{\prime} \widehat{𝑽}} . \qquad (29.41)
$$

The denominator equals

$$
    \frac{1}{n} \widehat{𝑽}^{\prime} \widehat{𝑽}=\frac{1}{n} 𝑽^{\prime} 𝑽-2(\widehat{\gamma}-\gamma)^{\prime} \frac{1}{n} 𝑿^{\prime} 𝑽+(\widehat{\gamma}-\gamma)^{\prime} 𝑸 _ {n}(\widehat{\gamma}-\gamma) .
$$

The numerator equals

$$
    \begin{aligned}
    \frac{1}{\sqrt{n}} \widehat{𝑽}^{\prime}(\widehat{𝑽} \theta+𝑿(\widehat{\gamma}-\gamma) \theta-𝑿(\widehat{\eta}-\eta)+𝒆) & =\frac{1}{\sqrt{n}} 𝑽^{\prime} 𝒆-(\widehat{\gamma}-\gamma)^{\prime} \frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒆-(\widehat{\eta}-\eta)^{\prime} \frac{1}{\sqrt{n}} 𝑿^{\prime} 𝑽 \cr
    & +\theta(\widehat{\gamma}-\gamma)^{\prime} \frac{1}{\sqrt{n}} 𝑿^{\prime} 𝑽+\sqrt{n}(\widehat{\gamma}-\gamma)^{\prime} 𝑸 _ {n}(\widehat{\eta}-\eta)-\theta \sqrt{n}(\widehat{\gamma}-\gamma)^{\prime} 𝑸 _ {n}(\widehat{\gamma}-\gamma) .
    \end{aligned}
$$

The terms on the right side beyond the first are asymptotically negligible because

$$
    \begin{aligned}
    & \sqrt{n}(\widehat{\gamma}-\gamma)^{\prime} 𝑸 _ {n}(\widehat{\gamma}-\gamma) \leq O _ {p}\left(\Vert\gamma\Vert _ {0} \frac{\log p}{\sqrt{n}}\right)=o _ {p}(1)  \qquad (29.42)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \sqrt{n}(\widehat{\eta}-\eta)^{\prime} 𝑸 _ {n}(\widehat{\eta}-\eta) \leq O _ {p}\left(\Vert\eta\Vert _ {0} \frac{\log p}{\sqrt{n}}\right)=o _ {p}(1) \qquad (29.43)
    \end{aligned}
$$

by Theorem 29.3 and Assumption (29.26),

$$
    \begin{aligned}
    \sqrt{n}(\widehat{\gamma}-\gamma)^{\prime} 𝑸 _ {n}(\widehat{\eta}-\eta) & \leq\left(\sqrt{n}(\widehat{\gamma}-\gamma)^{\prime} 𝑸 _ {n}(\widehat{\gamma}-\gamma)\right)^{1 / 2}\left(\sqrt{n}(\widehat{\eta}-\eta)^{\prime} 𝑸 _ {n}(\widehat{\eta}-\eta)\right)^{1 / 2} \cr
    & \leq O _ {p}\left(\Vert\gamma\Vert _ {0}^{1 / 2}\Vert\eta\Vert _ {0}^{1 / 2} \frac{\log p}{\sqrt{n}}\right)=o _ {p}(1)
    \end{aligned}
$$

by the Schwarz inequality and the above results, and

$$
    \begin{aligned}
    \left\vert(\hat{\gamma}-\gamma)^{\prime} \frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒆\right\vert & \leq\Vert\hat{\gamma}-\gamma\Vert _ {1}\left\Vert\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒆\right\Vert _ {\infty} \cr
    & \leq O _ {p}\left(\Vert\gamma\Vert _ {0} \sqrt{\frac{\log p}{n}}\right) O _ {p}(\sqrt{\log p})=O _ {p}\left(\Vert\gamma\Vert _ {0} \frac{\log p}{\sqrt{n}}\right)=o _ {p}(1) \qquad (29.44)
    \end{aligned}
$$

by Hölder's (29.2), Theorem 29.3, (29.39), and Assumption (29.26). Similarly

$$
    \begin{aligned}
    & (\widehat{\gamma}-\gamma)^{\prime} \frac{1}{\sqrt{n}} 𝑿^{\prime} 𝑽=o _ {p}(1) \cr
    & (\widehat{\eta}-\eta)^{\prime} \frac{1}{\sqrt{n}} 𝑿^{\prime} 𝑽=o _ {p}(1) .
    \end{aligned}
$$

Together we have shown that in (29.41), the replacement of $(\widehat{𝑽}, \widehat{𝑼})$ by $(\widehat{𝑽}, \widehat{𝑼})$ is asymptotically negligible.

**Note (printed slip).** In (29.41) of the proof, the middle and right-hand expressions omit subtracting $\sqrt{n}\theta$: $\sqrt{n}\frac{\widehat{𝑽}^{\prime}\widehat{𝑼}}{\widehat{𝑽}^{\prime}\widehat{𝑽}}$ equals $\sqrt{n}\widehat{\theta} _ {\mathrm{PR}}$ rather than $\sqrt{n}\left(\widehat{\theta} _ {\mathrm{PR}}-\theta\right)$, and the numerator on the right retains $\widehat{𝑽}\theta$ before the subsequent numerator expansion drops $\frac{1}{\sqrt{n}}\widehat{𝑽}^{\prime}\widehat{𝑽}\theta$.

**Note (printed slip).** The final sentence of the proof prints "the replacement of $(\widehat{𝑽}, \widehat{𝑼})$ by $(\widehat{𝑽}, \widehat{𝑼})$"; read "the replacement of $(𝑽, 𝑼)$ by $(\widehat{𝑽}, \widehat{𝑼})$" (matching the opening paragraph of the proof).

**Note (addendum).** Mathematical completion (audit of reduced-form `Assumption 29.1` and conditional normality of $U$, implicit CLT premises, and omitted proof of variance-estimator consistency): Beyond correcting the two printed slips in (29.41) and the closing sentence, four mathematical details are required for a complete proof: (1) *Applying `Theorem 29.3` to the reduced form* $Y = X^{\prime}\eta + U$ *in (29.43)*: Since $\eta = \beta + \gamma\theta$ has $\mathop{\mathrm{supp}}\nolimits(\eta) \subseteq \mathop{\mathrm{supp}}\nolimits(\beta) \cup \mathop{\mathrm{supp}}\nolimits(\gamma)$ ($\Vert\eta\Vert _ {0} \le \Vert\beta\Vert _ {0} + \Vert\gamma\Vert _ {0}$), invoking `Theorem 29.3` for $\widehat{\eta}$ requires `Assumption 29.1` to hold on the cone $B(S _ {\eta})$ for $S _ {\eta} = \mathop{\mathrm{supp}}\nolimits(\eta)$ (e.g., uniformly over all supports of size $\le \Vert\beta\Vert _ {0} + \Vert\gamma\Vert _ {0}$), because `Assumption 29.1` on $S _ {\beta}$ and $S _ {\gamma}$ separately does not by itself imply (29.13) on $S _ {\eta}$; likewise, marginal normality $e \mid X \sim \mathrm{N}(0, \sigma _ {e}^{2}(X))$ and $V \mid X \sim \mathrm{N}(0, \sigma _ {V}^{2}(X))$ only imply conditional normality (or sub-Gaussianity) of $U = e + V\theta \mid X$ when $(e, V) \mid X$ is jointly normal (for instance $e \mid (D, X) \sim \mathrm{N}(0, \sigma _ {e}^{2}(X))$, giving $U \mid X \sim \mathrm{N}(0, \sigma _ {e}^{2}(X) + \theta^{2}\sigma _ {V}^{2}(X))$ with $\sigma _ {U}^{2}(x) \le \bar{\sigma} _ {e}^{2} + \theta^{2}\bar{\sigma} _ {V}^{2} \lt \infty$; more generally, even without joint normality, marginal conditional Gaussianity makes $U \mid X$ sub-Gaussian with variance proxy $(\bar{\sigma} _ {e} + \vert\theta\vert\bar{\sigma} _ {V})^{2}$ since $𝔼[\exp(t(e + V\theta)) \mid X] \le (𝔼[\exp(2te) \mid X])^{1/2}(𝔼[\exp(2t\theta V) \mid X])^{1/2} \le \exp(t^{2}(\bar{\sigma} _ {e}^{2} + \theta^{2}\bar{\sigma} _ {V}^{2}))$, which suffices for (29.43) and $\Vert n^{-1/2}𝑿^{\prime}𝑽\Vert _ {\infty} = O _ {p}(\sqrt{\log p}){}$). (2) *Idealized CLT and denominator invertibility*: Assume i.i.d. (or triangular-array independent) observations $(Y _ {i}, D _ {i}, X _ {i}) _ {i=1}^{n}$, strict residual treatment variation $𝔼[V^{2}] \ge c _ {V} \gt 0$ (if $V = 0$ a.s., $\theta$ is unidentified and $𝔼[V^{2}] = 0$ divides by zero), and $𝔼[V^{2}e^{2}] \ge c _ {Ve} \gt 0$ (finite since $𝔼[V^{2}e^{2}] = 𝔼[𝔼[V^{2}𝔼[e^{2} \mid D, X] \mid X]] \le \bar{\sigma} _ {e}^{2}\bar{\sigma} _ {V}^{2} \lt \infty$ under $\sigma _ {e}^{2}(D, X) \le \bar{\sigma} _ {e}^{2}$, with $𝔼[Ve] = 𝔼[V𝔼[e \mid D, X]] = 0$). In the denominator line 1196, $\vert(\widehat{\gamma} - \gamma)^{\prime}n^{-1}𝑿^{\prime}𝑽\vert = n^{-1/2}\vert(\widehat{\gamma} - \gamma)^{\prime}n^{-1/2}𝑿^{\prime}𝑽\vert = o _ {p}(n^{-1/2})$ by line 1244 and $(\widehat{\gamma} - \gamma)^{\prime}𝑸 _ {n}(\widehat{\gamma} - \gamma) = o _ {p}(n^{-1/2})$ by (29.42), so $n^{-1}\widehat{𝑽}^{\prime}\widehat{𝑽} = n^{-1}𝑽^{\prime}𝑽 + o _ {p}(1) \xrightarrow{p} 𝔼[V^{2}] \gt 0$ by the WLLN (`hansen_2022_probabilitystatistics :: Theorem 7.4`), while Lyapunov's CLT yields $n^{-1/2}𝑽^{\prime}𝒆 \xrightarrow{d} \mathrm{N}(0, 𝔼[V^{2}e^{2}])$. (3) *Post-Lasso option*: If Steps 1–2 of `Procedure (29.21 post-regularization Lasso estimator)` use Post-Lasso rather than Lasso, the same bounds hold provided $𝑸 _ {n}$ also has bounded sparse maximum eigenvalues so $\vert\widehat{S} _ {1}\vert = O _ {p}(\Vert\gamma\Vert _ {0})$ and $\vert\widehat{S} _ {2}\vert = O _ {p}(\Vert\eta\Vert _ {0})$ (Belloni and Chernozhukov (2013, Theorem 2); Chernozhukov, Hansen, and Spindler (2015)). (4) *Omitted proof of variance-estimator consistency*: Let $\widehat{e} _ {i} := \widehat{U} _ {i} - \widehat{V} _ {i}\widehat{\theta} _ {\mathrm{PR}} = e _ {i} + \Delta _ {i}$ where $\Delta _ {i} := -X _ {i}^{\prime}(\widehat{\eta} - \eta) + \theta X _ {i}^{\prime}(\widehat{\gamma} - \gamma) - \widehat{V} _ {i}(\widehat{\theta} _ {\mathrm{PR}} - \theta)$, and consider $\widehat{\Sigma} _ {\mathrm{PR}} := (n^{-1}\widehat{𝑽}^{\prime}\widehat{𝑽})^{-2}(n^{-1}\sum _ {i=1}^{n}\widehat{V} _ {i}^{2}\widehat{e} _ {i}^{2})$. Under Gaussian tails, $\max _ {1 \le i \le n}\vert e _ {i}\vert = O _ {p}(\sqrt{\log n})$ and $\max _ {1 \le i \le n}\vert V _ {i}\vert = O _ {p}(\sqrt{\log n})$; since $n^{-1}\sum _ {i=1}^{n}(\widehat{V} _ {i} - V _ {i})^{2} = (\widehat{\gamma} - \gamma)^{\prime}𝑸 _ {n}(\widehat{\gamma} - \gamma) = o _ {p}(n^{-1/2})$ and $n^{-1}\sum _ {i=1}^{n}\Delta _ {i}^{2} \lesssim (\widehat{\eta} - \eta)^{\prime}𝑸 _ {n}(\widehat{\eta} - \eta) + \theta^{2}(\widehat{\gamma} - \gamma)^{\prime}𝑸 _ {n}(\widehat{\gamma} - \gamma) + (n^{-1}\widehat{𝑽}^{\prime}\widehat{𝑽})(\widehat{\theta} _ {\mathrm{PR}} - \theta)^{2} = o _ {p}(n^{-1/2})$, writing $\widehat{V} _ {i}\widehat{e} _ {i} - V _ {i}e _ {i} = (\widehat{V} _ {i} - V _ {i})e _ {i} + V _ {i}\Delta _ {i} + (\widehat{V} _ {i} - V _ {i})\Delta _ {i}$ (with $\max _ {i}\vert X _ {i}^{\prime}(\widehat{\gamma} - \gamma)\vert \le \max _ {i,j}\vert X _ {ji}\vert\thinspace\Vert\widehat{\gamma} - \gamma\Vert _ {1}$ or $\log n = O(n^{1/4}){}$) yields $n^{-1}\sum _ {i=1}^{n}(\widehat{V} _ {i}\widehat{e} _ {i} - V _ {i}e _ {i})^{2} \le O _ {p}(\log n)\cdot o _ {p}(n^{-1/2}) = o _ {p}(1)$, so Cauchy–Schwarz gives $n^{-1}\sum _ {i=1}^{n}\widehat{V} _ {i}^{2}\widehat{e} _ {i}^{2} = n^{-1}\sum _ {i=1}^{n}V _ {i}^{2}e _ {i}^{2} + o _ {p}(1) \xrightarrow{p} 𝔼[V^{2}e^{2}]$ and $\widehat{\Sigma} _ {\mathrm{PR}} \xrightarrow{p} 𝔼[V^{2}e^{2}]/(𝔼[V^{2}])^{2}$. For the Gaussian limit, the score bound and the subsequent Lasso argument use the column-energy upper bound $n^{-1}𝑿 _ j'𝑿 _ j\le 1$. Fixed-scale i.i.d. rows with coordinate magnitudes at most one satisfy this bound; conversely, for i.i.d. rows an almost-sure bound for every $n$ forces $\vert X _ {ij}\vert\le1$ almost surely (if $X _ {ij}^{2}\gt1$ had positive probability, all $n$ rows would exceed one with positive probability), so unbounded regressors such as Gaussian ones fall outside this version. Jointly imposing exact sample normalization and independence on raw rows would force $\vert X _ {ij}\vert=1$ almost surely: any positive-probability set with $X _ {ij}^{2}\lt1$ or $X _ {ij}^{2}\gt1$ would have positive probability of containing every row. Exact normalization by a random sample scale couples the transformed rows and requires a separate argument.

**Note.** Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 881-893; proof lines 1179-1249; manuscript p. 948.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov (2013): “Least squares after model selection in high-dimensional sparse models,” *Bernoulli*, 19, 521-547. · [DOI 10.3150/11-bej410](https://doi.org/10.3150/11-bej410) (2) Chernozhukov, Victor, Christian B. Hansen, and Martin Spindler (2015): “Post-selection and post-regularization inference in linear models with many controls and instruments,” *American Economic Review Papers and Proceedings*, 105, 486-490. · [DOI 10.1257/aer.p20151022](https://doi.org/10.1257/aer.p20151022) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/PartialLinearFullSample.lean#L327-L372). Proved: the result when the regressors are bounded and satisfy a restricted-eigenvalue condition. Not proved: the case of unbounded regressors. Also: [`partialLinearSample_nonvacuous`](../../../lean/Hansen_METRICS/Ch29/PartialLinearNonVacuity.lean#L262-L440), [`theorem_29_5_variance_consistent`](../../../lean/Hansen_METRICS/Ch29/PartialLinearFullSample.lean#L377-L430)
