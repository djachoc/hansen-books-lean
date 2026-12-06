[Econometrics: records](../README.md) / [`ch29`](../ch29.md) / part 6 of 6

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

---

### Procedure (29.22 Double/Debiased Machine Learning estimator)

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.14 Post-Lasso estimator), Definition (29.20 high-dimensional treatment model and auxiliary reduced forms), Procedure (29.21 post-regularization Lasso estimator)

**Statement.**
The most recent contribution to inference methods for model (29.22) is the **Double/Debiased machine learning (DML)** estimator of Chernozhukov, Chetverikov, Demirer, Duflo, Hansen, Newey, and Robins (2018). Our description will focus on linear regression estimated by Lasso, though their treatment is considerably more general. This estimation method has received considerable attention among econometricians in recent years and is considered the state-of-the-art estimation method.

1. Randomly partition the sample into $K$ independent folds $A _ {k}, k=1, \ldots, K$, of roughly equal size $n / K$.
2. Write the data matrices for each fold as $\left(𝒀 _ {k}, 𝑫 _ {k}, 𝑿 _ {k}\right)$.
3. For $k=1, \ldots, K$
    (a) Use all observations except for fold $k$ to estimate the coefficients $\gamma$ and $\eta$ in (29.23) and (29.24) by Lasso or post-Lasso. Write these leave-fold-out estimators as $\widehat{\gamma} _ {-k}$ and $\widehat{\eta} _ {-k}$.
    (b) Set $\widehat{𝑽} _ {k}=𝑫 _ {k}-𝑿 _ {k} \widehat{\gamma} _ {-k}$ and $\widehat{𝑼} _ {k}=𝒀 _ {k}-𝑿 _ {k} \widehat{\eta} _ {-k}$. These are the estimated values of $V$ and $U$ for observations in the $k^{t h}$ fold using the leave-fold-out estimators.
4. Set $\widehat{\theta} _ {\mathrm{DML}}=\left(\sum _ {k=1}^{K} \mkern0mu \widehat{𝑽} _ {k}^{\prime} \widehat{𝑽} _ {k}\right)^{-1}\left(\sum _ {k=1}^{K} \mkern0mu \widehat{𝑽} _ {k}^{\prime} \widehat{𝑼} _ {k}\right)$. Equivalently, stack $\widehat{𝑽} _ {k}$ and $\widehat{𝑼} _ {k}$ into $n \times 1$ vectors $\widehat{𝑽}$ and $\widehat{𝑼}$ and set $\widehat{\theta} _ {\mathrm{DML}}=\left(\widehat{𝑽}^{\prime} \widehat{𝑽}\right)^{-1}\left(\widehat{𝑽}^{\prime} \widehat{𝑼}\right)$.
5. Construct a conventional (heteroskedastic) standard error for $\widehat{\theta} _ {\mathrm{DML}}$.

The authors call $\widehat{\theta} _ {\mathrm{DML}}$ a **cross-fit** estimator as in the $K=2$ case it performs sample splitting in both directions and is therefore fully asymptotically efficient. The estimator as described above is labeled the "DML2" estimator by the authors. An alternative they label "DML1" is $\widehat{\theta} _ {\mathrm{DML} 1}=\sum _ {k=1}^{K}\left(\widehat{𝑽} _ {k}^{\prime} \widehat{𝑽} _ {k}\right)^{-1}\left(\widehat{𝑽} _ {k}^{\prime} \widehat{𝑼} _ {k}\right)$. They are asymptotically equivalent but DML2 is preferred.

**Referenced equations:**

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
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

**Note (printed slip).** The formula for $\widehat{\theta} _ {\mathrm{DML} 1}$ omits the averaging factor $K^{-1}$ before $\sum _ {k=1}^{K}$; read $\widehat{\theta} _ {\mathrm{DML} 1}=K^{-1}\sum _ {k=1}^{K}\left(\widehat{𝑽} _ {k}^{\prime} \widehat{𝑽} _ {k}\right)^{-1}\left(\widehat{𝑽} _ {k}^{\prime} \widehat{𝑼} _ {k}\right)$.

**Note (addendum).** Mathematical completion: Correcting $\widehat{\theta} _ {\mathrm{DML1}}$ to $K^{-1}\sum _ {k=1}^{K}(\widehat{𝑽} _ {k}^{\prime}\widehat{𝑽} _ {k})^{-1}(\widehat{𝑽} _ {k}^{\prime}\widehat{𝑼} _ {k})$ (Chernozhukov et al. (2018, Definition 3.1) and Chernozhukov et al. (2018, Definition 3.2)), assume a fixed fold count $K \ge 2$ with fold sizes $n _ {k} = \vert A _ {k}\vert \in \lbrace\lfloor n/K \rfloor, \lceil n/K \rceil\rbrace$ drawn independently of $\lbrace(Y _ {i}, D _ {i}, X _ {i})\rbrace _ {i=1}^{n}$, and note that on each training complement $A _ {-k} := \lbrace1, \dots, n\rbrace \setminus A _ {k}$ of size $n - n _ {k} \asymp \frac{K-1}{K}n$, Lasso penalty scaling uses $\lambda _ {m,-k} = C _ {m}\sqrt{(n - n _ {k})\log p}$ ($m \in \lbrace1, 2\rbrace$). Algebraically, DML2 is a convex weighted average of the fold-specific DML1 estimates, $\widehat{\theta} _ {\mathrm{DML}} = \sum _ {k=1}^{K} w _ {k}\widehat{\theta} _ {k}$ with $\widehat{\theta} _ {k} = (\widehat{𝑽} _ {k}^{\prime}\widehat{𝑽} _ {k})^{-1}(\widehat{𝑽} _ {k}^{\prime}\widehat{𝑼} _ {k})$ and $w _ {k} = (\widehat{𝑽} _ {k}^{\prime}\widehat{𝑽} _ {k})/\sum _ {\ell=1}^{K}(\widehat{𝑽} _ {\ell}^{\prime}\widehat{𝑽} _ {\ell})$, requiring only $\sum _ {k=1}^{K}\Vert\widehat{𝑽} _ {k}\Vert _ {2}^{2} \gt 0$ rather than $\Vert\widehat{𝑽} _ {k}\Vert _ {2}^{2} \gt 0$ on every fold separately, while Step 5 computes $\widehat{V} _ {\mathrm{DML}} = n^{-1}(n^{-1}\widehat{𝑽}^{\prime}\widehat{𝑽})^{-2}(n^{-1}\sum _ {k=1}^{K}\sum _ {i \in A _ {k}}\widehat{V} _ {i}^{2}(\widehat{U} _ {i} - \widehat{V} _ {i}\widehat{\theta} _ {\mathrm{DML}})^{2})$ (Chernozhukov et al. (2018, Theorem 3.2)).

**Note.** Section 29.22 Double/Debiased Machine Learning. Source passage: Ch_29/Ch_29.md, lines 907-907, 913-921; manuscript p. 949-950.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097)

---

### Theorem 29.6

**Depends on:** Theorem 29.5, Procedure (29.22 Double/Debiased Machine Learning estimator)

**Regime.** High-dimensional linear treatment model with K-fold cross-fitting; inherited: Theorem 29.5.

**Delivers.** Root-n asymptotic normality and variance-estimator consistency for the Double/Debiased Machine Learning estimator theta-hat_DML.

**Statement.**
**Theorem 29.6** Under the assumptions of Theorem 29.5,

$$
    \sqrt{n}\left(\widehat{\theta} _ {\mathrm{DML}}-\theta\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, \frac{𝔼\left[V^{2} e^{2}\right]}{\left(𝔼\left[V^{2}\right]\right)^{2}}\right) .
$$

Furthermore, the standard variance estimator for $\widehat{\theta} _ {\mathrm{DML}}$ is consistent for the asymptotic variance.

**Proof.** Not proved in source. The book says: "The proof is a straightforward extension of that for Theorem 29.5 so is omitted."

**Note (addendum).** Mathematical completion (omitted proof of linear DML normality & variance consistency, plus general Neyman-orthogonal cross-fitting theory for PLR and ATE): *Part I (Self-contained proof under `Theorem 29.5` hypotheses)*: Assume i.i.d. $(Y _ {i}, D _ {i}, X _ {i}) _ {i=1}^{n}$, fixed $K \ge 2$ ($n _ {k} = \vert A _ {k}\vert \asymp n/K$), $𝔼[V^{2}] \ge c _ {V} \gt 0$, $𝔼[V^{2}e^{2}] \ge c _ {Ve} \gt 0$, $(e, V) \mid X$ conditionally Gaussian/sub-Gaussian with uniformly bounded variances, and `Assumption 29.1` plus standardized/bounded column norms $\max _ {1 \le j \le p}(n _ {k}^{-1}𝑿 _ {k,j}^{\prime}𝑿 _ {k,j}) = O _ {p}(1)$ holding w.p.a. 1 on each training fold $A _ {-k}$ and test fold $A _ {k}$ for $S _ {\gamma}$ and $S _ {\eta}$. Using $\widehat{𝑼} _ {k} - \widehat{𝑽} _ {k}\theta = 𝒆 _ {k} - 𝑿 _ {k}(\widehat{\eta} _ {-k} - \eta) + \theta 𝑿 _ {k}(\widehat{\gamma} _ {-k} - \gamma)$ and $\widehat{𝑽} _ {k} = 𝑽 _ {k} - 𝑿 _ {k}(\widehat{\gamma} _ {-k} - \gamma)$, we have $\sqrt{n}(\widehat{\theta} _ {\mathrm{DML}} - \theta) = \bigl(n^{-1}\sum _ {k=1}^{K}\widehat{𝑽} _ {k}^{\prime}\widehat{𝑽} _ {k}\bigr)^{-1}\bigl(n^{-1/2}\sum _ {k=1}^{K}\widehat{𝑽} _ {k}^{\prime}(\widehat{𝑼} _ {k} - \widehat{𝑽} _ {k}\theta)\bigr)$. For each fixed $k \in \lbrace1, \dots, K\rbrace$, applying `Theorem 29.3` on $A _ {-k}$ (and out-of-sample sparse upper eigenvalues $\max _ {b \in B \setminus \lbrace0\rbrace} b^{\prime}𝑸 _ {n,k}b/\Vert b\Vert _ {2}^{2} = O _ {p}(1)$ on $𝑸 _ {n,k} := n _ {k}^{-1}𝑿 _ {k}^{\prime}𝑿 _ {k}$, or bounded $\lambda _ {\max}(𝔼[X _ {i}X _ {i}^{\prime}]){}$) gives $\Vert\widehat{\gamma} _ {-k} - \gamma\Vert _ {1} = O _ {p}(\Vert\gamma\Vert _ {0}\sqrt{(\log p)/n})$, $\Vert\widehat{\eta} _ {-k} - \eta\Vert _ {1} = O _ {p}(\Vert\eta\Vert _ {0}\sqrt{(\log p)/n})$, $(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝑸 _ {n,k}(\widehat{\gamma} _ {-k} - \gamma) = O _ {p}(\Vert\gamma\Vert _ {0}(\log p)/n)$, and $(\widehat{\eta} _ {-k} - \eta)^{\prime}𝑸 _ {n,k}(\widehat{\eta} _ {-k} - \eta) = O _ {p}(\Vert\eta\Vert _ {0}(\log p)/n)$, while Gaussian tails on $A _ {k}$ give $\Vert n^{-1/2}𝑿 _ {k}^{\prime}𝒆 _ {k}\Vert _ {\infty} = O _ {p}(\sqrt{\log p})$ and $\Vert n^{-1/2}𝑿 _ {k}^{\prime}𝑽 _ {k}\Vert _ {\infty} = O _ {p}(\sqrt{\log p})$. Summing over the *finite* $K$ folds: in the denominator, $n^{-1}\sum _ {k=1}^{K}\widehat{𝑽} _ {k}^{\prime}\widehat{𝑽} _ {k} = n^{-1}𝑽^{\prime}𝑽 - 2\sum _ {k=1}^{K}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}(n^{-1}𝑿 _ {k}^{\prime}𝑽 _ {k}) + \sum _ {k=1}^{K}\frac{n _ {k}}{n}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝑸 _ {n,k}(\widehat{\gamma} _ {-k} - \gamma) = 𝔼[V^{2}] + o _ {p}(1)$; in the numerator, $n^{-1/2}\sum _ {k=1}^{K}\widehat{𝑽} _ {k}^{\prime}(\widehat{𝑼} _ {k} - \widehat{𝑽} _ {k}\theta)$ ${} = n^{-1/2}𝑽^{\prime}𝒆$ ${} + \sum _ {k=1}^{K}\bigl\lbrace-(\widehat{\gamma} _ {-k} - \gamma)^{\prime}n^{-1/2}𝑿 _ {k}^{\prime}𝒆 _ {k} - ((\widehat{\eta} _ {-k} - \eta) - \theta(\widehat{\gamma} _ {-k} - \gamma))^{\prime}n^{-1/2}𝑿 _ {k}^{\prime}𝑽 _ {k} + \frac{n _ {k}}{\sqrt{n}}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝑸 _ {n,k}((\widehat{\eta} _ {-k} - \eta) - \theta(\widehat{\gamma} _ {-k} - \gamma))\bigr\rbrace$ ${} = n^{-1/2}𝑽^{\prime}𝒆 + O _ {p}((\Vert\beta\Vert _ {0} + \Vert\gamma\Vert _ {0})(\log p)/\sqrt{n})$ ${} = n^{-1/2}𝑽^{\prime}𝒆 + o _ {p}(1)$ under (29.26), so Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{n}(\widehat{\theta} _ {\mathrm{DML}} - \theta) \xrightarrow{d} \mathrm{N}(0, 𝔼[V^{2}e^{2}]/(𝔼[V^{2}])^{2})$, and applying the Step 4 argument of `Theorem 29.5` on each fold yields consistency of the heteroskedastic variance estimator. *Part II (Why general DML works under* $o _ {p}(n^{-1/4})$ *ML nuisance rates without Donsker assumptions — Chernozhukov et al. (2018, Theorem 3.1), Chernozhukov et al. (2018, Theorem 4.1), and Chernozhukov et al. (2018, Theorem 5.1))*: For general $\text{linear-in-}\theta$ scores $\psi(W; \theta, \eta) = \psi^{a}(W; \eta)\theta + \psi^{b}(W; \eta)$—including both the partially linear Robinson (1988) score $\psi(W; \theta, \ell, m) = (Y - \ell(X) - \theta(D - m(X)))(D - m(X))$ ($\ell _ {0}(X) = 𝔼[Y \mid X]$, $m _ {0}(X) = 𝔼[D \mid X]$) and the interactive binary-treatment ATE doubly robust AIPW score $\psi(W; \theta, g, m) = g(1, X) - g(0, X) + \frac{D(Y - g(1, X))}{m(X)} - \frac{(1 - D)(Y - g(0, X))}{1 - m(X)} - \theta$ under strict overlap $\varepsilon \le m _ {0}(X), \widehat{m} _ {-k}(X) \le 1 - \varepsilon$ (Kennedy (2016))—decompose each fold's score discrepancy as $n _ {k}^{-1/2}\sum _ {i \in A _ {k}}(\psi(W _ {i}; \theta _ {0}, \widehat{\eta} _ {-k}) - \psi(W _ {i}; \theta _ {0}, \eta _ {0})) = ℐ _ {3,k} + ℐ _ {4,k}$, where $ℐ _ {3,k} := 𝔾 _ {n,k}[\psi(W; \theta _ {0}, \widehat{\eta} _ {-k}) - \psi(W; \theta _ {0}, \eta _ {0})]$ is the centered empirical process on $A _ {k}$ and $ℐ _ {4,k} := \sqrt{n _ {k}}\thinspace 𝔼[\psi(W; \theta _ {0}, \widehat{\eta} _ {-k}) - \psi(W; \theta _ {0}, \eta _ {0}) \mid A _ {-k}]$ is the conditional drift. (i) *Neyman orthogonality kills first-order drift in* $ℐ _ {4,k}$: Because $\partial _ {\eta}𝔼[\psi(W; \theta _ {0}, \eta _ {0})][\eta - \eta _ {0}] = 0$, second-order pathwise Taylor expansion along $r \mapsto \eta _ {0} + r(\widehat{\eta} _ {-k} - \eta _ {0})$ leaves only a product of $L^{2}(P)$ nuisance errors—specifically $\vert ℐ _ {4,k}\vert \le \sqrt{n _ {k}}\thinspace\Vert\widehat{m} _ {-k} - m _ {0}\Vert _ {L^{2}(P)}(\Vert\widehat{\ell} _ {-k} - \ell _ {0}\Vert _ {L^{2}(P)} + \vert\theta _ {0}\vert\thinspace\Vert\widehat{m} _ {-k} - m _ {0}\Vert _ {L^{2}(P)}) = o _ {p}(1)$ for PLR and $\vert ℐ _ {4,k}\vert \le C _ {\varepsilon}\sqrt{n _ {k}}\thinspace\Vert\widehat{m} _ {-k} - m _ {0}\Vert _ {L^{2}(P)}\Vert\widehat{g} _ {-k} - g _ {0}\Vert _ {L^{2}(P)} = o _ {p}(1)$ for ATE whenever $\Vert\widehat{\eta} _ {-k} - \eta _ {0}\Vert _ {L^{2}(P)} = o _ {p}(n^{-1/4})$. (ii) *Cross-fitting kills* $ℐ _ {3,k}$ *without Donsker entropy bounds*: Conditioning on $A _ {-k}$ fixes $\widehat{\eta} _ {-k}$ while $(W _ {i}) _ {i \in A _ {k}}$ remain i.i.d., so $𝔼[ℐ _ {3,k} \mid A _ {-k}] = 0$ and $𝔼[\Vert ℐ _ {3,k}\Vert^{2} \mid A _ {-k}] \le 𝔼[\Vert\psi(W; \theta _ {0}, \widehat{\eta} _ {-k}) - \psi(W; \theta _ {0}, \eta _ {0})\Vert^{2} \mid A _ {-k}] = O _ {p}(\Vert\widehat{\eta} _ {-k} - \eta _ {0}\Vert _ {L^{2}(P)}^{2}) = o _ {p}(1)$; conditional Chebyshev's inequality (Chernozhukov et al. (2018, Lemma 6.1)) immediately gives $ℐ _ {3,k} = o _ {p}(1)$ for *arbitrary* high-complexity ML estimators (random forests, boosted trees, deep nets, Lasso, or ensembles) without Donsker class membership. For the Gaussian limit, the score bound and the subsequent Lasso argument use the column-energy upper bound $n^{-1}𝑿 _ j'𝑿 _ j\le 1$. Fixed-scale i.i.d. rows with coordinate magnitudes at most one satisfy this bound; conversely, for i.i.d. rows an almost-sure bound for every $n$ forces $\vert X _ {ij}\vert\le1$ almost surely (if $X _ {ij}^{2}\gt1$ had positive probability, all $n$ rows would exceed one with positive probability), so unbounded regressors such as Gaussian ones fall outside this version. Jointly imposing exact sample normalization and independence on raw rows would force $\vert X _ {ij}\vert=1$ almost surely: any positive-probability set with $X _ {ij}^{2}\lt1$ or $X _ {ij}^{2}\gt1$ would have positive probability of containing every row. Exact normalization by a random sample scale couples the transformed rows and requires a separate argument.

**Note.** Section 29.22 Double/Debiased Machine Learning. Source passage: Ch_29/Ch_29.md, lines 925-931; manuscript p. 950.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097) (2) Kennedy, E.H. (2016). "Semiparametric Theory and Empirical Processes in Causal Inference." In H. He, P. Wu and D.-G. Chen (eds.), Statistical Causal Inferences and Their Applications in Public Health Research, ICSA Book Series in Statistics, pp. 141-167. Springer International Publishing, Cham. · [DOI 10.1007/978-3-319-41259-7_8](https://doi.org/10.1007/978-3-319-41259-7_8) · ISBN 978-3-319-41257-3 (print) (3) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/PartialLinearCrossFit.lean#L690-L755). Proved: the result with folds of equal size, when the regressors are bounded and satisfy a restricted-eigenvalue condition. Not proved: the case of unbounded regressors. Also: [`partialLinearSample_nonvacuous_design_second_moment`](../../../lean/Hansen_METRICS/Ch29/PartialLinearNonVacuity.lean#L442-L449), [`theorem_29_6_variance_consistent`](../../../lean/Hansen_METRICS/Ch29/PartialLinearCrossFit.lean#L760-L853)

---

### Result (29.22 improved cross-fit remainder bound)

**Depends on:** Theorem 29.3, Theorem 29.5, Procedure (29.22 Double/Debiased Machine Learning estimator)

**Regime.** Independent K-fold sample splitting under the assumptions of Theorem 29.5.

**Delivers.** Improved O_p(sqrt(&#124;&#124;gamma&#124;&#124;\_0 (log p)/n)) stochastic bound on the cross-fit score interaction term.

**Statement.**
The authors argue that the DML estimator has improved sampling performance due to an improved rate of convergence of certain error terms. If we examine the proof of Theorem 29.5, one of the error bounds is (29.44), which shows that

$$
    \left\vert\left(\widehat{\gamma} _ {-k}-\gamma\right)^{\prime} \frac{1}{\sqrt{n}} 𝑿 _ {k}^{\prime} 𝒆 _ {k}\right\vert \leq O _ {p}\left(\Vert\gamma\Vert _ {0} \frac{\log p}{\sqrt{n}}\right)=o _ {p}(1) . \qquad (29.27)
$$

Hence (29.27) is $O _ {p}\left(\sqrt{\Vert\gamma\Vert _ {0} \frac{\log p}{n}}\right)$, which is of smaller order.

**Referenced equations:**

$$
    \begin{aligned}
    \left\vert(\hat{\gamma}-\gamma)^{\prime} \frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒆\right\vert & \leq\Vert\hat{\gamma}-\gamma\Vert _ {1}\left\Vert\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒆\right\Vert _ {\infty} \cr
    & \leq O _ {p}\left(\Vert\gamma\Vert _ {0} \sqrt{\frac{\log p}{n}}\right) O _ {p}(\sqrt{\log p})=O _ {p}\left(\Vert\gamma\Vert _ {0} \frac{\log p}{\sqrt{n}}\right)=o _ {p}(1) \qquad (29.44)
    \end{aligned}
$$

**Proof.**
Under sample splitting, however, we have an improved rate of convergence. The components $\widehat{\gamma} _ {-k}$ and $𝑿 _ {k}^{\prime} 𝒆 _ {k}$ are independent. Thus the left side of (29.27), conditional on $\widehat{\gamma} _ {-k}$ and $𝑿 _ {k}$, is mean zero and has conditional variance bounded by $\bar{\sigma} _ {e}^{2}\left(\widehat{\gamma} _ {-k}-\gamma\right)^{\prime} \frac{1}{n} 𝑿 _ {k}^{\prime} 𝑿 _ {k}\left(\widehat{\gamma} _ {-k}-\gamma\right)$. This is $O _ {p}\left(\Vert\gamma\Vert _ {0} \frac{\log p}{n}\right)$ by Theorem 29.3.

**Note (addendum).** Mathematical completion: Two subtle points clarify both the printed proof in line 941 and the rate-relaxation discussion in line 943: (1) *Out-of-sample Gram step in line 941*: Applying `Theorem 29.3` on the training complement $A _ {-k}$ directly bounds the *in-sample* fit $(\widehat{\gamma} _ {-k} - \gamma)^{\prime}\bigl((n - n _ {k})^{-1}𝑿 _ {-k}^{\prime}𝑿 _ {-k}\bigr)(\widehat{\gamma} _ {-k} - \gamma) = O _ {p}(\Vert\gamma\Vert _ {0}(\log p)/n)$ and $\Vert\widehat{\gamma} _ {-k} - \gamma\Vert _ {2}^{2} = O _ {p}(\Vert\gamma\Vert _ {0}(\log p)/n)$, whereas line 941 bounds the *out-of-sample* $\text{fold-}k$ quadratic form $(\widehat{\gamma} _ {-k} - \gamma)^{\prime}(n^{-1}𝑿 _ {k}^{\prime}𝑿 _ {k})(\widehat{\gamma} _ {-k} - \gamma)$. Bridging from $A _ {-k}$ to $A _ {k}$ requires either a sparse/cone upper eigenvalue bound $\max _ {b \in B(S _ {\gamma}) \setminus \lbrace0\rbrace} b^{\prime}(n _ {k}^{-1}𝑿 _ {k}^{\prime}𝑿 _ {k})b/\Vert b\Vert _ {2}^{2} = O _ {p}(1)$ or—even more cleanly under i.i.d. sampling with bounded population eigenvalues $\lambda _ {\max}(𝔼[X _ {i}X _ {i}^{\prime}]) \le C _ {X} \lt \infty$—conditioning on $A _ {-k}$ alone (not $𝑿 _ {k}$): since $(X _ {i}, e _ {i}) _ {i \in A _ {k}}$ is independent of $A _ {-k}$ with $𝔼[X _ {i}e _ {i}] = 0$ and $𝔼[e _ {i}^{2} \mid X _ {i}] \le \bar{\sigma} _ {e}^{2}$, $𝔼\bigl[\bigl\vert(\widehat{\gamma} _ {-k} - \gamma)^{\prime}n^{-1/2}𝑿 _ {k}^{\prime}𝒆 _ {k}\bigr\vert^{2} \thinspace\big\vert\thinspace A _ {-k}\bigr] = \frac{n _ {k}}{n}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝔼[e _ {i}^{2}X _ {i}X _ {i}^{\prime}] (\widehat{\gamma} _ {-k} - \gamma) \le \bar{\sigma} _ {e}^{2}C _ {X}\Vert\widehat{\gamma} _ {-k} - \gamma\Vert _ {2}^{2} = O _ {p}(\Vert\gamma\Vert _ {0}(\log p)/n)$, whence conditional Markov's inequality (`Chernozhukov et al. (2018, Lemma 6.1)`) yields $O _ {p}(\sqrt{\Vert\gamma\Vert _ {0}(\log p)/n})$. (2) *Does cross-fitting relax sparsity conditions?* In Robinson's score (4.4) used here, the numerator does *not* contain $\sqrt{n}(\widehat{\eta} _ {-k} - \eta)^{\prime}𝑸 _ {n,k}(\widehat{\eta} _ {-k} - \eta)$ (29.43) alone—only the product $\sqrt{n}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝑸 _ {n,k}(\widehat{\eta} _ {-k} - \eta)$ and $-\theta\sqrt{n}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝑸 _ {n,k}(\widehat{\gamma} _ {-k} - \gamma)$—so cross-fitting relaxes the outcome-equation sparsity requirement from $\Vert\beta\Vert _ {0}(\log p)/\sqrt{n} \to 0$ to $\Vert\beta\Vert _ {0}(\log p)/n \to 0$ plus $\Vert\gamma\Vert _ {0}^{1/2}\Vert\beta\Vert _ {0}^{1/2}(\log p)/\sqrt{n} \to 0$ (and using the alternative DML score $\psi(W; \theta, \beta, \gamma) = (Y - D\theta - X^{\prime}\beta)(D - X^{\prime}\gamma)$ of Chernozhukov et al. (2018, Theorem 4.1) eq. (4.3) eliminates the $(\widehat{\gamma} _ {-k} - \gamma)^{2}$ term as well, requiring only the product condition $\Vert\beta\Vert _ {0}\Vert\gamma\Vert _ {0}(\log p)^{2}/n \to 0$ alongside $\Vert\beta\Vert _ {0}(\log p)/n \to 0$ and $\Vert\gamma\Vert _ {0}(\log p)/n \to 0$!).

**Note.** The conditional-variance calculation using independence across folds sits immediately before the rate conclusion. Section 29.22 Double/Debiased Machine Learning. Source passage: Ch_29/Ch_29.md, lines 935-939, 942-942; proof lines 941-941; manuscript p. 950.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/CrossFitBound.lean#L52-L165)

---

[Previous part](part_05.md) · End of [`ch29`](../ch29.md)
