[Econometrics: records](../README.md) / [`ch04`](../ch04.md) / part 4 of 6

### Definition (4.11 variance estimator from standardized residuals)

**Depends on:** Definition (4.10 standardized residuals)

**Statement.**
Interestingly, this is not the only method to construct an unbiased estimator for $\sigma^{2}$. An estimator constructed with the standardized residuals $\bar{e} _ {i}$ from (4.28) is

$$
    \bar{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \bar{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i}^{2} .
$$

**Referenced equations:**

$$
    \bar{e} _ {i}=\left(1-h _ {i i}\right)^{-1 / 2} \widehat{e} _ {i}, \qquad (4.28)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\bar{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}\widehat{e} _ {i}^{2} \ge 0$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ so $(1 - h _ {ii})^{-1} \in [1, \infty)$ is finite for every observation $i = 1, \dots, n$.

**Note.** Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 708-712; manuscript p. 111.

---

### Result (4.11 unbiasedness of standardized residual variance estimator)

**Depends on:** Definition (4.11 variance estimator from standardized residuals), Assumption 4.3, Exercise 4.9

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity and the standardized residuals defined; inherited: Assumptions 4.1–4.3

**Delivers.** conditional unbiasedness for the error variance

**Statement.**
You can show (see Exercise 4.9) that

$$
    𝔼\left[\bar{\sigma}^{2} \mid 𝑿\right]=\sigma^{2} \qquad (4.32)
$$

and thus $\bar{\sigma}^{2}$ is unbiased for $\sigma^{2}$ (in the homoskedastic linear regression model).

**Proof.** Not proved in source. The book says: "You can show (see Exercise 4.9) that" immediately before (4.32).

**Note (addendum).** Mathematical completion (omitted proof of (4.32)): Assume $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3` (or more generally $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s.), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event (making the result self-contained without unverified `Exercise 4.9`; if $h _ {i i} = 1$ for some $i$, as in `Example (4.16 singleton dummy variable)`, $\bar{\sigma}^{2}$ is undefined). Pulling the $\sigma(𝑿)$-measurable weights $(1 - h _ {i i})^{-1}$ out of the conditional expectation via `Theorem 2.3` and substituting $𝔼[\widehat{e} _ {i}^{2} \mid 𝑿] = (1 - h _ {ii})\sigma^{2}$ from `Result (4.10 conditional moments of residuals)` (4.27) yields $𝔼[\bar{\sigma}^{2} \mid 𝑿] = \frac{1}{n}\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}𝔼[\widehat{e} _ {i}^{2} \mid 𝑿] = \frac{1}{n}\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}(1 - h _ {ii})\sigma^{2} = \frac{1}{n}\sum _ {i=1}^{n}\sigma^{2} = \sigma^{2}$ a.s. (and if $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace \bar{h} \lt 1) = 1$, Tonelli's theorem gives $𝔼[\bar{\sigma}^{2}] = \sigma^{2}$ unconditionally). Note that $\bar{\sigma}^{2} = s^{2}$ under complete balance $h _ {ii} \equiv k/n$, whereas under homoskedastic normal errors $𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$, $\mathop{\mathrm{var}}\nolimits[s^{2} \mid 𝑿] = \frac{2\sigma^{4}}{n-k} \le \mathop{\mathrm{var}}\nolimits[\bar{\sigma}^{2} \mid 𝑿]$ with equality if and only if $𝑴𝑫 _ {0}𝑴 = 𝟎$ for $𝑴 := 𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}$ and $𝑫 _ {0} := \mathop{\mathrm{diag}}\nolimits((1 - h _ {ii})^{-1}/n - 1/(n - k))$ (indeed $\bar{\sigma}^{2} = 𝒆^{\prime}𝑨𝒆$ with $𝑨 := 𝑴\mathop{\mathrm{diag}}\nolimits((1 - h _ {ii})^{-1}/n)𝑴$, $\mathop{\mathrm{tr}}\nolimits 𝑨 = 1$ and $\mathop{\mathrm{rank}}\nolimits 𝑨 \le n - k$, so $\mathop{\mathrm{var}}\nolimits[\bar{\sigma}^{2} \mid 𝑿] = 2\sigma^{4}\mathop{\mathrm{tr}}\nolimits 𝑨^{2} \ge 2\sigma^{4}/(n - k)$ with equality iff $𝑨 = 𝑴/(n - k){}$); unequal leverages do not force strict inequality, e.g. for $n = k + 1$ the two estimators coincide ($n = 2$, $k = 1$, $𝑿 = (1, 2)^{\prime}$: $h _ {11} = 1/5$, $h _ {22} = 4/5$, and $\bar{\sigma}^{2} = s^{2} = \frac{5}{4}\widehat{e} _ {1}^{2}$).

**Note.** The book defers the proof to Exercise 4.9, which is marked UNVERIFIED (an exercise posed without a solution). Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 714-720; manuscript p. 111.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1041-L1224)

---

### Definition (4.12 mean-squared forecast error)

**Depends on:** Assumption 4.2

**Statement.**
One use of an estimated regression is to predict out-of-sample. Consider an out-of-sample realization $\left(Y _ {n+1}, X _ {n+1}\right)$ where $X _ {n+1}$ is observed but not $Y _ {n+1}$. Given the coefficient estimator $\widehat{\beta}$ the standard point estimator of $𝔼\left[Y _ {n+1} \mid X _ {n+1}\right]=X _ {n+1}^{\prime} \beta$ is $\widetilde{Y} _ {n+1}=X _ {n+1}^{\prime} \widehat{\beta}$. The forecast error is the difference between the actual value $Y _ {n+1}$ and the point forecast $\widetilde{Y} _ {n+1}$. This is the forecast error $\widetilde{e} _ {n+1}=Y _ {n+1}-\widetilde{Y} _ {n+1}$. The mean-squared forecast error (MSFE) is its expected squared value $\mathop{\mathrm{MSFE}}\nolimits _ {n}=𝔼\left[\widetilde{e} _ {n+1}^{2}\right]$.

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{Y} _ {n+1} = X _ {n+1}'\widehat{\beta}$ and $\widetilde{e} _ {n+1} = Y _ {n+1} - X _ {n+1}'\widehat{\beta}$ requires $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ ($n \ge k \ge 1$) so $\widehat{\beta}$ exists almost surely; because $\widetilde{e} _ {n+1}^{2} \ge 0$ is Borel-measurable and nonnegative, $\mathop{\mathrm{MSFE}}\nolimits _ {n} = 𝔼[\widetilde{e} _ {n+1}^{2}] \in [0, +\infty]$ is always defined in the extended reals, and is finite whenever $𝔼[e _ {n+1}^{2}] \lt \infty$, $(Y _ {n+1}, X _ {n+1}) \perp (𝒀, 𝑿)$, $𝔼\Vert X _ {n+1}\Vert^{2} \lt \infty$, and $𝔼\Vert\widehat{\beta} - \beta\Vert^{2} \lt \infty$.

**Note.** Section 4.12 Mean-Square Forecast Error. Source passage: Ch_04/Ch_04.md, lines 726-726; manuscript p. 111.

---

### Theorem 4.6

**Depends on:** Assumption 4.1, Assumption 4.2, Definition (4.12 mean-squared forecast error), Theorem 4.1, Theorem 4.2

**Regime.** i.i.d. linear regression with finite second moments; inherited: Assumptions 4.1 and 4.2

**Delivers.** mean-squared forecast error and unbiased estimation of the MSFE for a training sample of size n−1

**Statement.**
**Theorem 4.6 MSFE**

In the linear regression model (Assumption 4.2) and i.i.d. sampling (Assumption 4.1)

$$
    \mathop{\mathrm{MSFE}}\nolimits _ {n}=𝔼\left[\tilde{e} _ {n+1}^{2}\right]=\sigma^{2}+𝔼\left[X _ {n+1}^{\prime} 𝑽 _ {\widehat{\beta}} X _ {n+1}\right]
$$

where $𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$. Furthermore, $\widetilde{\sigma}^{2}$ defined in (3.46) is an unbiased estimator of $\mathop{\mathrm{MSFE}}\nolimits _ {n-1}$, because $𝔼\left[\widetilde{\sigma}^{2}\right]=\mathop{\mathrm{MSFE}}\nolimits _ {n-1}$.

**Referenced equations:**

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} . \qquad (3.46)
$$

**Proof.**
In the linear regression model $\widetilde{e} _ {n+1}=e _ {n+1}-X _ {n+1}^{\prime}(\widehat{\beta}-\beta)$ so

$$
    \mathop{\mathrm{MSFE}}\nolimits _ {n}=𝔼\left[e _ {n+1}^{2}\right]-2 𝔼\left[e _ {n+1} X _ {n+1}^{\prime}(\widehat{\beta}-\beta)\right]+𝔼\left[X _ {n+1}^{\prime}(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} X _ {n+1}\right] . \qquad (4.33)
$$

The first term in (4.33) is $\sigma^{2}$. The second term in (4.33) is zero because $e _ {n+1} X _ {n+1}^{\prime}$ is independent of $\widehat{\beta}-\beta$ and both are mean zero. Using the properties of the trace operator the third term in (4.33) is

$$
    \begin{aligned}
    & \mathop{\mathrm{tr}}\nolimits\left(𝔼\left[X _ {n+1} X _ {n+1}^{\prime}\right] 𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime}\right]\right) \cr
    & =\mathop{\mathrm{tr}}\nolimits\left(𝔼\left[X _ {n+1} X _ {n+1}^{\prime}\right] 𝔼\left[𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} \mid 𝑿\right]\right]\right) \cr
    & =\mathop{\mathrm{tr}}\nolimits\left(𝔼\left[X _ {n+1} X _ {n+1}^{\prime}\right] 𝔼\left[𝑽 _ {\widehat{\beta}}\right]\right) \cr
    & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(\left(X _ {n+1} X _ {n+1}^{\prime}\right) 𝑽 _ {\widehat{\beta}}\right)\right] \cr
    & =𝔼\left[X _ {n+1}^{\prime} 𝑽 _ {\widehat{\beta}} X _ {n+1}\right] \qquad (4.34)
    \end{aligned}
$$

where we use the fact that $X _ {n+1}$ is independent of $\widehat{\beta}$, the definition $𝑽 _ {\widehat{\beta}}=𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} \mid 𝑿\right]$, and the fact that $X _ {n+1}$ is independent of $𝑽 _ {\widehat{\beta}}$. Thus

$$
    \mathop{\mathrm{MSFE}}\nolimits _ {n}=\sigma^{2}+𝔼\left[X _ {n+1}^{\prime} 𝑽 _ {\widehat{\beta}} X _ {n+1}\right] .
$$

Under conditional homoskedasticity this simplifies to

$$
    \mathop{\mathrm{MSFE}}\nolimits _ {n}=\sigma^{2}\left(1+𝔼\left[X _ {n+1}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {n+1}\right]\right) .
$$

A simple estimator for the MSFE is obtained by averaging the squared prediction errors (3.46)

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}
$$

where $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=\widehat{e} _ {i}\left(1-h _ {i i}\right)^{-1}$. Indeed, we can calculate that

$$
    \begin{aligned}
    𝔼\left[\widetilde{\sigma}^{2}\right] & =𝔼\left[\widetilde{e} _ {i}^{2}\right] \cr
    & =𝔼\left[\left(e _ {i}-X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)\right)^{2}\right] \cr
    & =\sigma^{2}+𝔼\left[X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)\left(\widehat{\beta} _ {(-i)}-\beta\right)^{\prime} X _ {i}\right] .
    \end{aligned}
$$

By a similar calculation as in (4.34) we find

$$
    𝔼\left[\widetilde{\sigma}^{2}\right]=\sigma^{2}+𝔼\left[X _ {i}^{\prime} 𝑽 _ {\widehat{\beta} _ {(-i)}} X _ {i}\right]=\mathop{\mathrm{MSFE}}\nolimits _ {n-1} .
$$

This is the MSFE based on a sample of size $n-1$ rather than size $n$. The difference arises because the in-sample prediction errors $\widetilde{e} _ {i}$ for $i \leq n$ are calculated using an effective sample size of $n-1$, while the out-of sample prediction error $\widetilde{e} _ {n+1}$ is calculated from a sample with the full $n$ observations. Unless $n$ is very small we should expect $\mathop{\mathrm{MSFE}}\nolimits _ {n-1}$ (the MSFE based on $n-1$ observations) to be close to $\mathop{\mathrm{MSFE}}\nolimits _ {n}$ (the MSFE based on $n$ observations). Thus $\widetilde{\sigma}^{2}$ is a reasonable estimator for $\mathop{\mathrm{MSFE}}\nolimits _ {n}$.

**Note (addendum).** Mathematical completion (out-of-sample independence, conditional forecast variance, and exact rank/integrability conditions): Four mathematical points make `Theorem 4.6` completely rigorous for Lean 4: (1) *Out-of-sample independence hypothesis*: Beyond `Assumption 4.1` (which covers $i = 1, \dots, n$), the theorem requires that the augmented $(n + 1)$-sample $\lbrace(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n}), (Y _ {n+1}, X _ {n+1})\rbrace$ is i.i.d. satisfying `Assumption 4.2`—specifically $(Y _ {n+1}, X _ {n+1}) \perp (𝒀, 𝑿)$ and $(Y _ {n+1}, X _ {n+1}) \stackrel{d}{=} (Y, X)$ (counterexample if independence fails: if $Y _ {n+1} = Y _ {1}$ and $X _ {n+1} = X _ {1}$, $\widetilde{e} _ {n+1} = \widehat{e} _ {1}$ has conditional second moment $(1 - h _ {11})\sigma^{2} \lt \sigma^{2}(1 + h _ {11})$ under homoskedasticity). (2) *Exact conditional forecast-error variance given* $(𝑿, X _ {n+1})$: On $ℰ _ {n} = \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $(e _ {n+1}, X _ {n+1}) \perp (𝒆, 𝑿)$ and $𝔼[e _ {n+1} \mid X _ {n+1}] = 0$ give $𝔼[\widetilde{e} _ {n+1} \mid 𝑿, X _ {n+1}] = 𝔼[e _ {n+1} \mid X _ {n+1}] - X _ {n+1}'𝔼[\widehat{\beta} - \beta \mid 𝑿] = 0$ a.s. and $𝔼[e _ {n+1}(\widehat{\beta} - \beta)' \mid 𝑿, X _ {n+1}] = 𝔼[e _ {n+1} \mid X _ {n+1}]𝔼[\widehat{\beta} - \beta \mid 𝑿]' = 𝟎$ a.s., yielding the exact finite conditional forecast-error variance $\mathop{\mathrm{var}}\nolimits[\widetilde{e} _ {n+1} \mid 𝑿, X _ {n+1}] = 𝔼[\widetilde{e} _ {n+1}^{2} \mid 𝑿, X _ {n+1}] = \sigma _ {n+1}^{2} + X _ {n+1}'𝑽 _ {\widehat{\beta}}X _ {n+1}$ (where $\sigma _ {n+1}^{2} := 𝔼[e _ {n+1}^{2} \mid X _ {n+1}]$) **without** needing unconditional moments of $(𝑿'𝑿)^{-1}$! (3) *Unconditional* $\mathop{\mathrm{MSFE}}\nolimits _ {n}$ *via Tonelli's theorem*: Assuming $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, applying Tonelli's theorem to $\widetilde{e} _ {n+1}^{2} \ge 0$ via step (2) gives $\mathop{\mathrm{MSFE}}\nolimits _ {n} = 𝔼[𝔼[\widetilde{e} _ {n+1}^{2} \mid 𝑿, X _ {n+1}]] = \sigma^{2} + 𝔼[X _ {n+1}'𝑽 _ {\widehat{\beta}}X _ {n+1}]$ in $[0, +\infty]$; note that expanding (4.33) unconditionally in the printed proof additionally requires $𝔼\Vert\widehat{\beta}\Vert^{2} \lt \infty$ (equivalently $𝔼\Vert 𝑽 _ {\widehat{\beta}}\Vert \lt \infty$, since $\lambda _ {\min}(𝑸 _ {XX})\mathop{\mathrm{tr}}\nolimits 𝔼[𝑽 _ {\widehat{\beta}}] \le 𝔼[X _ {n+1}'𝑽 _ {\widehat{\beta}}X _ {n+1}] = \mathop{\mathrm{tr}}\nolimits(𝑸 _ {XX}𝔼[𝑽 _ {\widehat{\beta}}]) \le \lambda _ {\max}(𝑸 _ {XX})\mathop{\mathrm{tr}}\nolimits 𝔼[𝑽 _ {\widehat{\beta}}]$, which requires $n - k \gt 1$ under Gaussian regressors by `Theorem 4.3`!). (4) *Unbiasedness of* $\widetilde{\sigma}^{2}$ *for* $\mathop{\mathrm{MSFE}}\nolimits _ {n-1}$: Requires $n \gt k$ and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k \mkern5mu \forall i = 1, \dots, n) = 1$ (equivalently $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace \bar{h} \lt 1) = 1$), with $\mathop{\mathrm{MSFE}}\nolimits _ {n-1} \lt \infty$ requiring $𝔼\Vert 𝑽 _ {\widehat{\beta} _ {(-i)}}\Vert \lt \infty$ (e.g. $n - 1 - k \gt 1 \iff n \gt k + 2$ in `Theorem 4.3`).

**Note.** Section 4.12 expands the squared forecast error and then calculates the expectation of the mean squared leave-one-out prediction errors. Section 4.12 Mean-Square Forecast Error. Source passage: Ch_04/Ch_04.md, lines 781-789; proof lines 727-779; manuscript p. 112.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1278-L1714)

---

### Definition (4.13 homoskedastic covariance matrix estimator)

**Depends on:** Assumption 4.3, Definition (4.11 bias-corrected error variance estimator)

**Statement.**
For inference we need an estimator of the covariance matrix $𝑽 _ {\widehat{\beta}}$ of the least squares estimator. In this section we consider the homoskedastic regression model (Assumption 4.3).

Under homoskedasticity the covariance matrix takes the simple form

$$
    𝑽 _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}
$$

which is known up to the scale $\sigma^{2}$. In Section 4.11 we discussed three estimators of $\sigma^{2}$. The most commonly used choice is $s^{2}$ leading to the classic covariance matrix estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} . \qquad (4.35)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{𝑽} _ {\widehat{\beta}}^{0} = s^{2}(𝑿'𝑿)^{-1}$ requires $n \gt k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; because $(𝑿'𝑿)^{-1} \gt 𝟎$ (`Theorem A.4` item 2) and $s^{2} \ge 0$, $\widehat{𝑽} _ {\widehat{\beta}}^{0} \ge 𝟎$ always, with $\widehat{𝑽} _ {\widehat{\beta}}^{0} \gt 𝟎$ if and only if $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿)$ ($s^{2} \gt 0$).

**Note.** Section 4.13 Covariance Matrix Estimation Under Homoskedasticity. Source passage: Ch_04/Ch_04.md, lines 793-805; manuscript p. 112.

---

### Result (4.13 unbiasedness of homoskedastic covariance matrix estimator)

**Depends on:** Definition (4.13 homoskedastic covariance matrix estimator), Result (4.11 unbiasedness of the bias-corrected variance estimator), Assumption 4.3

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** unbiasedness of the classic OLS covariance matrix estimator conditional on the design

**Statement.**
Since $s^{2}$ is conditionally unbiased for $\sigma^{2}$ it is simple to calculate that $\widehat{𝑽} _ {\widehat{\beta}}^{0}$ is conditionally unbiased for $𝑽 _ {\widehat{\beta}}$ under the assumption of homoskedasticity:

**Proof.**

$$
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{0} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝔼\left[s^{2} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}=𝑽 _ {\widehat{\beta}} .
$$

**Note (addendum).** Mathematical completion: Requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s. (`Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3`); pulling out the $\sigma(𝑿)$-measurable matrix $(𝑿'𝑿)^{-1}$ via `Theorem 2.3` and invoking `Result (4.11 unbiasedness of the bias-corrected variance estimator)` gives $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{0} \mid 𝑿] = \sigma^{2}(𝑿'𝑿)^{-1} = 𝑽 _ {\widehat{\beta}}$. When homoskedasticity fails (`Assumption 4.2` alone), (4.30) yields $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{0} \mid 𝑿] = \bigl(\frac{1}{n-k}\sum _ {i=1}^{n}(1 - h _ {ii})\sigma _ {i}^{2}\bigr)(𝑿'𝑿)^{-1}$, which generally differs from $𝑽 _ {\widehat{\beta}} = (𝑿'𝑿)^{-1}(\sum _ {i=1}^{n}X _ {i}X _ {i}'\sigma _ {i}^{2})(𝑿'𝑿)^{-1}$ even asymptotically (`Example (4.13 heteroskedastic variance and kurtosis)`).

**Note.** The calculation immediately following the assertion takes the conditional expectation with the design held fixed. Section 4.13 Covariance Matrix Estimation Under Homoskedasticity. Source passage: Ch_04/Ch_04.md, lines 807-807; proof lines 809-811; manuscript p. 112.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1718-L1754)

---

### Result (4.14 ideal covariance matrix estimator)

**Depends on:** Assumption 4.1, Assumption 4.2, Theorem 4.2

**Regime.** i.i.d. linear regression with finite second moments allowing conditional heteroskedasticity; inherited: Assumptions 4.1 and 4.2

**Delivers.** conditional unbiasedness of the infeasible OLS covariance estimator using the squared errors

**Statement.**
Recall that the general form for the covariance matrix is

$$
    𝑽 _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

with $𝑫$ defined in (4.8). This depends on the unknown matrix $𝑫$ which we can write as

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right]=𝔼[\widetilde{𝑫} \mid 𝑿]
$$

where $\widetilde{𝑫}=\mathop{\mathrm{diag}}\nolimits\left(e _ {1}^{2}, \ldots, e _ {n}^{2}\right)$. Thus $\widetilde{𝑫}$ is a conditionally unbiased estimator for $𝑫$. If the squared errors $e _ {i}^{2}$ were observable, we could construct an unbiased estimator for $𝑽 _ {\widehat{\beta}}$ as

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\text {ideal }} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} \widetilde{𝑫} 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu e _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} .
    \end{aligned}
$$

**Referenced equations:**

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & 0 & \cdots & 0 \cr
    0 & \sigma _ {2}^{2} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    0 & 0 & \cdots & \sigma _ {n}^{2}
    \end{array}\right) . \qquad (4.8)
$$

**Proof.**
Indeed,

$$
    \begin{aligned}
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\text {ideal }} \mid 𝑿\right] & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} 𝔼\left[e _ {i}^{2} \mid 𝑿\right]\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \sigma _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}=𝑽 _ {\widehat{\beta}}
    \end{aligned}
$$

verifying that $\widehat{𝑽} _ {\widehat{\beta}}^{\text {ideal }}$ is unbiased for $𝑽 _ {\widehat{\beta}}$.

**Note (addendum).** Mathematical completion: Requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, `Assumption 4.1`, and `Assumption 4.2` (specifically conditional uncorrelatedness $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ for $i \ne j$ and $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma _ {i}^{2} \lt \infty$ a.s.). Note that if observations are conditionally correlated across $i \ne j$ (as under clustering in Section 4.21 or serial correlation), even the infeasible $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{ideal}}$ omits the off-diagonal covariances $(𝑿'𝑿)^{-1}\bigl(\sum _ {i \ne j}X _ {i}X _ {j}'𝔼[e _ {i}e _ {j} \mid 𝑿]\bigr)(𝑿'𝑿)^{-1}$ and fails to be unbiased for $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$.

**Note.** Section 4.14 evaluates the conditional expectation term by term. Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 827-846; proof lines 848-858; manuscript p. 113.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1756-L1828)

---

### Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Depends on:** Definition (4.10 standardized residuals), Definition (4.11 bias-corrected error variance estimator)

**Statement.**
Since the errors $e _ {i}^{2}$ are unobserved $\widehat{𝑽} _ {\widehat{\beta}}^{\text {ideal }}$ is not a feasible estimator. However, we can replace $e _ {i}^{2}$ with the squared residuals $\widehat{e} _ {i}^{2}$. Making this substitution we obtain the estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.36)
$$

The label "HC" refers to "heteroskedasticity-consistent". The label "HC0" refers to this being the baseline heteroskedasticity-consistent covariance matrix estimator.

We know, however, that $\widehat{e} _ {i}^{2}$ is biased towards zero (recall equation (4.27)). To estimate the variance $\sigma^{2}$ the unbiased estimator $s^{2}$ scales the moment estimator $\widehat{\sigma}^{2}$ by $n /(n-k)$. Making the same adjustment we obtain the estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.37)
$$

While the scaling by $n /(n-k)$ is *ad hoc*, HC1 is often recommended over the unscaled HC0 estimator.

Alternatively, we could use the standardized residuals $\bar{e} _ {i}$ or the prediction errors $\widetilde{e} _ {i}$, yielding the "HC2" and "HC3" estimators

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \bar{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.38)
    \end{aligned}
$$

and

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.39)
    \end{aligned}
$$

The four estimators HC0, HC1, HC2, and HC3 are collectively called **robust**, **heteroskedasticity-consistent**, or **heteroskedasticity-robust** covariance matrix estimators. The HC0 estimator was first developed by Eicker (1963) and introduced to econometrics by White (1980) and is sometimes called the **Eicker-White** or **White** covariance matrix estimator. The degree-of-freedom adjustment in HC1 was recommended by Hinkley (1977) and is the default robust covariance matrix estimator implemented in Stata. It is implement by the ", `r`" option. In current applied econometric practice this is the most popular covariance matrix estimator. The HC2 estimator was introduced by Horn, Horn and Duncan (1975) and is implemented using the `vce(hc2)` option in Stata. The HC3 estimator was derived by MacKinnon and White (1985) from the jackknife principle (see Section 10.3), and by Andrews (1991a) based on the principle of leave-one-out cross-validation, and is implemented using the `vce(hc3)` option in Stata.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

**Note (addendum).** Mathematical completion (existence conditions, jackknife equivalence of HC3, and high-dimensional leverage caveats): Exact domain hypotheses are: $\mathrm{HC0}$ (4.36) requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; $\mathrm{HC1}$ (4.37) requires $n \gt k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; and $\mathrm{HC2}$ (4.38) and $\mathrm{HC3}$ (4.39) require $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$ for all $i$). All four estimators are symmetric positive semidefinite ($\ge 𝟎$) with rank equal to $\mathop{\mathrm{rank}}\nolimits(\sum _ {i : \widehat{e} _ {i} \ne 0} X _ {i}X _ {i}') \le \min(k, \vert\lbrace i : \widehat{e} _ {i} \ne 0\rbrace\vert)$. *Exact jackknife connection for* $\mathrm{HC3}$: By `Theorem 3.7` (3.43), $\widehat{\beta} - \widehat{\beta} _ {(-i)} = (𝑿'𝑿)^{-1}X _ {i}\widetilde{e} _ {i}$, so $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} = \sum _ {i=1}^{n}(\widehat{\beta} - \widehat{\beta} _ {(-i)})(\widehat{\beta} - \widehat{\beta} _ {(-i)})'$ is **algebraically identical** to the uncentered leave-one-out jackknife sum of outer products (Chesher and Jewitt (1987)), whereas the centered jackknife estimator of MacKinnon and White (1985) and Efron and Stein (1981, Section 1) is $\widehat{𝑽} _ {\mathrm{JK}} = \frac{n-1}{n}\sum _ {i=1}^{n}(\widehat{\beta} _ {(-i)} - \bar{\beta} _ {(\cdot)})(\widehat{\beta} _ {(-i)} - \bar{\beta} _ {(\cdot)})' = \frac{n-1}{n}\bigl[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} - n^{-1}(𝑿'𝑿)^{-1}(\sum _ {i=1}^{n}X _ {i}\widetilde{e} _ {i})(\sum _ {i=1}^{n}X _ {i}\widetilde{e} _ {i})'(𝑿'𝑿)^{-1}\bigr] \le \frac{n-1}{n}\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$. *High-dimensional leverage caveat*: Because $𝔼[\widehat{e} _ {i}^{2} \mid 𝑿] = (1 - 2h _ {ii})\sigma _ {i}^{2} + \sum _ {j=1}^{n}P _ {ij}^{2}\sigma _ {j}^{2}$ (`Result (4.10 conditional moments of residuals)`) and $n^{-1}\sum _ {i=1}^{n}h _ {ii} = k/n$ (`Theorem 3.6`), when $k/n$ is non-negligible and errors are heteroskedastic, all four estimators $\mathrm{HC0}\text{–}\mathrm{HC3}$ can be substantially biased and even inconsistent unless the Hadamard-square matrix $𝑴 \odot 𝑴 = (M _ {ij}^{2})$ is inverted directly via the $\mathrm{HCK}$ weights of Cattaneo, Jansson, and Newey (2018, Theorem 2) (requiring $\bar{h} \lt 1/2$ for guaranteed invertibility).

**Note.** The ideal estimator mentioned in the opening sentence uses the squared errors as described in the preceding paragraph of Section 4.14. The prediction errors come from (3.44)–(3.45). Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 860-894; manuscript p. 114.

**Note (references).** (1) Andrews, Donald W. K. (1991a): “Asymptotic normality of series estimators for nonparametric and semiparametric regression models,” *Econometrica*, 59, 307-345. · [DOI 10.2307/2938259](https://doi.org/10.2307/2938259) (2) Cattaneo, Matias D., Michael Jansson, and Whitney K. Newey (2018): “Inference in linear regression models with many covariates and heteroscedasticity,” *Journal of the American Statistical Association*, 113, 1350-1361. · [DOI 10.1080/01621459.2017.1328360](https://doi.org/10.1080/01621459.2017.1328360) (3) Chesher, Andrew and Ian Jewitt (1987): “The bias of a heteroskedasticity consistent covariance matrix estimator,” *Econometrica*, 55, 1217-1222. · [DOI 10.2307/1911269](https://doi.org/10.2307/1911269) (4) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462) (5) Eicker, Friedhelm (1963): “Asymptotic normality and consistency of the least squares estimators for families of linear regressions,” *Annals of Mathematical Statistics*, 34, 447-456. · [DOI 10.1214/aoms/1177704156](https://doi.org/10.1214/aoms/1177704156) (6) Hinkley, David V. (1977): “Jackknifing in unbalanced situations,” *Technometrics*, 19, 285-292. · [DOI 10.1080/00401706.1977.10489550](https://doi.org/10.1080/00401706.1977.10489550) (7) Horn, S. D., R. A. Horn, and D. B. Duncan. (1975): “Estimating heteroscedastic variances in linear model,” *Journal of the American Statistical Association*, 70, 380-385. · [DOI 10.1080/01621459.1975.10479877](https://doi.org/10.1080/01621459.1975.10479877) (8) MacKinnon, James G. and Halbert White (1985): “Some heteroskedasticity-consistent covariance matrix estimators with improved finite sample properties,” *Journal of Econometrics*, 29, 305-325. · [DOI 10.1016/0304-4076(85)90158-7](https://doi.org/10.1016/0304-4076%2885%2990158-7) (9) White, Halbert (1980): “A heteroskedasticity-consistent covariance matrix estimator and a direct test for heteroskedasticity,” *Econometrica*, 48, 817-838. · [DOI 10.2307/1912934](https://doi.org/10.2307/1912934)

---

### Result (4.14 ordering of robust covariance estimators)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Exercise 4.10

**Regime.** deterministic comparison of the HC0, HC2 and HC3 matrices using the displayed ordering of the leverage weights; no moment condition

**Delivers.** ordering of the HC0, HC2 and HC3 covariance matrix estimates

**Statement.**
Since $\left(1-h _ {i i}\right)^{-2}\gt\left(1-h _ {i i}\right)^{-1}\gt1$ it is straightforward to show that

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}\lt\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2}\lt\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} . \qquad (4.40)
$$

(See Exercise 4.10.) The inequality $𝑨\lt 𝑩$ when applied to matrices means that the matrix $𝑩-𝑨$ is positive definite.

**Proof.** Not proved in source. The book says: "(See Exercise 4.10.)"

**Note (addendum).** Mathematical completion (weak vs strict Loewner ordering and complete proof of (4.40)): Assume $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ so $\mathrm{HC0}$, $\mathrm{HC2}$, and $\mathrm{HC3}$ exist (making the result self-contained without unverified `Exercise 4.10`). Crucially, for general $𝒀 \in ℝ^{n}$ and $𝑿$, what holds **unconditionally for every sample** is the **weak** Loewner positive-semidefinite ordering $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \le \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} \le \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$ (MacKinnon and White (1985)), whereas the printed **strict** positive-definite inequality $\lt$ fails whenever $\mathop{\mathrm{span}}\nolimits\lbrace X _ {i} : h _ {ii} \gt 0 \text{ and } \widehat{e} _ {i} \ne 0\rbrace \subsetneq ℝ^{k}$! *Counterexample to strict* $\lt$: For $n = 4, k = 2$, $X _ {1} = X _ {2} = (1, 1)'$, $X _ {3} = X _ {4} = (0, 1)'$ ($h _ {ii} = 1/2 \in (0, 1)$ for all $i$), and $Y = (5, 5, 1, -1)'$, we have $\widehat{e} = (0, 0, 1, -1)'$, so $(1 - h _ {ii})^{-2} = 4 \gt (1 - h _ {ii})^{-1} = 2 \gt 1$ holds for every $i$, yet $\sum _ {i=1}^{4}[(1 - h _ {ii})^{-1} - 1]X _ {i}X _ {i}'\widehat{e} _ {i}^{2} = \bigl[\substack{0\cr 0}\mkern4mu \substack{0\cr 2}\bigr]$ has rank ${1 \lt 2}$ and is singular (not positive definite; likewise $X _ {i} = 𝟎$ in no-intercept regression gives $h _ {i i} = 0$ and $(1 - h _ {i i})^{-1} = 1$, and $\widehat{𝒆} = 𝟎$ gives $𝟎 = 𝟎 = 𝟎$). *Proof of weak* $\le$ *and necessary-and-sufficient condition for strict* $\lt$: Because $0 \le h _ {ii} \lt 1$ for all $i$ (`Theorem 3.6`), $w _ {i}^{(1)} := (1 - h _ {ii})^{-1} - 1 = \frac{h _ {ii}}{1 - h _ {ii}} \ge 0$ and $w _ {i}^{(2)} := (1 - h _ {ii})^{-2} - (1 - h _ {ii})^{-1} = \frac{h _ {ii}}{(1 - h _ {ii})^{2}} \ge 0$ (strictly positive iff $h _ {ii} \gt 0$, i.e. $X _ {i} \ne 𝟎$). For any $v \in ℝ^{k}$, setting $u := (𝑿'𝑿)^{-1}v$ ($v \ne 𝟎 \iff u \ne 𝟎$) gives $v'(\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} - \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}})v = \sum _ {i=1}^{n}\frac{h _ {ii}}{1 - h _ {ii}}(X _ {i}'u)^{2}\widehat{e} _ {i}^{2} \ge 0$ and $v'(\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} - \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}})v = \sum _ {i=1}^{n}\frac{h _ {ii}}{(1 - h _ {ii})^{2}}(X _ {i}'u)^{2}\widehat{e} _ {i}^{2} \ge 0$, proving $\mathrm{HC0} \le \mathrm{HC2} \le \mathrm{HC3}$. Moreover, since $X _ {i}'u \ne 0 \implies X _ {i} \ne 𝟎 \implies h _ {ii} \gt 0$, both quadratic forms are strictly positive for every $v \ne 𝟎$ (strict $\lt$) **if and only if** no nonzero $u \in ℝ^{k}$ is orthogonal to $\lbrace X _ {i} : \widehat{e} _ {i} \ne 0\rbrace$, i.e., $\mathop{\mathrm{span}}\nolimits\lbrace X _ {i} : \widehat{e} _ {i} \ne 0\rbrace = ℝ^{k}$ (which holds with conditional probability ${1}$ when $\bar{h} \lt 1$ and $𝒆 \mid 𝑿$ has a Lebesgue density on $ℝ^{n}$, since each $\widehat{e} _ {i} = 𝒎 _ {i}'𝒆$ has $\Vert 𝒎 _ {i}\Vert^{2} = 1 - h _ {ii} \gt 0$ and hence $ℙ(\widehat{e} _ {i} = 0 \mid 𝑿) = 0$).

**Note.** The scalar leverage-weight comparison precedes (4.40). The book defers the proof to Exercise 4.10, which is marked UNVERIFIED (an exercise posed without a solution). Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 896-902; manuscript p. 114.

**Note (references).** (1) MacKinnon, James G. and Halbert White (1985): “Some heteroskedasticity-consistent covariance matrix estimators with improved finite sample properties,” *Journal of Econometrics*, 29, 305-325. · [DOI 10.1016/0304-4076(85)90158-7](https://doi.org/10.1016/0304-4076%2885%2990158-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1830-L1852)

---

[Previous part](part_03.md) · [Next part](part_05.md)
