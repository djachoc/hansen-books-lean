[Econometrics: records](../README.md) / [`ch04`](README.md)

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
