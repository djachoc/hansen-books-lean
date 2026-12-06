[Econometrics: records](../README.md) / [`ch04`](README.md)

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
