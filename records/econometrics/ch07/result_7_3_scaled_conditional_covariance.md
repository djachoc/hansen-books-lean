[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.3 scaled conditional covariance)

**Depends on:** Assumption 7.2, Definition (7.3 asymptotic covariance matrix and sandwich form)

**Regime.** i.i.d. linear CEF model, finite fourth moments and nonsingular regressor second moment as in Section 7.3.

**Delivers.** Convergence in probability of n times the conditional OLS covariance to the asymptotic covariance.

**Statement.**
Indeed, as $n \rightarrow \infty, n 𝑽 _ {\widehat{\beta}} \xrightarrow[p]{ } 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1} . \qquad (7.8)
$$

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.10)
$$

**Proof.**
It is useful to compare the variance of the asymptotic distribution given in (7.8) and the finite-sample conditional variance in the CEF model as given in (4.10):

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (7.9)
$$

Notice that $𝑽 _ {\widehat{\beta}}$ is the exact conditional variance of $\widehat{\beta}$ and $𝑽 _ {\beta}$ is the asymptotic variance of $\sqrt{n}(\widehat{\beta}-\beta)$. Thus $𝑽 _ {\beta}$ should be (roughly) $n$ times as large as $𝑽 _ {\widehat{\beta}}$, or $𝑽 _ {\beta} \approx n 𝑽 _ {\widehat{\beta}}$. Indeed, multiplying (7.9) by $n$ and distributing we find

$$
    n 𝑽 _ {\widehat{\beta}}=\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝑫 𝑿\right)\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)^{-1}
$$

which looks like an estimator of $𝑽 _ {\beta}$.

**Note (addendum).** Mathematical completion: Formula (7.9) requires the linear CEF regression assumption $𝔼[e _ {i} \mid X _ {i}] = 0$ a.s. (`Assumption 4.1`) in addition to i.i.d. sampling with $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ (implied by `Assumption 7.2`), with $𝑫 = \mathop{\mathrm{diag}}\nolimits(\sigma^{2}(X _ {1}), \dots, \sigma^{2}(X _ {n}))$ and $\sigma^{2}(X _ {i}) := 𝔼[e _ {i}^{2} \mid X _ {i}]$. *Proof*: By the conditioning theorem and iterated expectations (`Theorem 2.1`, `Theorem 2.3`), $W _ {i} := X _ {i}X _ {i}'\sigma^{2}(X _ {i})$ ($i \ge 1$) are i.i.d. $\sigma(X _ {i})$-measurable symmetric matrices satisfying $𝔼\Vert W _ {1}\Vert _ {F} = 𝔼[\Vert X\Vert^{2}𝔼[e^{2} \mid X]] = 𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ and $𝔼[W _ {1}] = 𝔼[𝔼[XX'e^{2} \mid X]] = \Omega$. Hence `Theorem 6.1` gives $n^{-1}𝑿'𝑫𝑿 = n^{-1}\sum _ {i=1}^{n} W _ {i} \xrightarrow{p} \Omega$, while `Theorem 7.1` gives $(n^{-1}𝑿'𝑿)^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$; applying `Theorem 6.6` to $(𝑨, 𝑩) \mapsto 𝑨𝑩𝑨$ yields $n𝑽 _ {\widehat{\beta}} \xrightarrow{p} 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} = 𝑽 _ {\beta}$. (In a misspecified projection where $𝔼[e \mid X] = m(X) - X'\beta \ne 0$, $n\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] \xrightarrow{p} 𝑸 _ {XX}^{-1}𝔼[XX'\mathop{\mathrm{var}}\nolimits[Y \mid X]]𝑸 _ {XX}^{-1} \le 𝑽 _ {\beta}$, which is strictly smaller than $𝑽 _ {\beta}$ whenever $ℙ(X𝔼[e \mid X] \ne 0) \gt 0$.)

**Note.** The preceding comparison rescales the exact finite-sample covariance and identifies its sample-moment factors. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 222-222; proof lines 209-219, 221-221; manuscript p. 167.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1163-L1331). Also: [`result_7_3_scaled_conditional_covariance`](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L994-L1161)
