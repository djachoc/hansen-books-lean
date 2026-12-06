[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.35

**Depends on:** Definition 14.2, Definition 14.4, Definition (14.7 ergodicity), Definition (14.9 information set and conditional expectation), Definition (14.12 strong mixing and beta-mixing), Definition (14.13 long-run variance), Definition (14.40 linear time series regression model and OLS estimator), Theorem 14.9, Theorem 14.11, Theorem 14.15, Theorem 14.32

**Regime.** strictly stationary and ergodic (Y_t, X_t) with finite second moments and Q = E[X_t X_t'] > 0; plus either (a) MDS error E[e_t &#124; F\_{t-1}] = 0 with (e\_{t-1}, X_t) adapted to F\_{t-1} and finite fourth moments, or (b) E&#124;Y_t&#124;^r < infty, E&#124;&#124;X_t&#124;&#124;^r < infty (r > 4), and sum\_{ell=1}^infty alpha(ell)^{1-4/r} < infty

**Delivers.** uniqueness of beta, consistency beta_hat ->\_p beta, and asymptotic normality sqrt(n)(beta_hat - beta) ->\_d N(0, Q^{-1} Omega Q^{-1}) under both MDS and mixing regimes

**Statement.**
**Theorem 14.35** If ( $Y _ {t}, X _ {t}$ ) is strictly stationary, ergodic, with finite second moments, and $𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right]\gt0$, then $\beta$ in (14.55) is uniquely defined and the least squares estimator is consistent, $\widehat{\beta} \xrightarrow[p]{ } \beta$.
If in addition, $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0$, where $ℱ _ {t-1}$ is an information set to which ( $e _ {t-1}, X _ {t}$ ) is adapted, $𝔼\left\vert Y _ {t}\right\vert^{4}\lt\infty$, and $𝔼\left\Vert X _ {t}\right\Vert^{4}\lt\infty$, then

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑸^{-1} \Omega 𝑸^{-1}\right) \qquad (14.56)
$$

as $n \rightarrow \infty$, where $\Omega=𝔼\left[X _ {t} X _ {t}^{\prime} \mkern0mu e _ {t}^{2}\right]$.
Alternatively, if for some $r\gt4, 𝔼\left\vert Y _ {t}\right\vert^{r}\lt\infty, 𝔼\left\Vert X _ {t}\right\Vert^{r}\lt\infty$, and the mixing coefficients for $\left(Y _ {t}, X _ {t}\right)$ satisfy $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-4 / r}\lt\infty$, then (14.56) holds with

$$
    \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[X _ {t-\ell} X _ {t}^{\prime} e _ {t} e _ {t-\ell}\right] .
$$

**Referenced equations:**

$$
    Y _ {t}=X _ {t}^{\prime} \beta+e _ {t} . \qquad (14.54)
$$

$$
    \beta=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}\right] . \qquad (14.55)
$$

**Proof.**
Under the assumption that the joint series $\left(Y _ {t}, X _ {t}\right)$ is strictly stationary and ergodic the estimator is consistent. Under the mixing and moment conditions of Theorem 14.32 the estimator is asymptotically normal with a general covariance matrix

However, under the stronger assumption that the error is a MDS the asymptotic covariance matrix simplifies. It is worthwhile investigating this condition further. The necessary condition is $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=$ 0 where $ℱ _ {t-1}$ is an information set to which $\left(e _ {t-1}, X _ {t}\right)$ is adapted. This notation may appear somewhat odd but recall in the autoregessive context that $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}\right)$ contains variables dated time $t-1$ and previously, thus $X _ {t}$ in this context is a "time $t-1$ " variable. The reason why we need $\left(e _ {t-1}, X _ {t}\right)$ to be adapted to $ℱ _ {t-1}$ is that for the regression function $X _ {t}^{\prime} \beta$ to be the conditional mean of $Y _ {t}$ given $ℱ _ {t-1}, X _ {t}$ must be part of the information set $ℱ _ {t-1}$. Under this assumption

$$
    𝔼\left[X _ {t} e _ {t} \mid ℱ _ {t-1}\right]=X _ {t} 𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0
$$

so $\left(X _ {t} e _ {t}, ℱ _ {t}\right)$ is a MDS. This means we can apply the MDS CLT to obtain the asymptotic distribution.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.35): Supply the complete three-part proof and record one transpose-indexing identity in the mixing long-run variance formula: (1) *Uniqueness of* $\beta$ *and consistency* $\widehat{\beta} \xrightarrow{p} \beta$: Assume $(Y _ t, X _ t')' _ {t \in ℤ}$ is strictly stationary and ergodic in $ℝ^{1+k}$ with $𝔼[Y _ t^2] \lt \infty$, $𝔼\Vert X _ t\Vert^2 \lt \infty$, and $𝑸 = 𝔼[X _ t X _ t'] \gt 0$. Then $𝑸$ is invertible and Cauchy-Schwarz gives $𝔼\Vert X _ t Y _ t\Vert \le (𝔼\Vert X _ t\Vert^2)^{1/2}(𝔼[Y _ t^2])^{1/2} \lt \infty$, so $\beta = 𝑸^{-1}𝔼[X _ t Y _ t]$ is uniquely defined and $e _ t := Y _ t - X _ t'\beta \in L^2$ satisfies $𝔼[X _ t e _ t] = 𝔼[X _ t Y _ t] - 𝑸\beta = 0$. By `Theorem 14.5`, $X _ t X _ t'$ and $X _ t e _ t$ are strictly stationary and ergodic with $𝔼\Vert X _ t X _ t'\Vert _ F = 𝔼\Vert X _ t\Vert^2 \lt \infty$ and $𝔼\Vert X _ t e _ t\Vert \le (𝔼\Vert X _ t\Vert^2)^{1/2}(𝔼[e _ t^2])^{1/2} \lt \infty$. By the Ergodic Theorem (`Theorem 14.9`), $\widehat{𝑸} := \frac{1}{n}\sum _ {t=1}^n X _ t X _ t' \xrightarrow{p} 𝑸 \gt 0$ (invertible w.p.a. 1) and $\frac{1}{n}\sum _ {t=1}^n X _ t e _ t \xrightarrow{p} 0$, so `Theorem 6.6` gives $\widehat{\beta} - \beta = \widehat{𝑸}^{-1}\big(\frac{1}{n}\sum _ {t=1}^n X _ t e _ t\big) \xrightarrow{p} 𝑸^{-1}0 = 0$. (2) *MDS asymptotic normality*: Assume additionally a filtration $(ℱ _ t) _ {t \in ℤ}$ ($ℱ _ {t-1} \subseteq ℱ _ t$) such that $(e _ {t-1}, X _ t)$ is $ℱ _ {t-1}$-measurable (hence $e _ t$ is $ℱ _ t$-measurable), $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s., $𝔼\vert Y _ t\vert^4 \lt \infty$, and $𝔼\Vert X _ t\Vert^4 \lt \infty$. Setting $u _ t := X _ t e _ t$, Minkowski's inequality gives $\Vert e _ t\Vert _ 4 \le \Vert Y _ t\Vert _ 4 + \Vert\beta\Vert\thinspace\Vert X _ t\Vert _ 4 \lt \infty$ and Cauchy-Schwarz gives $𝔼\Vert u _ t\Vert^2 = 𝔼[\Vert X _ t\Vert^2 e _ t^2] \le (𝔼\Vert X _ t\Vert^4)^{1/2}(𝔼[e _ t^4])^{1/2} \lt \infty$, so $\Omega = 𝔼[X _ t X _ t' e _ t^2]$ is finite and symmetric positive semidefinite. Because $X _ t$ is $ℱ _ {t-1}$-measurable, $𝔼[u _ t \mid ℱ _ {t-1}] = X _ t𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s., and by `Theorem 14.5`, $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic. Applying the multivariate MDS CLT (`Theorem 14.11`) yields $n^{-1/2}\sum _ {t=1}^n X _ t e _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$, and Slutsky's theorem / `Theorem 6.7` with $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ gives $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$. (3) *Strong-mixing asymptotic normality*: Alternatively, assume $𝔼\vert Y _ t\vert^r \lt \infty$, $𝔼\Vert X _ t\Vert^r \lt \infty$ for some $r \gt 4$, and the joint mixing coefficients $\alpha _ {Y,X}(\ell)$ of $(Y _ t, X _ t')'$ satisfy $\sum _ {\ell=1}^\infty \alpha _ {Y,X}(\ell)^{1 - 4/r} \lt \infty$ (note this already implies ergodicity of $(Y _ t, X _ t')'$ by `Theorem 14.8`). Since $u _ t = X _ t(Y _ t - X _ t'\beta)$ is a contemporaneous ($k = 0$) measurable function of $(Y _ t, X _ t)$, `Theorem 14.2` and `Theorem 14.12` give strict stationarity and $\alpha _ u(\ell) \le \alpha _ {Y,X}(\ell)$ for all ${\ell \ge 1}$. For $s := r/2 \gt 2$, Cauchy-Schwarz and Minkowski give $\Vert u _ t\Vert _ s \le \Vert X _ t\Vert _ r (\Vert Y _ t\Vert _ r + \Vert\beta\Vert\thinspace\Vert X _ t\Vert _ r) \lt \infty$ and $\sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 2/s} = \sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 4/r} \lt \infty$. Applying `Theorem 14.15` to $(u _ t) _ {t \in ℤ}$ yields absolute summability and $n^{-1/2}\sum _ {t=1}^n u _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$ with $\Omega = \sum _ {\ell=-\infty}^\infty 𝔼[u _ t u _ {t-\ell}'] = \sum _ {\ell=-\infty}^\infty 𝔼[X _ t X _ {t-\ell}' e _ t e _ {t-\ell}]$; note that the printed summand $𝔼[X _ {t-\ell}X _ t' e _ t e _ {t-\ell}]$ equals $\Gamma _ u(\ell)' = \Gamma _ u(-\ell)$ by stationarity, so summing from $\ell = -\infty$ to $+\infty$ reindexes $m = -\ell$ to give the exact same symmetric matrix $\Omega$, and pre-multiplying by $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ concludes (14.56).

**Note.** Outlined immediately before the theorem box via the Ergodic Theorem, the conditioning theorem and MDS CLT (Theorem 14.11) for the MDS case, and the mixing central limit theory of Theorem 14.32. Section 14.40 Time Series Regression Models. Source passage: Ch_14/Ch_14.md, lines 1780-1792; proof lines 1768-1776; manuscript p. 490.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/TimeSeriesRegression.lean#L23-L235)
