[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.30

**Depends on:** Definition 14.4, Definition (14.25 AR(p) process and companion matrix), Definition (14.29 AR(p) linear projection form), Definition (14.30 least squares estimator of AR(p) model), Theorem 14.11, Theorem 14.23, Theorem 14.24, Theorem 14.27, Theorem 14.29, Result (Minkowski's Inequality B.34), Result (Cauchy-Schwarz Inequality B.32)

**Regime.** correctly specified AR(p) model (14.38) with all roots of alpha(z) outside the unit circle, MDS error E[e_t &#124; F\_{t-1}] = 0, E[e_t^4] < infty, and E[e_t^2] > 0

**Delivers.** asymptotic normality sqrt(n)(alpha_hat - alpha) ->\_d N(0, V) with sandwich covariance V = Q^{-1} Sigma Q^{-1}, Sigma = E[X_t X_t' e_t^2]

**Statement.**
**Theorem 14.30** If $Y _ {t}$ follows the AR(p) model (14.38), all roots of $a(z)$ lie outside the unit circle, $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0, 𝔼\left[e _ {t}^{4}\right]\lt\infty$, and $𝔼\left[e _ {t}^{2}\right]\gt0$, then as $n \rightarrow \infty$, $\sqrt{n}(\widehat{\alpha}-\alpha) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, 𝑽)$ where $𝑽=𝑸^{-1} \Sigma 𝑸^{-1}$.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

$$
    \alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} . \qquad (14.39)
$$

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

**Proof.**
Specifically, we assume that the error $e _ {t}$ is a MDS. An important implication of the MDS assumption is that since $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ is part of the information set $ℱ _ {t-1}$, by the conditioning theorem,

$$
    𝔼\left[X _ {t} e _ {t} \mid ℱ _ {t-1}\right]=X _ {t} 𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0 .
$$

Thus $X _ {t} e _ {t}$ is a MDS. It has a finite variance if $e _ {t}$ has a finite fourth moment. To see this, by Theorem 14.24, $Y _ {t}=\mu+\sum _ {j=0}^{\infty} b _ {j} e _ {t-j}$ with $\sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert\lt\infty$. Using Minkowski's Inequality,

$$
    \left(𝔼\left\vert Y _ {t}\right\vert^{4}\right)^{1 / 4} \leq \sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert\left(𝔼\left\vert e _ {t-j}\right\vert^{4}\right)^{1 / 4}\lt\infty .
$$

Thus $𝔼\left[Y _ {t}^{4}\right]\lt\infty$. The Cauchy-Schwarz inequality then shows that $𝔼\left\Vert X _ {t} e _ {t}\right\Vert^{2}\lt\infty$. We can then apply the martingale difference CLT (Theorem 14.11) to see that

$$
    \frac{1}{\sqrt{n}} \sum _ {t=1}^{n} X _ {t} e _ {t} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)
$$

where $\Sigma=𝔼\left[X _ {t} X _ {t}^{\prime} \mkern0mu e _ {t}^{2}\right]$.

**Note (printed slip).** The statement prints 'all roots of $a(z)$ lie outside the unit circle' with Latin italic $a(z)$; read $\alpha(z)$, the autoregressive polynomial defined in (14.39).

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.30): Verify every hypothesis and step in the printed proof on pp. 505–506 for Lean 4 formalization: (1) *Why* $(e _ t) _ {t \in ℤ}$ *and* $(u _ t) _ {t \in ℤ}$ *are strictly stationary and ergodic*: Here $Y _ t = X _ t'\alpha + e _ t$ is a true $\mathop{\mathrm{AR}}\nolimits(p)$ with $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ for $ℱ _ {t-1} = \sigma(Y _ {t-1}, Y _ {t-2}, \dots)$, where $(Y _ t) _ {t \in ℤ}$ is assumed strictly stationary, ergodic, not purely deterministic ($\sigma^2 = 𝔼[e _ t^2] \gt 0$, so $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ by `Theorem 14.27`), and $𝔼[Y _ t^4] \lt \infty$ (note: by `Theorem 14.23` and `Theorem 14.24`, causal stationarity already forces all roots of $\alpha(z) = 0$ to lie outside the unit circle unless $e _ t$ were non-causal, which is ruled out here because $e _ t = Y _ t - 𝔼[Y _ t \mid ℱ _ {t-1}]$ is $ℱ _ t$-measurable with $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, hence IS the Wold innovation!). Because $e _ t = Y _ t - X _ t'\alpha$ and $u _ t = X _ t e _ t$ are Borel-measurable finite-lag functions of $(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$, `Theorem 14.5` proves $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic. (2) *MDS property and fourth-moment finiteness of* $\Sigma = 𝔼[X _ t X _ t' e _ t^2]$: Because $X _ t = (1, Y _ {t-1}, \dots, Y _ {t-p})'$ is $ℱ _ {t-1}$-measurable and $e _ t$ is $ℱ _ t$-measurable, $u _ t = X _ t e _ t$ is $ℱ _ t$-measurable. By Minkowski's inequality in $L^4$, $\Vert e _ t\Vert _ 4 = \Vert Y _ t - \alpha _ 0 - \sum _ {j=1}^p \alpha _ j Y _ {t-j}\Vert _ 4 \le \vert\alpha _ 0\vert + \big(1 + \sum _ {j=1}^p \vert\alpha _ j\vert\big)\Vert Y _ 0\Vert _ 4 \lt \infty$, and $\Vert X _ t\Vert _ 4 \le 1 + p\Vert Y _ 0\Vert _ 4 \lt \infty$; by Cauchy-Schwarz (`Result (Cauchy-Schwarz Inequality B.32)`), $𝔼\Vert u _ t\Vert^2 = 𝔼[\Vert X _ t\Vert^2 e _ t^2] \le (𝔼\Vert X _ t\Vert^4)^{1/2}(𝔼[e _ t^4])^{1/2} \lt \infty$, so $\mathop{\mathrm{tr}}\nolimits(\Sigma) = 𝔼\Vert u _ t\Vert^2 \lt \infty$ (and $𝔼\Vert u _ t\Vert \lt \infty$). Pulling $ℱ _ {t-1}$-measurable $X _ t$ out of conditional expectation yields $𝔼[u _ t \mid ℱ _ {t-1}] = X _ t𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s., so $(u _ t, ℱ _ t)$ is a strictly stationary, ergodic $L^2$-MDS (`Definition 14.4`). (3) *Boundary* $t = p, \dots, n$ *vs* $t = 1, \dots, n$: Applying `Theorem 14.11` to shifted $(u _ {s+p-1}) _ {s=1}^{n-p+1}$ gives $(n - p + 1)^{-1/2}\sum _ {t=p}^n X _ t e _ t \xrightarrow{d} \mathrm{N}(0, \Sigma)$; since $\sqrt{\frac{n - p + 1}{n}} \to 1$, Slutsky's theorem gives $n^{-1/2}\sum _ {t=p}^n X _ t e _ t \xrightarrow{d} \mathrm{N}(0, \Sigma)$, and combining $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ (`Theorem 14.29`) via Slutsky's theorem / `Theorem 6.7` yields $\sqrt{n}(\widehat{\alpha} - \alpha) = \widehat{𝑸}^{-1}\big(n^{-1/2}\sum _ {t=p}^n X _ t e _ t\big) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Sigma 𝑸^{-1})$. Note that under conditional heteroskedasticity, $𝔼[Y _ t^4] \lt \infty$ can fail even when $Y _ t$ is covariance stationary (`Definition (14.10 conditional heteroskedasticity and conditional variance)`: Gaussian $\mathop{\mathrm{ARCH}}\nolimits(1)$ errors with $\alpha _ 1^{\mathrm{ARCH}} \in [1/\sqrt{3}, 1)$ have $𝔼[Y _ t^2] \lt \infty$ yet $𝔼[e _ t^4] = \infty$, causing $\Sigma = \infty$ and non-normal stable-law limits!).

**Note.** Derived in Section 14.31 preceding the theorem box by verifying that X_t e_t is a square-integrable MDS and applying Theorem 14.11. Section 14.31 Asymptotic Distribution of Least Squares Estimator. Source passage: Ch_14/Ch_14.md, lines 1436-1436; proof lines 1416-1434; manuscript p. 481.

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch14/AutoregressionLimit.lean#L63-L184). Added: the series is the stationary solution of its recursion, written as a moving average with summable coefficients. The recursion alone also has nonstationary solutions. Also: [`theorem_14_30_projection`](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L62-L165)
