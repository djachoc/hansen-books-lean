[Econometrics: records](../README.md) / [`ch14`](README.md)

### Result (14.20 moments of MA(1) and MA(q) processes)

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition (14.20 MA(1) and MA(q) processes), Theorem 14.5

**Regime.** MA(1) or MA(q) process driven by strictly stationary and ergodic white noise e_t with var[e_t] = sigma^2

**Delivers.** closed-form mean, variance, autocovariances, and autocorrelations (vanishing beyond lag q), plus strict stationarity and ergodicity

**Statement.**
It is straightforward to calculate that a MA(1) has the following moments.

$$
    \begin{aligned}
    𝔼\left[Y _ {t}\right] & =\mu \cr
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] & =\left(1+\theta^{2}\right) \sigma^{2} \cr
    \gamma(1) & =\theta \sigma^{2} \cr
    \rho(1) & =\frac{\theta}{1+\theta^{2}} \cr
    \gamma(k) & =\rho(k)=0, \quad k \geq 2 .
    \end{aligned}
$$

Thus the MA(1) process has a non-zero first autocorrelation with the remainder zero.

It is straightforward to calculate that a MA(q) has the following moments.

$$
    \begin{aligned}
    𝔼\left[Y _ {t}\right] & =\mu \cr
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] & =\left(\sum _ {j=0}^{q} \mkern0mu \theta _ {j}^{2}\right) \sigma^{2} \cr
    \gamma(k) & =\left(\sum _ {j=0}^{q-k} \theta _ {j+k} \theta _ {j}\right) \sigma^{2}, \quad k \leq q \cr
    \rho(k) & =\frac{\sum _ {j=0}^{q-k} \theta _ {j+k} \theta _ {j}}{\sum _ {j=0}^{q} \theta _ {j}^{2}} \cr
    \gamma(k) & =\rho(k)=0, \quad k\gt q .
    \end{aligned}
$$

In particular, a MA(q) has $q$ non-zero autocorrelations with the remainder zero.

A MA(q) process $Y _ {t}$ is strictly stationary and ergodic.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion: Assume $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition 14.6`) and set $\theta _ 0 := 1$ and $\theta _ j := 0$ for $j \lt 0$ or $j \gt q$, so $Y _ t - \mu = \sum _ {j=0}^q \theta _ j e _ {t-j}$. By linearity of expectation and $𝔼[e _ {t-j}] = 0$, $𝔼[Y _ t] = \mu + \sum _ {j=0}^q \theta _ j 𝔼[e _ {t-j}] = \mu$. For any $k \ge 0$, bilinearity of covariance and $𝔼[e _ {t-i}e _ {t-k-j}] = \sigma^2 \mathbb{1} _ {\lbrace i = k + j\rbrace}$ yield $\gamma(k) = 𝔼\big[\big(\sum _ {i=0}^q \theta _ i e _ {t-i}\big)\big(\sum _ {j=0}^q \theta _ j e _ {t-k-j}\big)\big] = \sum _ {j=0}^{q-k} \theta _ {j+k}\theta _ j \sigma^2$ for $0 \le k \le q$ (giving $\gamma(0) = \sigma^2(1 + \sum _ {j=1}^q \theta _ j^2)$ at $k = 0$, and for $q = 1$: $\gamma(0) = \sigma^2(1 + \theta^2)$, $\gamma(1) = \sigma^2\theta$) and $\gamma(k) = 0$ for $k \gt q$ (since $i \le q \lt k + j$ for all $0 \le i, j \le q$), with $\gamma(-k) = \gamma(k)$ by symmetry. Note that the autocorrelation formulas $\rho(1) = \frac{\theta}{1 + \theta^2}$ (attaining its global extrema $\pm \frac{1}{2}$ at $\theta = \pm 1$ since $(1 - \vert\theta\vert)^2 \ge 0 \iff \frac{\vert\theta\vert}{1 + \theta^2} \le \frac{1}{2}$!) and $\rho(k) = \frac{\sum _ {j=0}^{q-k} \theta _ {j+k}\theta _ j}{1 + \sum _ {j=1}^q \theta _ j^2}$ additionally require $\sigma^2 \gt 0$ so $\gamma(0) \gt 0$.

**Note.** Section 14.20 Moving Average Processes. Source passage: Ch_14/Ch_14.md, lines 722-734, 745-759; manuscript p. 464-465.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MovingAverage.lean#L55-L110)
