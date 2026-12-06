[Econometrics: records](../README.md) / [`ch14`](README.md)

### Result (14.21 moments of infinite-order moving average process)

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition (14.21 infinite-order moving average process), Theorem 14.6

**Regime.** MA(infty) linear process (14.24) with strictly stationary and ergodic white noise e_t, var[e_t] = sigma^2, and sum\_{j=0}^infty &#124;theta_j&#124; < infty

**Delivers.** strict stationarity, ergodicity, and closed-form mean, variance, autocovariances, and autocorrelations

**Statement.**
From Theorem 14.6, $Y _ {t}$ is strictly stationary and ergodic. A linear process has the following moments:

$$
    \begin{aligned}
    𝔼\left[Y _ {t}\right] & =\mu \cr
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] & =\left(\sum _ {j=0}^{\infty} \mkern0mu \theta _ {j}^{2}\right) \sigma^{2} \cr
    \gamma(k) & =\left(\sum _ {j=0}^{\infty} \theta _ {j+k} \theta _ {j}\right) \sigma^{2} \cr
    \rho(k) & =\frac{\sum _ {j=0}^{\infty} \theta _ {j+k} \theta _ {j}}{\sum _ {j=0}^{\infty} \theta _ {j}^{2}} .
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} \theta _ {j} e _ {t-j} \qquad (14.24)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion: Assume $e _ t \sim \mathrm{WN}(0, \sigma^2)$ and $\sum _ {j=0}^\infty \theta _ j^2 \lt \infty$ ($\theta _ 0 := 1$), and let $S _ {t,N} := \mu + \sum _ {j=0}^N \theta _ j e _ {t-j} \xrightarrow{L^2} Y _ t$ as $N \to \infty$ (Brockwell and Davis (1991, Proposition 3.1.2) and Brockwell and Davis (1991, Theorem 3.2.1)). Because the $L^2$ inner product $(U, V) \mapsto 𝔼[UV]$ is continuous on $L^2 \times L^2$, we may pass $N \to \infty$ inside expectations: $𝔼[Y _ t] = \lim _ {N \to \infty} 𝔼[S _ {t,N}] = \mu$, and for every $k \ge 0$, $\gamma(k) = 𝔼[(Y _ t - \mu)(Y _ {t-k} - \mu)] = \lim _ {N \to \infty} 𝔼[(S _ {t,N} - \mu)(S _ {t-k,N} - \mu)] = \lim _ {N \to \infty} \sigma^2 \sum _ {j=0}^{N-k} \theta _ {j+k}\theta _ j = \sigma^2 \sum _ {j=0}^\infty \theta _ {j+k}\theta _ j$, where the series converges absolutely by Cauchy-Schwarz on $\ell^2(ℕ _ 0)$: $\sum _ {j=0}^\infty \vert\theta _ {j+k}\theta _ j\vert \le \big(\sum _ {j=0}^\infty \theta _ {j+k}^2\big)^{1/2}\big(\sum _ {j=0}^\infty \theta _ j^2\big)^{1/2} \le \sum _ {j=0}^\infty \theta _ j^2 \lt \infty$! Setting $k = 0$ gives $\gamma(0) = \sigma^2 \sum _ {j=0}^\infty \theta _ j^2$, and assuming $\sigma^2 \gt 0$ so $\gamma(0) \gt 0$, dividing by $\gamma(0)$ gives $\rho(k) = \frac{\sum _ {j=0}^\infty \theta _ {j+k}\theta _ j}{\sum _ {j=0}^\infty \theta _ j^2}$. Furthermore, if the stronger absolute-summability condition $\sum _ {j=0}^\infty \vert\theta _ j\vert \lt \infty$ holds, Tonelli's theorem on $ℤ \times ℕ _ 0$ gives $\sum _ {k=-\infty}^\infty \vert\gamma(k)\vert \le \sigma^2 \sum _ {k=-\infty}^\infty \sum _ {j=0}^\infty \vert\theta _ {j+\vert k\vert}\vert\vert\theta _ j\vert = \sigma^2 \big(\sum _ {j=0}^\infty \vert\theta _ j\vert\big)^2 \lt \infty$, and Fubini's theorem together with `Result (14.8 variance of sample mean under stationarity)` yields the exact Beveridge-Nelson long-run variance identity $\Omega = \lim _ {n \to \infty} n\mathop{\mathrm{var}}\nolimits[\bar{Y} _ n] = \sum _ {k=-\infty}^\infty \gamma(k) = \sigma^2 \sum _ {j=0}^\infty \theta _ j \sum _ {m=0}^\infty \theta _ m = \sigma^2 \big(\sum _ {j=0}^\infty \theta _ j\big)^2 = \sigma^2 \theta(1)^2$.

**Note.** Section 14.21 Infinite-Order Moving Average Process. Source passage: Ch_14/Ch_14.md, lines 777-786; manuscript p. 466.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/InfiniteMovingAverage.lean#L129-L181). Also: [`result_14_21_moments_infinite_order_moving_ae_eq`](../../../lean/Hansen_METRICS/Ch14/InfiniteMovingAverage.lean#L183-L203), [`result_14_21_moments_infinite_order_moving_of_linearProcess`](../../../lean/Hansen_METRICS/Ch14/InfiniteMovingAverage.lean#L206-L276)
