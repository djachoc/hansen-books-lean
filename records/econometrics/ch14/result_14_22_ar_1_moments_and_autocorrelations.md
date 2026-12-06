[Econometrics: records](../README.md) / [`ch14`](README.md)

### Result (14.22 AR(1) moments and autocorrelations)

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition (14.22 AR(1) process and autoregressive polynomial), Theorem 14.20, Theorem 14.21

**Regime.** stationary AR(1) process (14.25) with &#124;alpha_1&#124; < 1 and white noise e_t of variance sigma^2

**Delivers.** closed-form mean mu = alpha_0/(1 - alpha_1), variance sigma^2/(1 - alpha_1^2), autocovariances gamma(k) = alpha_1^k var[Y_t], and autocorrelations rho(k) = alpha_1^k

**Statement.**
We can compute the moments of $Y _ {t}$ from (14.27)

$$
    \begin{gathered}
    𝔼\left[Y _ {t}\right]=\mu+\sum _ {k=0}^{\infty} \alpha _ {1}^{k} 𝔼\left[e _ {t-k}\right]=\mu \cr
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=\sum _ {k=0}^{\infty} \alpha _ {1}^{2 k} \mathop{\mathrm{var}}\nolimits\left[e _ {t-k}\right]=\frac{\sigma^{2}}{1-\alpha _ {1}^{2}} .
    \end{gathered}
$$

$$
    \begin{aligned}
    & \gamma(k)=\alpha _ {1}^{k} \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] \cr
    & \rho(k)=\alpha _ {1}^{k} .
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} \alpha _ {1}^{j} e _ {t-j} \qquad (14.27)
$$

**Proof.**
One way to calculate the moments is as follows. Apply expectations to both sides of (14.25)

$$
    𝔼\left[Y _ {t}\right]=\alpha _ {0}+\alpha _ {1} 𝔼\left[Y _ {t-1}\right]+𝔼\left[e _ {t}\right]=\alpha _ {0}+\alpha _ {1} 𝔼\left[Y _ {t-1}\right] .
$$

Stationarity implies $𝔼\left[Y _ {t-1}\right]=𝔼\left[Y _ {t}\right]$. Solving we find $𝔼\left[Y _ {t}\right]=\alpha _ {0} /\left(1-\alpha _ {1}\right)$. Similarly,

$$
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=\mathop{\mathrm{var}}\nolimits\left[\alpha Y _ {t-1}+e _ {t}\right]=\alpha _ {1}^{2} \mathop{\mathrm{var}}\nolimits\left[Y _ {t-1}\right]+\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\alpha _ {1}^{2} \mathop{\mathrm{var}}\nolimits\left[Y _ {t-1}\right]+\sigma^{2} .
$$

Stationarity implies $\mathop{\mathrm{var}}\nolimits\left[Y _ {t-1}\right]=\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]$. Solving we find $\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=\sigma^{2} /\left(1-\alpha _ {1}^{2}\right)$. This method is useful for calculation of autocovariances and autocorrelations. For simplicity set $\alpha _ {0}=0$ so that $𝔼\left[Y _ {t}\right]=0$ and $𝔼\left[Y _ {t}^{2}\right]=\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]$. We find

$$
    \gamma(1)=𝔼\left[Y _ {t-1} Y _ {t}\right]=𝔼\left[Y _ {t-1}\left(\alpha _ {1} Y _ {t-1}+e _ {t}\right)\right]=\alpha _ {1} \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]
$$

so

$$
    \rho(1)=\gamma(1) / \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=\alpha _ {1} .
$$

Furthermore,

$$
    \gamma(k)=𝔼\left[Y _ {t-k} Y _ {t}\right]=𝔼\left[Y _ {t-k}\left(\alpha _ {1} Y _ {t-1}+e _ {t}\right)\right]=\alpha _ {1} \gamma(k-1) .
$$

By recursion we obtain

**Note (printed slip).** The variance derivation prints $\mathop{\mathrm{var}}\nolimits[\alpha Y _ {t-1} + e _ {t}]$ without the subscript on $\alpha$; read $\mathop{\mathrm{var}}\nolimits[\alpha _ {1} Y _ {t-1} + e _ {t}]$.

**Note (addendum).** Mathematical completion: Assume $\vert\alpha _ 1\vert \lt 1$ and $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition 14.6`), and let $Y _ t = \frac{\alpha _ 0}{1 - \alpha _ 1} + \sum _ {j=0}^\infty \alpha _ 1^j e _ {t-j}$ be the unique covariance-stationary solution of $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$. Since $\sum _ {j=0}^\infty (\alpha _ 1^j)^2 = \sum _ {j=0}^\infty (\alpha _ 1^2)^j = \frac{1}{1 - \alpha _ 1^2} \lt \infty$ and $\sum _ {j=0}^\infty \vert\alpha _ 1\vert^j = \frac{1}{1 - \vert\alpha _ 1\vert} \lt \infty$, applying `Result (14.21 moments of infinite-order moving average process)` with $\mu = \frac{\alpha _ 0}{1 - \alpha _ 1}$ and $\theta _ j = \alpha _ 1^j$ immediately yields: (1) $𝔼[Y _ t] = \frac{\alpha _ 0}{1 - \alpha _ 1}$; (2) $\mathop{\mathrm{var}}\nolimits[Y _ t] = \gamma(0) = \sigma^2 \sum _ {j=0}^\infty \alpha _ 1^{2j} = \frac{\sigma^2}{1 - \alpha _ 1^2}$; (3) for every $k \ge 0$, $\gamma(k) = \sigma^2 \sum _ {j=0}^\infty \alpha _ 1^{j+k}\alpha _ 1^j = \alpha _ 1^k \sigma^2 \sum _ {j=0}^\infty \alpha _ 1^{2j} = \frac{\sigma^2 \alpha _ 1^k}{1 - \alpha _ 1^2} = \alpha _ 1^k \gamma(0)$ (and $\gamma(-k) = \alpha _ 1^{\vert k\vert}\gamma(0)$ for $k \lt 0$); (4) assuming additionally $\sigma^2 \gt 0$ so $\gamma(0) \gt 0$, $\rho(k) = \gamma(k)/\gamma(0) = \alpha _ 1^{\vert k\vert}$ for all $k \in ℤ$, and the long-run variance is $\Omega = \sum _ {k=-\infty}^\infty \gamma(k) = \sigma^2 \big(\sum _ {j=0}^\infty \alpha _ 1^j\big)^2 = \frac{\sigma^2}{(1 - \alpha _ 1)^2}$. Note also the Yule-Walker shortcut: since $Y _ {t-k} - \mu = \sum _ {j=0}^\infty \alpha _ 1^j e _ {t-k-j} \perp e _ t$ for all $k \ge 1$, multiplying $(Y _ t - \mu) = \alpha _ 1(Y _ {t-1} - \mu) + e _ t$ by $Y _ {t-k} - \mu$ and taking expectations gives $\gamma(k) = \alpha _ 1 \gamma(k - 1)$ for $k \ge 1$ and $\gamma(0) = \alpha _ 1^2 \gamma(0) + \sigma^2$.

**Note.** Derived directly in Section 14.22 by taking expectations, variances, and recursive covariances of (14.25). Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 847-854, 888-893; proof lines 856-886; manuscript p. 468-469.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/InfiniteMovingAverage.lean#L278-L323)
