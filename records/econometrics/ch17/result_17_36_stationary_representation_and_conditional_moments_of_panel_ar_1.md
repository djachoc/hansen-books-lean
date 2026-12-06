[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.36 stationary representation and conditional moments of panel AR(1))

**Depends on:** Definition (17.36 dynamic panel autoregression model)

**Regime.** stationary panel AR(1) model (17.82) with &#124;alpha&#124; < 1, mutually independent u_i and serially uncorrelated mean-zero homoskedastic varepsilon\_{it}

**Delivers.** MA(infinity) representation (17.83) and conditional mean, variance, and autocorrelations given u_i

**Statement.**
If ${\vert\alpha\vert\lt1}$ the model (17.82) is stationary. By standard autoregressive backwards recursion we calculate that

$$
    Y _ {i t}=\sum _ {j=0}^{\infty} \alpha^{j}\left(u _ {i}+\varepsilon _ {i t}\right)=(1-\alpha)^{-1} u _ {i}+\sum _ {j=0}^{\infty} \alpha^{j} \varepsilon _ {i, t-j} . \qquad (17.83)
$$

Thus conditional on $u _ {i}$ the mean and variance of $Y _ {i t}$ are $(1-\alpha)^{-1} u _ {i}$ and $\left(1-\alpha^{2}\right)^{-1} \sigma _ {\varepsilon}^{2}$, respectively. The $k^{\text {th }}$ autocorrelation (conditional on $u _ {i}$ ) is $\alpha^{k}$. Notice that the effect of cross-section variation in $u _ {i}$ is to shift the mean but not the variance or serial correlation. This implies that if we view time series plots of $Y _ {i t}$ against time for a set of individuals $i$, the series $Y _ {i t}$ will appear to have different means but have similar variances and serial correlation.

**Referenced equations:**

$$
    Y _ {i t}=\alpha Y _ {i, t-1}+u _ {i}+\varepsilon _ {i t} \qquad (17.82)
$$

**Proof.** Not proved in source.

**Note (printed slip).** In the middle expression of (17.83), $\sum _ {j=0}^{\infty} \alpha^{j}(u _ {i} + \varepsilon _ {i t})$ prints $\varepsilon _ {i t}$; read $\varepsilon _ {i, t-j}$ (matching the right-hand side).

**Note (addendum).** Mathematical completion (omitted $L^{2}$-convergence proof of (17.83) and conditional moments): Assume ${\vert\alpha\vert \lt 1}$, and conditional on $u _ {i}$ let $\lbrace\varepsilon _ {it}\rbrace _ {t \in ℤ}$ satisfy $𝔼[\varepsilon _ {it} \mid u _ {i}] = 0$, $𝔼[\varepsilon _ {it}^{2} \mid u _ {i}] = \sigma _ {\varepsilon}^{2} \in (0, \infty)$, and $𝔼[\varepsilon _ {is}\varepsilon _ {it} \mid u _ {i}] = 0$ for all $s \ne t$ (reading $\varepsilon _ {i,t-j}$ in the middle sum of (17.83)). Step 1 (*Well-definedness in* $L^{2}$ *and a.s.*): Define the partial sums $S _ {i,t,M} := \sum _ {j=0}^{M}\alpha^{j}\varepsilon _ {i,t-j}$. For $M \gt L \ge 0$, conditional orthogonality gives $𝔼[(S _ {i,t,M} - S _ {i,t,L})^{2} \mid u _ {i}] = \sigma _ {\varepsilon}^{2}\sum _ {j=L+1}^{M}\alpha^{2j} \le \sigma _ {\varepsilon}^{2}\frac{\alpha^{2(L+1)}}{1 - \alpha^{2}} \to 0$ as $L, M \to \infty$ since $\alpha^{2} \lt 1$; furthermore, $\sum _ {j=0}^{\infty}𝔼[\vert\alpha^{j}\varepsilon _ {i,t-j}\vert \mid u _ {i}] \le \sigma _ {\varepsilon}\sum _ {j=0}^{\infty}\vert\alpha\vert^{j} = \frac{\sigma _ {\varepsilon}}{1 - \vert\alpha\vert} \lt \infty$, so by Tonelli's theorem for series (with $\sum _ {j}\vert\alpha\vert^{j} \lt \infty$ from `Theorem 14.20`; Brockwell and Davis (1991, Proposition 3.1.1)), $\xi _ {it} := \sum _ {j=0}^{\infty}\alpha^{j}\varepsilon _ {i,t-j}$ converges both almost surely and in $L^{2}$ (conditionally on $u _ {i}$, and unconditionally whenever $𝔼[u _ {i}^{2}] \lt \infty$). Setting $Y _ {it} := (1 - \alpha)^{-1}u _ {i} + \xi _ {it}$ yields $\alpha Y _ {i,t-1} + u _ {i} + \varepsilon _ {it} = (\frac{\alpha}{1 - \alpha} + 1)u _ {i} + \varepsilon _ {it} + \sum _ {j=0}^{\infty}\alpha^{j+1}\varepsilon _ {i,t-1-j} = (1 - \alpha)^{-1}u _ {i} + \sum _ {\ell=0}^{\infty}\alpha^{\ell}\varepsilon _ {i,t-\ell} = Y _ {it}$; conversely, any $\text{conditional-}L^{2}$-bounded solution of (17.82) satisfies $Y _ {it} - [(1 - \alpha^{m})/(1 - \alpha)]u _ {i} - \sum _ {j=0}^{m-1}\alpha^{j}\varepsilon _ {i,t-j} = \alpha^{m}Y _ {i,t-m} \xrightarrow{L^{2}} 0$ as $m \to \infty$, proving uniqueness (`Theorem 14.21`). Step 2 (*Conditional mean, variance, and autocorrelations*): Taking conditional expectation given $u _ {i}$ inside the $L^{1}$-convergent series gives $𝔼[Y _ {it} \mid u _ {i}] = (1 - \alpha)^{-1}u _ {i} + \sum _ {j=0}^{\infty}\alpha^{j}𝔼[\varepsilon _ {i,t-j} \mid u _ {i}] = (1 - \alpha)^{-1}u _ {i}$. Thus $Y _ {it} - 𝔼[Y _ {it} \mid u _ {i}] = \xi _ {it}$, and for any integer lag $k \ge 0$, $L^{2}$-continuity of the inner product gives $\mathop{\mathrm{cov}}\nolimits(Y _ {it}, Y _ {i,t-k} \mid u _ {i}) = 𝔼[\xi _ {it}\xi _ {i,t-k} \mid u _ {i}] = \sum _ {j=0}^{\infty}\sum _ {\ell=0}^{\infty}\alpha^{j+\ell}𝔼[\varepsilon _ {i,t-j}\varepsilon _ {i,t-k-\ell} \mid u _ {i}] = \sigma _ {\varepsilon}^{2}\sum _ {\ell=0}^{\infty}\alpha^{(k+\ell)+\ell} = \alpha^{k}\sigma _ {\varepsilon}^{2}\sum _ {\ell=0}^{\infty}(\alpha^{2})^{\ell} = \frac{\alpha^{k}\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}$ (`Result (14.22 AR(1) moments and autocorrelations)`). Setting $k = 0$ gives $\mathop{\mathrm{var}}\nolimits(Y _ {it} \mid u _ {i}) = (1 - \alpha^{2})^{-1}\sigma _ {\varepsilon}^{2} \gt 0$, and dividing the $\text{lag-}k$ autocovariance by $\mathop{\mathrm{var}}\nolimits(Y _ {it} \mid u _ {i})$ yields $\mathop{\mathrm{corr}}\nolimits(Y _ {it}, Y _ {i,t-k} \mid u _ {i}) = \alpha^{k}$ for $k \ge 0$ ($\alpha^{\vert k\vert}$ for $k \in ℤ$).

**Note.** Section 17.36 Dynamic Panel Models. Source passage: Ch_17/Ch_17.md, lines 1814-1820; manuscript p. 640.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/StationaryAR.lean#L112-L183)
