[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.9

**Depends on:** Theorem 16.1, Theorem 16.6, Theorem 16.8

**Regime.** Random walk $Y _ t = \alpha Y _ {t-1} + e _ t$ with $\alpha = 1$ and strictly stationary, ergodic martingale difference innovations $(e _ t, ℱ _ t)$ with finite variance $\sigma^2$.

**Delivers.** Super-consistent $O _ p(n^{-1})$ rate and Dickey-Fuller coefficient limit distribution $n(\widehat{\alpha} - 1) \xrightarrow{d} (\int _ 0^1 W dW) / (\int _ 0^1 W^2)$ for the OLS estimator without intercept.

**Statement.**
**Theorem 16.9 Dickey-Fuller Coefficient Distribution** If $Y _ {t}=\alpha Y _ {t-1}+e _ {t}$ with $\alpha=1$, and $\left(e _ {t}, ℱ _ {t}\right)$ is a strictly stationary and ergodic martingale difference sequence with a finite variance, then

$$
    n(\widehat{\alpha}-1) \underset{d}{\rightarrow} \frac{\int _ {0}^{1} W d W}{\int _ {0}^{1} W^{2}} .
$$

**Proof.**
Consider least squares estimation of the AR(1) parameter $\alpha$ in the model $Y _ {t}=\alpha Y _ {t-1}+e _ {t}$. The centered estimator is $\widehat{\alpha}-\alpha=\left(\sum _ {t=1}^{n-1} \mkern0mu Y _ {t}^{2}\right)^{-1}\left(\sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}\right)$. We use the scaling

$$
    n(\widehat{\alpha}-\alpha)=\frac{\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}}{\frac{1}{n^{2}} \sum _ {t=1}^{n-1} Y _ {t}^{2}} .
$$

We examine the denominator and numerator separately under the assumption $\alpha=1$.

Similarly to our analysis of the sample mean the denominator can be written as an integral. Thus

$$
    \frac{1}{n^{2}} \sum _ {t=1}^{n-1} Y _ {t}^{2}=\frac{1}{n} \sum _ {t=1}^{n-1}\left(\frac{1}{n^{1 / 2}} Y _ {t}\right)^{2}=\int _ {0}^{1} Z _ {n}(r)^{2} d r \underset{d}{\longrightarrow} \int _ {0}^{1} B(r)^{2} d r=\sigma^{2} \int _ {0}^{1} W(r)^{2} d r .
$$

The convergence is by the continuous mapping theorem ${ }^{4}$. The final equality recognizes that if $B(r)$ has variance $\sigma^{2}$ then $B(r)^{2}=\sigma^{2} W(r)^{2}$ where $W(r)$ is standard Brownian motion. For conciseness we often write the final integral as $\int _ {0}^{1} W^{2}$.

For the numerator we appeal to Theorem 16.6.

$$
    \frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}=\int _ {0}^{1} Z _ {n} d S _ {n} \underset{d}{\longrightarrow} \int _ {0}^{1} B d B=\sigma^{2} \int _ {0}^{1} W d W .
$$

This limiting stochastic integral is quite famous. It is known as Itô's integral.

Returning to the least squares estimation problem we have shown that when $\alpha=1$

$$
    n(\widehat{\alpha}-1) \underset{d}{\longrightarrow} \frac{\frac{\sigma^{2}}{2}\left(W(1)^{2}-1\right)}{\sigma^{2} \int _ {0}^{1} W^{2}}=\frac{\int _ {0}^{1} W d W}{\int _ {0}^{1} W^{2}} .
$$

**Note (addendum).** Mathematical completion: Two implicit hypotheses and a joint-convergence step are required for formal verification: (1) *Strict positivity* $\sigma^{2} = 𝔼[e _ {t}^{2}] \gt 0$ *and finite initial condition* $Y _ {0}$: If $\sigma^{2} = 0$ (with $Y _ {0} = 0$), then $Y _ {t} = 0$ a.s. for all $t$ and $\widehat{\alpha} = 0/0$ is undefined; when $\sigma^{2} \gt 0$, $\int _ {0}^{1}W(r)^{2}\thinspace dr \gt 0$ holds $ℙ$-a.s. (if $\int _ {0}^{1}W(r)^{2}\thinspace dr = 0$ for a continuous path $W$, then $W \equiv 0$ on $[0, 1]$, which has probability ${0}$ since $W(1) \sim \mathrm{N}(0, 1){}$), so $\sum _ {t=1}^{n-1}Y _ {t}^{2} \gt 0$ holds with probability approaching ${1}$ (also assume $n \ge 2$ and $Y _ {0}$ is $ℱ _ {0}$-measurable and finite a.s.). (2) *Joint convergence of numerator and denominator*: Separate marginal convergence of $A _ {n} := n^{-1}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1}$ and $B _ {n} := n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}$ does *not* by itself justify $A _ {n}/B _ {n} \xrightarrow{d} A/B$ without *joint* convergence $(A _ {n}, B _ {n}) \xrightarrow{d} (\sigma^{2}\int _ {0}^{1}W\thinspace dW,\thinspace \sigma^{2}\int _ {0}^{1}W^{2})$. Joint convergence follows cleanly without extra machinery from the exact algebraic identity $Y _ {t+1}^{2} - Y _ {t}^{2} = 2Y _ {t}e _ {t+1} + e _ {t+1}^{2}$, which sums to $A _ {n} = \frac{1}{2}\bigl(\frac{1}{n}Y _ {n}^{2} - \frac{1}{n}Y _ {1}^{2} - \frac{1}{n}\sum _ {t=1}^{n-1}e _ {t+1}^{2}\bigr) = \frac{1}{2}Z _ {n}(1)^{2} - \frac{1}{2n}\sum _ {t=2}^{n}e _ {t}^{2} + o _ {p}(1)$: since $Z _ {n} \xrightarrow{d} \sigma W$ in $\ell^{\infty}([0, 1])$ (`Theorem 16.1`) makes $(Z _ {n}(1)^{2}, \int _ {0}^{1}Z _ {n}(r)^{2}\thinspace dr) \xrightarrow{d} (\sigma^{2}W(1)^{2}, \sigma^{2}\int _ {0}^{1}W(r)^{2}\thinspace dr)$ jointly by the CMT, and the ergodic theorem (`Theorem 14.9`) gives $\frac{1}{n}\sum _ {t=2}^{n}e _ {t}^{2} \xrightarrow{p} \sigma^{2}$ (deterministic constant!), Slutsky's theorem (`Theorem 6.7`) yields joint convergence $(A _ {n}, B _ {n}) \xrightarrow{d} \bigl(\frac{\sigma^{2}}{2}(W(1)^{2} - 1),\thinspace \sigma^{2}\int _ {0}^{1}W^{2}\bigr)$, and `Theorem 16.8` plus the ratio CMT on $ℝ \times (0, \infty)$ complete the proof (Dickey and Fuller (1979)). Note two pivotal extensions: if $e _ {t}$ is serially correlated satisfying `Theorem 16.4` with $\omega^{2} = \sigma _ {e}^{2} + 2\lambda \gt 0$, `Theorem 16.7` adds a non-pivotal nuisance bias $n(\widehat{\alpha} - 1) \xrightarrow{d} (\int _ {0}^{1}W\thinspace dW + \lambda/\omega^{2})/(\int _ {0}^{1}W^{2})$ (Phillips (1987a, Theorem 3.1)); and under local-to-unity sequences $\alpha _ {n} = 1 + c/n$ ($c \in ℝ$), $n(\widehat{\alpha} - 1) \xrightarrow{d} c + (\int _ {0}^{1}J _ {c}\thinspace dW)/(\int _ {0}^{1}J _ {c}^{2})$ where $J _ {c}(r) = \int _ {0}^{r}e^{c(r-s)}\thinspace dW(s)$ is an Ornstein–Uhlenbeck process (Phillips (1987b, Theorem 1)).

**Note.** Derived in Section 16.9 before the theorem box by combining the continuous mapping theorem for $n^{-2}\sum Y _ t^2$ with Theorem 16.6 and Theorem 16.8 for $n^{-1}\sum Y _ t e _ {t+1}$. The commentary names this limit law the Dickey-Fuller Distribution and notes its negative mean and median (downward finite-sample bias when $\alpha = 1$). Section 16.9 Estimation of an AR(1). Source passage: Ch_16/Ch_16.md, lines 475-479; proof lines 437-459, 469-473; manuscript p. 561.

**Note (references).** (1) Dickey, David A. and Wayne A. Fuller (1979): “Distribution of the estimators for autoregressive time series with a unit root,” *Journal of the American Statistical Association*, 74, 427-431. · [DOI 10.1080/01621459.1979.10482531](https://doi.org/10.1080/01621459.1979.10482531) (2) Phillips, Peter C. B. (1987a): “Time series regression with a unit root,” *Econometrica*, 55, 277-301. · [DOI 10.2307/1913237](https://doi.org/10.2307/1913237) (3) Phillips, Peter C. B. (1987b): “Towards a unified asymptotic theory for autoregression,” *Biometrika*, 74, 535-547. · [DOI 10.1093/biomet/74.3.535](https://doi.org/10.1093/biomet/74.3.535)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/DickeyFullerCoefficientLimit.lean#L226-L240)
