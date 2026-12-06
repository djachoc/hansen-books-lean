[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.20 MA(1) and MA(q) processes)

**Depends on:** Definition 14.2, Definition 14.6, Definition (14.7 ergodicity)

**Statement.**
The **first-order moving average process**, denoted **MA(1)**, is

$$
    Y _ {t}=\mu+e _ {t}+\theta e _ {t-1}
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process with $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\sigma^{2}$. The model is called a "moving average" because $Y _ {t}$ is a weighted average of the shocks $e _ {t}$ and $e _ {t-1}$.

The **q**$^{t h}$**-order moving average process**, denoted **MA(q)**, is

$$
    Y _ {t}=\mu+\theta _ {0} e _ {t}+\theta _ {1} e _ {t-1}+\theta _ {2} e _ {t-2}+\cdots+\theta _ {q} e _ {t-q}
$$

where $\theta _ {0}=1$.

**Note (addendum).** Mathematical completion: For any parameters $\mu, \theta _ 1, \dots, \theta _ q \in ℝ$ (with NO root or magnitude restrictions required for stationarity!) and weak white noise $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition 14.6`), the finite sum $Y _ t = \mu + e _ t + \sum _ {j=1}^q \theta _ j e _ {t-j}$ is well-defined pointwise on $\Omega$, belongs to $L^2(\Omega, ℱ, ℙ)$, and is covariance stationary (`Result (14.20 moments of MA(1) and MA(q) processes)`); if in addition $(e _ t) _ {t \in ℤ}$ is strictly stationary (and ergodic), e.g. i.i.d. $(0, \sigma^2)$, then $(Y _ t) _ {t \in ℤ}$ is also strictly stationary (and ergodic) by `Theorem 14.2` (`Theorem 14.5`) and $\alpha$-mixing with $\alpha _ Y(\ell) = 0$ for all $\ell \ge q + 1$ ($q$-dependent) when $(e _ t)$ is i.i.d. (`Theorem 14.12`).

**Note.** Section 14.20 Moving Average Processes. Source passage: Ch_14/Ch_14.md, lines 714-720, 738-744; manuscript p. 464-465.
