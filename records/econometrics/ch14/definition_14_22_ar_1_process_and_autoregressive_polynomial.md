[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.22 AR(1) process and autoregressive polynomial)

**Depends on:** Definition 14.2, Definition 14.6, Definition 14.7, Definition (14.7 ergodicity)

**Statement.**
The **first-order autoregressive process**, denoted **AR(1)**, is

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process with $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\sigma^{2}$. The AR(1) model is probably the single most important model in econometric time series analysis.

We can also express the AR(1) process using the lag operator notation:

$$
    \left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right) Y _ {t}=\alpha _ {0}+e _ {t} . \qquad (14.28)
$$

We can write this as $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+e _ {t}$ where $\alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}$. We call $\alpha(z)=1-\alpha _ {1} z$ the **autoregressive polynomial** of $Y _ {t}$.

**Note (addendum).** Mathematical completion: In Lean 4 one must distinguish between the *difference equation* $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$ ($t \in ℤ$) and a *stochastic process* solving it (Brockwell and Davis (1991, Section 3.1)): without a stationarity or initial-condition constraint, the difference equation on $ℤ$ is underdetermined whenever $\alpha _ 1 \ne 0$, because adding any homogeneous term $C\alpha _ 1^t$ ($C$ an arbitrary random variable) to a solution $Y _ t$ yields another solution $Y _ t + C\alpha _ 1^t$ of the exact same equation! Imposing stationarity (`Theorem 14.21` when $\vert\alpha _ 1\vert \lt 1$) eliminates all homogeneous modes $C\alpha _ 1^t \ne 0$ and selects a $ℙ$-a.s. unique causal stationary solution $Y _ t = \frac{\alpha _ 0}{1 - \alpha _ 1} + \sum _ {k=0}^\infty \alpha _ 1^k e _ {t-k}$; conversely, when $\vert\alpha _ 1\vert \gt 1$ and $𝔼\vert e _ t\vert \lt \infty$, a unique stationary solution STILL exists on $ℤ$, namely the *non-causal* future-looking expansion $Y _ t = -\frac{\alpha _ 0}{\alpha _ 1 - 1} - \sum _ {j=1}^\infty \alpha _ 1^{-j} e _ {t+j}$ (Brockwell and Davis (1991, Example 3.1.2)), which violates causality because $Y _ t$ depends on future shocks $(e _ {t+1}, e _ {t+2}, \dots)$ so $\mathop{\mathrm{cov}}\nolimits(Y _ {t-1}, e _ t) = -\alpha _ 1^{-1}\sigma^2 \ne 0$!

**Note.** Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 790-796, 897-903; manuscript p. 466-469.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
