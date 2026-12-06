[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.23 random walk and explosive AR(1) processes)

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial)

**Statement.**
If $\alpha _ {0}=0$ and $\alpha _ {1}=1$ the model is known as a **random walk**.

$$
    Y _ {t}=Y _ {t-1}+e _ {t} .
$$

This is also called a **unit root process**, a **martingale**, or an **integrated process**. By back-substitution

$$
    Y _ {t}=Y _ {0}+\sum _ {j=1}^{t} e _ {j} .
$$

Thus the initial condition does not disappear for large $t$. Consequently the series is non-stationary. The autoregressive polynomial $\alpha(z)=1-z$ is not invertible, meaning that $Y _ {t}$ cannot be written as a convergent function of the infinite past history of $e _ {t}$.

If $\alpha _ {1}\gt1$ the process is **explosive**. The model (14.25) with $\alpha _ {1}\gt1$ exhibits exponential growth and high sensitivity to initial conditions. Explosive autoregressive processes do not seem to be good descriptions for most economic time series. While aggregate time series such as the GDP process displayed in Figure 14.1(a) exhibit a similar exponential growth pattern, the exponential growth can typically be removed by taking logarithms.

The case $\alpha _ {1}\lt-1$ induces explosive oscillating growth and does not appear to be empirically relevant for economic applications.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

**Note (addendum).** Mathematical completion: Initialized at $t = 0$ with a random variable $Y _ 0$ on $(\Omega, ℱ, ℙ)$, induction on $t \ge 1$ yields: (1) for the random walk with drift (14.30), $Y _ t = Y _ 0 + \alpha _ 0 t + \sum _ {j=1}^t e _ j$, so if $𝔼[Y _ 0^2] \lt \infty$, $e _ t \sim \mathrm{WN}(0, \sigma^2)$ with $\sigma^2 \gt 0$, and $\mathop{\mathrm{cov}}\nolimits(Y _ 0, e _ j) = 0$ for $j \ge 1$, then $𝔼[Y _ t] = 𝔼[Y _ 0] + \alpha _ 0 t$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = \mathop{\mathrm{var}}\nolimits[Y _ 0] + t\sigma^2 \to \infty$, and for $1 \le s \le t$, $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ s) = \mathop{\mathrm{var}}\nolimits[Y _ 0] + s\sigma^2$ (giving sample-path persistence $\mathop{\mathrm{corr}}\nolimits(Y _ t, Y _ s) = \sqrt{s/t} \to 1$ as $t \to \infty$ with $t - s = k$ fixed, yet non-stationarity because $\mathop{\mathrm{var}}\nolimits[Y _ t]$ depends linearly on $t$); (2) for the explosive $\mathop{\mathrm{AR}}\nolimits(1)$ ($\vert\alpha _ 1\vert \gt 1$ with $\alpha _ 0 = 0$), unrolling forward from $Y _ 0$ gives $Y _ t = \alpha _ 1^t Y _ 0 + \sum _ {j=0}^{t-1} \alpha _ 1^j e _ {t-j} = \alpha _ 1^t \big(Y _ 0 + \sum _ {m=1}^t \alpha _ 1^{-m}e _ m\big)$, whose variance $\alpha _ 1^{2t}\mathop{\mathrm{var}}\nolimits[Y _ 0] + \sigma^2 \frac{\alpha _ 1^{2t} - 1}{\alpha _ 1^2 - 1}$ grows exponentially at rate $\alpha _ 1^{2t} \to \infty$ (with $\alpha _ 1^{-t}Y _ t \overset{L^2, \text{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Y _ 0 + \sum _ {m=1}^\infty \alpha _ 1^{-m}e _ m$, explaining why explosive OLS converges at super-fast rate $\alpha _ 1^n$ to a Cauchy/non-Gaussian limit when $e _ t \sim \mathrm{N}(0, \sigma^2)$, White (1958)).

**Note.** Section 14.23 Unit Root and Explosive AR(1) Processes. Source passage: Ch_14/Ch_14.md, lines 955-967, 976-978; manuscript p. 470-471.

**Note (references).** (1) White, John S. (1958): “The limiting distribution of the serial correlation coefficient in the explosive case,” *The Annals of Mathematical Statistics*, 29, 1188-1197. · [DOI 10.1214/aoms/1177706450](https://doi.org/10.1214/aoms/1177706450)
