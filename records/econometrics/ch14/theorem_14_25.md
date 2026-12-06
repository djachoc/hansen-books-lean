[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.25

**Depends on:** Definition 14.2, Definition 14.7, Definition (14.7 ergodicity), Definition (14.18 infinite-order autoregressive representation and polynomial roots), Definition (14.25 AR(p) process and companion matrix), Definition (14.27 ARMA and ARIMA processes)

**Regime.** ARMA(p,q) process (14.43) with strictly stationary and ergodic white noise e_t and all roots of alpha(z) outside the unit circle

**Delivers.** strict stationarity, ergodicity, and convergent MA(infty) representation Y_t = mu + b(L) e_t with b_j = O(j^p beta^j) and sum\_{j=0}^infty &#124;b_j&#124; < infty

**Statement.**
**Theorem 14.25** The ARMA(p,q) process (14.43) is strictly stationary and ergodic if all roots of $\alpha(z)$ lie outside the unit circle. In this case we can write

$$
    Y _ {t}=\mu+b(\mathrm{\nobreakspace L}) e _ {t}
$$

where $b _ {j}=O\left(j^{p} \beta^{j}\right)$ and $\sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert\lt\infty$.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+\theta _ {0} e _ {t}+\theta _ {1} e _ {t-1}+\theta _ {2} e _ {t-2}+\cdots+\theta _ {q} e _ {t-q} \qquad (14.43)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.25): Assume $(e _ t) _ {t \in ℤ}$ is strictly stationary and ergodic with $𝔼\vert e _ t\vert \lt \infty$, and every complex root of $\alpha(z) = 1 - \alpha _ 1 z - \cdots - \alpha _ p z^p = 0$ lies strictly outside the unit circle ($\vert z\vert \gt 1$; Brockwell and Davis (1991, Theorem 3.1.1)). (1) *Existence, causal* $\mathop{\mathrm{MA}}\nolimits(\infty)$ *expansion, strict stationarity, and ergodicity*: Set $u _ t := \theta(\mathrm{L})e _ t = e _ t + \sum _ {\ell=1}^q \theta _ \ell e _ {t-\ell}$ ($\theta _ 0 := 1$). Because $u _ t$ is a continuous finite-lag function of $(e _ t, \dots, e _ {t-q})$, $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic by `Theorem 14.5`, with $𝔼\vert u _ t\vert \le \big(\sum _ {\ell=0}^q \vert\theta _ \ell\vert\big)𝔼\vert e _ 0\vert \lt \infty$. Since $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + u _ t$ is an $\mathop{\mathrm{AR}}\nolimits(p)$ equation driven by the strictly stationary, ergodic, integrable innovation sequence $(u _ t) _ {t \in ℤ}$ and all roots of $\alpha(z) = 0$ satisfy $\vert z\vert \gt 1$, applying `Theorem 14.23` and `Theorem 14.24` (parts (2)–(3) of its completion) to $(u _ t) _ {t \in ℤ}$ proves that there exists a $ℙ$-a.s. unique strictly stationary solution $(Y _ t) _ {t \in ℤ}$ of $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + \theta(\mathrm{L})e _ t$, that $(Y _ t) _ {t \in ℤ}$ is ergodic, and that $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \sum _ {k=0}^\infty b _ k u _ {t-k}$ converges absolutely $ℙ$-a.s. and in $L^1$, where $b(z) = \alpha(z)^{-1} = \sum _ {k=0}^\infty b _ k z^k$ satisfies $\vert b _ k\vert \le C\bar{\rho}^k$ ($\bar{\rho} \in (0, 1)$, $\sum _ {k=0}^\infty \vert b _ k\vert \lt \infty$). Substituting $u _ {t-k} = \sum _ {\ell=0}^q \theta _ \ell e _ {t-k-\ell}$ and rearranging the finite/absolutely summable double sum on the full-measure event $\bigcap _ {t \in ℤ}\lbrace\sum _ {j=0}^\infty \vert e _ {t-j}\vert\bar{\rho}^j \lt \infty\rbrace$ yields the explicit causal $\mathop{\mathrm{MA}}\nolimits(\infty)$ representation $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \sum _ {j=0}^\infty \psi _ j e _ {t-j}$ where $\psi(z) := \frac{\theta(z)}{\alpha(z)} = \sum _ {j=0}^\infty \psi _ j z^j$ has exponentially decaying coefficients $\psi _ j = \sum _ {\ell=0}^{\min(j, q)} \theta _ \ell b _ {j-\ell}$ satisfying $\sum _ {j=0}^\infty \vert\psi _ j\vert \le \big(\sum _ {\ell=0}^q \vert\theta _ \ell\vert\big)\big(\sum _ {k=0}^\infty \vert b _ k\vert\big) \lt \infty$. (2) *Note on invertibility and Wold innovation*: No condition on the roots of $\theta(z)$ is needed for stationarity or ergodicity; if in addition all roots of $\theta(z) = 0$ satisfy $\vert z\vert \gt 1$ and $e _ t \sim \mathrm{WN}(0, \sigma^2)$, then by `Theorem 14.19` (or Brockwell and Davis (1991, Theorem 3.1.2)), $\pi(z) := \frac{\alpha(z)}{\theta(z)} = 1 + \sum _ {k=1}^\infty \pi _ k z^k$ has exponentially decaying coefficients and $e _ t = -\frac{\alpha _ 0}{\theta(1)} + \pi(\mathrm{L})Y _ t$ coincides with the Wold innovation $Y _ t - 𝒫 _ {t-1}[Y _ t]$.

**Note.** Section 14.27 ARMA and ARIMA Processes. Source passage: Ch_14/Ch_14.md, lines 1217-1223; manuscript p. 476.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ARMAStability.lean#L156-L170)
