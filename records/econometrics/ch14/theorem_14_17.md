[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.17

**Depends on:** Definition 14.1, Definition 14.6, Definition (14.14 linear projection onto infinite past history), Theorem 14.16

**Regime.** covariance stationary scalar Y_t with positive projection error variance sigma^2 > 0 in (14.19)

**Delivers.** Wold decomposition Y_t = mu_t + sum\_{j=0}^infty b_j e\_{t-j} with b_0 = 1, sum\_{j=1}^infty b_j^2 < infty, white noise projection errors e_t, and deterministic component mu_t = lim\_{m->infty} P\_{t-m}[Y_t]

**Statement.**
**Theorem 14.17 The Wold Decomposition** If $Y _ {t}$ is covariance stationary and $\sigma^{2}\gt0$ where $\sigma^{2}$ is the projection error variance (14.19), then $Y _ {t}$ has the linear representation

$$
    Y _ {t}=\mu _ {t}+\sum _ {j=0}^{\infty} b _ {j} e _ {t-j} \qquad (14.20)
$$

where $e _ {t}$ are the white noise projection errors (14.18), $b _ {0}=1$,

$$
    \sum _ {j=1}^{\infty} b _ {j}^{2}\lt\infty, \qquad (14.21)
$$

and

$$
    \mu _ {t}=\lim _ {m \rightarrow \infty} 𝒫 _ {t-m}\left[Y _ {t}\right] . \qquad (14.22)
$$

**Referenced equations:**

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (14.18)
$$

$$
    \sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty . \qquad (14.19)
$$

**Proof.**
(Sketch) Consider the projection of $Y _ {t}$ onto $\left(\ldots, e _ {t-1}, e _ {t}\right)$. Since the projection errors $e _ {t}$ are uncorrelated, the coefficients of this projection are the bivariate projection coefficients $b _ {j}=$ $𝔼\left[Y _ {t} e _ {t-j}\right] / 𝔼\left[e _ {t-j}^{2}\right]$. The leading coefficient is

$$
    b _ {0}=\frac{𝔼\left[Y _ {t} e _ {t}\right]}{\sigma^{2}}=\frac{\sum _ {j=1}^{\infty} \alpha _ {j} 𝔼\left[Y _ {t-j} e _ {t}\right]+𝔼\left[e _ {t}^{2}\right]}{\sigma^{2}}=1
$$

using Theorem 14.16. By Bessel's Inequality (Brockwell and Davis, 1991, Corollary 2.4.1),

$$
    \sum _ {j=1}^{\infty} b _ {j}^{2}=\sigma^{-4} \sum _ {j=1}^{\infty}\left(𝔼\left[Y _ {t} e _ {t}\right]\right)^{2} \leq \sigma^{-4}\left(𝔼\left[Y _ {t}^{2}\right]\right)^{2}\lt\infty
$$

because $𝔼\left[Y _ {t}^{2}\right]\lt\infty$ by the assumption of covariance stationarity.

The error from the projection of $Y _ {t}$ onto $\left(\ldots, e _ {t-1}, e _ {t}\right)$ is $\mu _ {t}=Y _ {t}-\sum _ {j=0}^{\infty} b _ {j} e _ {t-j}$. The fact that this can be written as (14.22) is technical. See Theorem 5.7.1 of Brockwell and Davis (1991).

**Note (printed slip).** In the Bessel's inequality display of the proof sketch, the sum prints $\sum _ {j=1}^{\infty}(𝔼[Y _ {t}e _ {t}])^{2} \leq \sigma^{-4}(𝔼[Y _ {t}^{2}])^{2}$; read $\sum _ {j=1}^{\infty}(𝔼[Y _ {t}e _ {t-j}])^{2}$ (with Bessel's inequality giving $\sum _ {j=1}^{\infty} b _ {j}^{2} \leq \sigma^{-2}𝔼[Y _ {t}^{2}] \lt \infty$).

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.17): Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$) with Wold innovation $e _ t = Y _ t - 𝒫 _ {t-1}[Y _ t]$ and $\sigma^2 = 𝔼[e _ t^2] \lt \infty$ (`Theorem 14.16`; Brockwell and Davis (1991, Theorem 5.7.1)). Let $ℳ _ s := \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ {s-\ell} : \ell \ge 0\rbrace)$ for $s \in ℤ$. For every $s \in ℤ$, $e _ s = Y _ s - 𝒫 _ {s-1}[Y _ s] \in ℳ _ s$ and $e _ s \perp ℳ _ {s-1}$; conversely, every generator of $ℳ _ s$ is either in $ℳ _ {s-1}$ or equals $Y _ s = 𝒫 _ {s-1}[Y _ s] + e _ s \in ℳ _ {s-1} + \mathop{\mathrm{span}}\nolimits\lbrace e _ s\rbrace$, and since $ℳ _ {s-1}$ is closed and $\mathop{\mathrm{span}}\nolimits\lbrace e _ s\rbrace$ is finite-dimensional, $ℳ _ {s-1} \oplus \mathop{\mathrm{span}}\nolimits\lbrace e _ s\rbrace$ is already closed in $L^2$, giving the exact orthogonal direct sum $ℳ _ s = ℳ _ {s-1} \oplus \mathop{\mathrm{span}}\nolimits\lbrace e _ s\rbrace$. Iterating this decomposition $m \ge 1$ times from $s = t$ down to $s = t - m + 1$ yields the pairwise-orthogonal direct sum $ℳ _ t = ℳ _ {t-m} \oplus \bigoplus _ {j=0}^{m-1} \mathop{\mathrm{span}}\nolimits\lbrace e _ {t-j}\rbrace$. Consider two cases: (i) If $\sigma^2 = 0$, then $e _ s = 0$ $ℙ$-a.s. for all $s \in ℤ$, so $ℳ _ t = ℳ _ {t-m}$ for all $m \ge 1$, $𝒫 _ {t-m}[Y _ t] = Y _ t$ $ℙ$-a.s., and setting $b _ 0 := 1$, $b _ j := 0$ ($j \ge 1$) trivially satisfies the finite decomposition $Y _ t = \sum _ {j=0}^{m-1} b _ j e _ {t-j} + 𝒫 _ {t-m}[Y _ t]$ with $\sum _ {j=0}^\infty b _ j^2 = 1 \lt \infty$. (ii) If $\sigma^2 \gt 0$, then $\lbrace e _ {t-j}/\sigma : 0 \le j \le m - 1\rbrace$ is an orthonormal basis of $\bigoplus _ {j=0}^{m-1} \mathop{\mathrm{span}}\nolimits\lbrace e _ {t-j}\rbrace$. Projecting $Y _ t \in ℳ _ t$ onto the orthogonal decomposition $ℳ _ {t-m} \oplus \bigoplus _ {j=0}^{m-1} \mathop{\mathrm{span}}\nolimits\lbrace e _ {t-j}\rbrace$ gives $Y _ t = 𝒫 _ {t-m}[Y _ t] + \sum _ {j=0}^{m-1} b _ j e _ {t-j}$ in $L^2$ ($ℙ$-a.s.), where $b _ j := \frac{𝔼[Y _ t e _ {t-j}]}{\sigma^2} = \frac{𝔼[(Y _ t - \mu)e _ {t-j}]}{\sigma^2}$ is independent of $t$ by covariance stationarity of $(Y _ t, e _ t)$ (as $e _ {t-j} = \lim _ {p \to \infty} e _ {t-j}^{(p)}$ in $L^2$ with time-invariant weights from `Theorem 14.16`) and independent of $m$. At $j = 0$, since $𝒫 _ {t-1}[Y _ t] \in ℳ _ {t-1} \perp e _ t$, $𝔼[Y _ t e _ t] = 𝔼[e _ t^2] = \sigma^2$, giving $b _ 0 = 1$. Finally, since $1 \in ℳ _ {t-m}$, $𝒫 _ {t-m}[Y _ t] - \mu = 𝒫 _ {t-m}[Y _ t - \mu] \in ℳ _ {t-m}$ is orthogonal to $\sum _ {j=0}^{m-1} b _ j e _ {t-j}$, so Pythagoras's theorem gives $\sigma^2 \sum _ {j=0}^{m-1} b _ j^2 + 𝔼[(𝒫 _ {t-m}[Y _ t] - \mu)^2] = 𝔼[(Y _ t - \mu)^2] = \gamma(0)$ for every $m \ge 1$; letting $m \to \infty$ yields Bessel's bound $\sum _ {j=0}^\infty b _ j^2 \le \gamma(0)/\sigma^2 \lt \infty$.

**Note.** Section 14.47 gives a proof sketch deriving the projection coefficients and square-summability via Bessel's inequality and cites Theorem 5.7.1 of Brockwell and Davis (1991) for (14.22). Section 14.16 The Wold Decomposition. Source passage: Ch_14/Ch_14.md, lines 607-623; proof lines 2524-2538; manuscript p. 462.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Wold.lean#L23-L59)
