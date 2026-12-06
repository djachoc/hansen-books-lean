[Econometrics: records](../README.md) / [`ch15`](README.md)

### Result (15.5 impulse response equals Wold coefficient)

**Depends on:** Theorem 15.2, Definition (15.5 impulse response function)

**Regime.** covariance stationary non-deterministic m-vector time series Y_t with Wold representation (15.3)

**Delivers.** identification of the h-step impulse response matrix IRF(h) with the h-th Wold moving average matrix Theta_h

**Statement.**
We deduce that the impulse response matrix is $\mathop{\mathrm{IRF}}\nolimits(h)=\Theta _ {h}$, the $h^{t h}$ moving average coefficient matrix. The invididual impulse response is $\mathop{\mathrm{IRF}}\nolimits _ {i j}(h)=\Theta _ {h, i j}$, the $i j^{t h}$ element of $\Theta _ {h}$.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

**Proof.**
Recall the multivariate Wold representation

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} .
$$

We can calculate that the projection onto the history at time $t$ is

$$
    𝒫 _ {t}\left[Y _ {t+h}\right]=\mu+\sum _ {\ell=h}^{\infty} \Theta _ {\ell} e _ {t+h-\ell}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {h+\ell} e _ {t-\ell} .
$$

**Note (addendum).** Mathematical completion: Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary and purely non-deterministic with $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$ (`Theorem 15.2`), so $Y _ {t+h} = \mu + \lim _ {N \to \infty} \sum _ {\ell=0}^N \Theta _ {\ell}e _ {t+h-\ell}$ in $L^2(\Omega, ℱ, ℙ; ℝ^m)$. Because the Hilbert-space orthogonal projection $𝒫 _ t : L^2(\Omega; ℝ^m) \to (ℳ _ t)^m$ is linear and bounded with operator norm ${1}$ (Brockwell and Davis (1991, Proposition 2.3.2)), it commutes with $L^2$-convergent infinite series: $𝒫 _ t[Y _ {t+h}] = 𝒫 _ t[\mu] + \lim _ {N \to \infty} \sum _ {\ell=0}^N \Theta _ {\ell}𝒫 _ t[e _ {t+h-\ell}]$ in $L^2$. Since $1 \in ℳ _ t$, $𝒫 _ t[\mu] = \mu$; for $0 \le \ell \le h - 1$, `Theorem 15.1` gives $e _ {t+h-\ell} \perp ℳ _ {t+h-\ell-1} \supseteq ℳ _ t$, so $𝒫 _ t[e _ {t+h-\ell}] = 0$; for $\ell \ge h$, $e _ {t+h-\ell} = Y _ {t+h-\ell} - 𝒫 _ {t+h-\ell-1}[Y _ {t+h-\ell}] \in ℳ _ {t+h-\ell} \subseteq ℳ _ t$, so $𝒫 _ t[e _ {t+h-\ell}] = e _ {t+h-\ell}$. Reindexing $k = \ell - h \ge 0$ yields $𝒫 _ t[Y _ {t+h}] = \mu + \Theta _ h e _ t + \sum _ {k=1}^{\infty} \Theta _ {h+k}e _ {t-k} = 𝒫 _ {t-1}[Y _ {t+h}] + \Theta _ h e _ t$ in $L^2$. Under ${\Sigma \gt 0}$, post-multiplying $𝒫 _ t[Y _ {t+h}] - 𝒫 _ {t-1}[Y _ {t+h}] = \Theta _ h e _ t$ by $e _ t^{\prime}$ and taking expectations identifies $\mathop{\mathrm{IRF}}\nolimits(h) = 𝔼[(𝒫 _ t[Y _ {t+h}] - 𝒫 _ {t-1}[Y _ {t+h}])e _ t^{\prime}]\Sigma^{-1} = \Theta _ h$ uniquely.

**Note.** The derivation precedes the stated conclusion in the text, projecting the Wold representation onto the $\text{time-}t$ history. Section 15.5 Impulse Response. Source passage: Ch_15/Ch_15.md, lines 188-188; proof lines 176-186; manuscript p. 516.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/WoldImpulseResponse.lean#L40-L57). Also: [`result_15_5_impulse_response_equals_wold_projection`](../../../lean/Hansen_METRICS/Ch15/WoldImpulseResponse.lean#L59-L92), [`result_15_5_impulse_response_equals_wold_update`](../../../lean/Hansen_METRICS/Ch15/WoldImpulseResponse.lean#L94-L124)
