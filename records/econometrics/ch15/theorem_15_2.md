[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.2

**Depends on:** Definition (15.3 multivariate linear projection and innovations), Definition 15.1

**Regime.** covariance stationary and non-deterministic m-vector time series Y_t

**Delivers.** multivariate Wold moving average representation Y_t = mu + sum\_{l=0}^infty Theta_l e\_{t-l} with white noise projection errors e_t and Theta_0 = I_m

**Statement.**
**Theorem 15.2** If $Y _ {t}$ is covariance stationary and non-deterministic then it has the linear representation

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

where $e _ {t}$ are the white noise projection errors and $\Theta _ {0}=𝑰 _ {m}$. The coefficient matrices $\Theta _ {\ell}$ are $m \times m$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.2): Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary in $ℝ^m$ ($𝔼\Vert Y _ t\Vert^2 \lt \infty$), purely non-deterministic in the sense that the remote-past subspace satisfies $\bigcap _ {k=1}^{\infty} ℳ _ {t-k} = \mathop{\mathrm{span}}\nolimits\lbrace1\rbrace$ (equivalently $\mu _ t := \lim _ {k \to \infty} 𝒫 _ {t-k}[Y _ t] = \mu = 𝔼[Y _ t]$ in $L^2$, extending `Definition (14.16 deterministic component and non-deterministic process)`), and—implicitly required for $\Theta _ 0 = 𝑰 _ m$ and unique matrices $\Theta _ {\ell}$ when ${\ell \ge 1}$—has nonsingular innovation covariance $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$ (full-rank process; if $\Sigma$ is singular, e.g., $e _ t = 0$ a.s. when $Y _ t \equiv \mu$, or $Y _ {2t} = Y _ {1,t-1}$ so $e _ {2t} = 0$ a.s., then $\Theta _ {\ell}$ is uniquely determined only modulo $\ker(\Sigma)$, where setting $\Theta _ 0 = 𝑰 _ m$ and $\Theta _ {\ell} = 𝔼[Y _ t e _ {t-\ell}^{\prime}]\Sigma^{+}$ via the Moore-Penrose pseudoinverse restores (15.3); see Brockwell and Davis (1991, Theorem 5.7.1) and Lütkepohl (2005, Section 2.1.3)). *Proof*: Let $\widetilde{ℳ} _ t := \lbrace Z \in ℳ _ t : 𝔼[Z] = 0\rbrace$ be the centered history subspace in $L^2(\Omega, ℱ, ℙ)$, and let $ℰ _ t := \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}\lbrace e _ {j,t-\ell} : 1 \le j \le m,\thinspace \ell \ge 0\rbrace \subseteq \widetilde{ℳ} _ t$. By `Theorem 15.1`, for every $r \ge 0$ we have $\widetilde{ℳ} _ {t-r} = \widetilde{ℳ} _ {t-r-1} \oplus \mathop{\mathrm{span}}\nolimits\lbrace e _ {1,t-r}, \dots, e _ {m,t-r}\rbrace$ as an orthogonal direct sum in $L^2$; iterating $K$ steps gives $\widetilde{ℳ} _ t = \widetilde{ℳ} _ {t-K} \oplus \bigoplus _ {\ell=0}^{K-1} \mathop{\mathrm{span}}\nolimits\lbrace e _ {1,t-\ell}, \dots, e _ {m,t-\ell}\rbrace$. Hence any $W \in \widetilde{ℳ} _ t \cap ℰ _ t^{\perp}$ lies in $\widetilde{ℳ} _ {t-K}$ for every $K \ge 1$, so $W \in \bigcap _ {K=1}^{\infty} \widetilde{ℳ} _ {t-K} = \lbrace0\rbrace$ by pure non-determinism, proving $\widetilde{ℳ} _ t = ℰ _ t$. Under ${\Sigma \gt 0}$, setting $\varepsilon _ s := \Sigma^{-1/2}e _ s$ gives an orthonormal sequence $\lbrace\varepsilon _ {j,t-\ell} : 1 \le j \le m,\thinspace \ell \ge 0\rbrace$ in $L^2$ whose closed span is $ℰ _ t$. Since $Y _ {it} - \mu _ i \in \widetilde{ℳ} _ t = ℰ _ t$, Fourier expansion in Hilbert space (Brockwell and Davis (1991, Theorem 2.4.2)) gives $Y _ t - \mu = \sum _ {\ell=0}^{\infty} \boldsymbol{\Psi} _ {\ell}\varepsilon _ {t-\ell} = \sum _ {\ell=0}^{\infty} \Theta _ {\ell}e _ {t-\ell}$ in $L^2(\Omega; ℝ^m)$, where $\boldsymbol{\Psi} _ {\ell} = 𝔼[(Y _ t - \mu)\varepsilon _ {t-\ell}^{\prime}]$ and $\Theta _ {\ell} = \boldsymbol{\Psi} _ {\ell}\Sigma^{-1/2} = 𝔼[(Y _ t - \mu)e _ {t-\ell}^{\prime}]\Sigma^{-1}$ (invariant in $t$ by covariance stationarity). At $\ell = 0$, since $𝒫 _ {t-1}[Y _ t] - \mu \in \widetilde{ℳ} _ {t-1} \perp e _ t$, we have $𝔼[(Y _ t - \mu)e _ t^{\prime}] = 𝔼[e _ t e _ t^{\prime}] = \Sigma$, whence $\Theta _ 0 = \Sigma\Sigma^{-1} = 𝑰 _ m$; moreover, Parseval's identity yields $\mathop{\mathrm{var}}\nolimits[Y _ t] = \sum _ {\ell=0}^{\infty} \Theta _ {\ell}\Sigma\Theta _ {\ell}^{\prime} \lt \infty$, implying square-summability $\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}\Vert _ F^2 \le \lambda _ {\min}(\Sigma)^{-1}\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[Y _ t]) \lt \infty$.

**Note.** Section 15.4 Multivariate Wold Decomposition. Source passage: Ch_15/Ch_15.md, lines 86-92; manuscript p. 514.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VectorWoldRepresentation.lean#L187-L325)
