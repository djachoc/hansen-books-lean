[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.18

**Depends on:** Definition 14.1, Definition 14.6, Definition (14.14 linear projection onto infinite past history), Definition (14.16 deterministic component and non-deterministic process), Theorem 14.17

**Regime.** covariance stationary non-deterministic scalar Y_t (with mu_t = mu)

**Delivers.** constant-mean Wold linear representation Y_t = mu + sum\_{j=0}^infty b_j e\_{t-j} with square-summable weights (14.21)

**Statement.**
**Theorem 14.18** If $Y _ {t}$ is covariance stationary and non-deterministic then $Y _ {t}$ has the linear representation

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} b _ {j} e _ {t-j},
$$

where $b _ {j}$ satisfy (14.21) and $e _ {t}$ are the white noise projection errors (14.18).

**Referenced equations:**

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (14.18)
$$

$$
    \sum _ {j=1}^{\infty} b _ {j}^{2}\lt\infty, \qquad (14.21)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.18): Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$) on $(\Omega, ℱ, ℙ)$. We prove existence, convergence, orthogonality, covariance stationarity of $\mu _ t$, and uniqueness of Wold's Decomposition (Wold (1938), Brockwell and Davis (1991, Theorem 5.7.1)): (1) $L^2$ *convergence of the infinite MA sum*: By `Theorem 14.16` and `Theorem 14.17`, $e _ t = Y _ t - 𝒫 _ {t-1}[Y _ t] \sim \mathrm{WN}(0, \sigma^2)$ and $\sum _ {j=0}^\infty b _ j^2 \lt \infty$ with $b _ 0 = 1$. For $N \gt M \ge 0$, pairwise orthogonality of $(e _ s) _ {s \in ℤ}$ gives $\big\Vert\sum _ {j=M+1}^N b _ j e _ {t-j}\big\Vert _ {L^2}^2 = \sigma^2 \sum _ {j=M+1}^N b _ j^2 \to 0$ as $M, N \to \infty$, so by completeness of $L^2(\Omega, ℱ, ℙ)$ the partial sums $S _ {t,m} := \sum _ {j=0}^{m-1} b _ j e _ {t-j}$ converge in $L^2$ to $U _ t := \sum _ {j=0}^\infty b _ j e _ {t-j} \in L^2$. (2) *Decomposition* $Y _ t = \mu _ t + U _ t$: Rearranging the finite decomposition $Y _ t = 𝒫 _ {t-m}[Y _ t] + S _ {t,m}$ from the completion of `Theorem 14.17` gives $𝒫 _ {t-m}[Y _ t] = Y _ t - S _ {t,m}$; taking $L^2$ limits as $m \to \infty$ shows both that $\mu _ t := \lim _ {m \to \infty} 𝒫 _ {t-m}[Y _ t] = 𝒫 _ {ℳ _ {-\infty}}[Y _ t]$ exists in $L^2$ (`Definition (14.16 deterministic component and non-deterministic process)`) and that $Y _ t = \mu _ t + \sum _ {j=0}^\infty b _ j e _ {t-j}$ in $L^2$ (hence $ℙ$-a.s. for any chosen representative). (3) *Full two-sided orthogonality* $\mathop{\mathrm{cov}}\nolimits(\mu _ t, e _ s) = 0$ *for all* $t, s \in ℤ$: For every $t, s \in ℤ$, choose $m \ge 1$ large enough that $t - m \le s - 1$; because $\mu _ t \in ℳ _ {-\infty} \subseteq ℳ _ {t-m} \subseteq ℳ _ {s-1}$ while $e _ s \perp ℳ _ {s-1}$, we have $𝔼[\mu _ t e _ s] = 0$ for ALL $t, s \in ℤ$ (not only past $s \le t$, also future $s \gt t$!). Furthermore, since $\mu _ t = Y _ t - U _ t$ where $(Y _ t, e _ t)$ has shift-invariant second moments and $U _ t \perp \mu _ s$ for all $t, s \in ℤ$, we obtain $𝔼[\mu _ t] = 𝔼[Y _ t] - 0 = \mu$ and $\mathop{\mathrm{cov}}\nolimits(\mu _ t, \mu _ {t-k}) = \gamma _ Y(k) - \sigma^2 \sum _ {j=0}^\infty b _ {j+\vert k\vert}b _ j$ independent of $t$, so $(\mu _ t) _ {t \in ℤ}$ is covariance stationary with $𝒫 _ {t-1}[\mu _ t] = \mu _ t$ (since $\mu _ t \in ℳ _ {-\infty} \subseteq ℳ _ {t-1}$). (4) *Uniqueness*: If $Y _ t = \widetilde{\mu} _ t + \sum _ {j=0}^\infty \widetilde{b} _ j \widetilde{e} _ {t-j}$ is any decomposition with $\widetilde{e} _ t \sim \mathrm{WN}(0, \widetilde{\sigma}^2)$, $\widetilde{b} _ 0 = 1$, $\sum _ {j=0}^\infty \widetilde{b} _ j^2 \lt \infty$, $\widetilde{\mu} _ t \in ℳ _ {-\infty}$, $\widetilde{e} _ t \in ℳ _ t$, and $\widetilde{\mu} _ t \perp \widetilde{e} _ s$ for all $t, s$ (with $\overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1, \widetilde{\mu} _ s : s \le t\rbrace \cup \lbrace\widetilde{e} _ s : s \le t\rbrace) = ℳ _ t$), then $\widetilde{e} _ t \perp ℳ _ {t-1}$ forces $𝒫 _ {t-1}[Y _ t] = Y _ t - \widetilde{e} _ t$, so $\widetilde{e} _ t = e _ t$ $ℙ$-a.s., $\widetilde{\sigma}^2 = \sigma^2$, and if $\sigma^2 \gt 0$, $\widetilde{b} _ j = 𝔼[Y _ t e _ {t-j}]/\sigma^2 = b _ j$ and $\widetilde{\mu} _ t = Y _ t - \sum _ {j=0}^\infty b _ j e _ {t-j} = \mu _ t$ $ℙ$-a.s.

**Note.** Immediate specialization of Theorem 14.17 when the deterministic component satisfies mu_t = mu (with b_0 = 1 when sigma^2 > 0). Section 14.16 The Wold Decomposition. Source passage: Ch_14/Ch_14.md, lines 641-647; manuscript p. 462.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Wold, Herman (1938): *A Study in the Analysis of Stationary Time Series*, Almqvist & Wiksell. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Wold.lean#L62-L109)
