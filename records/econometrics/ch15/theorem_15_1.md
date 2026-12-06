[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.1

**Depends on:** Definition (15.3 multivariate linear projection and innovations)

**Regime.** covariance stationary m-vector time series Y_t (and strictly stationary for the final claim)

**Delivers.** linear projection decomposition Y_t = P\_{t-1}[Y_t] + e_t with mean-zero serially uncorrelated innovations of finite covariance Sigma, and strict stationarity of e_t when Y_t is strictly stationary

**Statement.**
**Theorem 15.1** If $Y _ {t}$ is covariance stationary it has the projection equation

$$
    Y _ {t}=𝒫 _ {t-1}\left[Y _ {t}\right]+e _ {t} .
$$

The innovations $e _ {t}$ satisfy $𝔼\left[e _ {t}\right]=0, 𝔼\left[e _ {t-\ell} e _ {t}^{\prime}\right]=0$ for ${\ell \geq 1}$, and $\Sigma=𝔼\left[e e^{\prime}\right]\lt\infty$. If $Y _ {t}$ is strictly stationary then $e _ {t}$ is strictly stationary.

**Referenced equations:**

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (15.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.1): Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary in $ℝ^m$ (`Definition 14.1` applied componentwise and pairwise: $𝔼\Vert Y _ t\Vert^2 \lt \infty$, $𝔼[Y _ t] = \mu$, and $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k}) = \boldsymbol{\Gamma} _ k$ independent of $t$). Let $ℳ _ {t-1} = \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ {j,t-k} : 1 \le j \le m,\thinspace k \ge 1\rbrace)$ and define $𝒫 _ {t-1}[Y _ t]$ coordinatewise by Hilbert-space orthogonal projection (`Definition (15.3 multivariate linear projection and innovations)`, Brockwell and Davis (1991, Theorem 2.3.1)), with $e _ t = Y _ t - 𝒫 _ {t-1}[Y _ t]$. (1) *Zero mean and serial uncorrelatedness*: For every $i \in \lbrace1, \dots, m\rbrace$, $e _ {it} \perp ℳ _ {t-1}$ in $L^2$. Since $1 \in ℳ _ {t-1}$, $𝔼[e _ {it}] = \langle e _ {it}, 1 \rangle = 0$, so $𝔼[e _ t] = 0$. For any integer ${\ell \ge 1}$ and $j \in \lbrace1, \dots, m\rbrace$, we have $Y _ {j,t-\ell} \in ℳ _ {t-1}$ and $ℳ _ {t-\ell-1} \subseteq ℳ _ {t-1}$, whence $e _ {j,t-\ell} = Y _ {j,t-\ell} - 𝒫 _ {ℳ _ {t-\ell-1}}(Y _ {j,t-\ell}) \in ℳ _ {t-1}$; orthogonality $e _ {it} \perp ℳ _ {t-1}$ yields $𝔼[e _ {j,t-\ell}e _ {it}] = 0$ for all $i, j$, i.e., $𝔼[e _ {t-\ell}e _ t^{\prime}] = 𝟎 _ {m \times m}$. (2) *Time-invariant finite covariance*: Let $ℳ _ {t-1}^{(p)} := \mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {j,t-k} : 1 \le j \le m,\thinspace 1 \le k \le p\rbrace$. Because $\bigcup _ {p=1}^{\infty} ℳ _ {t-1}^{(p)}$ is dense in $ℳ _ {t-1}$, the finite-lag projection errors $e _ t^{(p)} := Y _ t - 𝒫 _ {ℳ _ {t-1}^{(p)}}[Y _ t]$ satisfy $\Vert e _ t^{(p)} - e _ t\Vert _ {L^2} \to 0$ as $p \to \infty$. By covariance stationarity, the Gram and cross-moment matrices of $(1, Y _ {t-1}^{\prime}, \dots, Y _ {t-p}^{\prime})^{\prime}$ and $Y _ t$ do not depend on $t$, so choosing the Moore-Penrose minimum-norm projection weights independent of $t$ makes $\Sigma^{(p)} = 𝔼[e _ t^{(p)}e _ t^{(p)\prime}]$ independent of $t$; passing to the $L^2$ limit gives $\Sigma = \lim _ {p \to \infty} \Sigma^{(p)} = 𝔼[e _ t e _ t^{\prime}]$ independent of $t$. Moreover, for any $v \in ℝ^m$, Pythagoras's theorem on $v^{\prime}Y _ t = 𝒫 _ {ℳ _ {t-1}}(v^{\prime}Y _ t) + v^{\prime}e _ t$ gives $0 \le v^{\prime}\Sigma v = 𝔼[(v^{\prime}e _ t)^2] \le 𝔼[(v^{\prime}(Y _ t - \mu))^2] = v^{\prime}\mathop{\mathrm{var}}\nolimits[Y _ t]v \lt \infty$, so $𝟎 \le \Sigma \le \mathop{\mathrm{var}}\nolimits[Y _ t]$ in Loewner order and $\mathop{\mathrm{tr}}\nolimits(\Sigma) \le 𝔼\Vert Y _ t - \mu\Vert^2 \lt \infty$. (3) *Strict stationarity*: Suppose $Y _ t$ is strictly stationary in addition to $𝔼\Vert Y _ t\Vert^2 \lt \infty$ (strict stationarity alone without finite second moments does not define $𝒫 _ {t-1}[Y _ t]$, e.g., i.i.d. Cauchy $Y _ t$). With the time-invariant measurable linear maps $f _ p$ defining $e _ t^{(p)} = f _ p(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$, by Pythagoras $\Vert e _ t^{(p)} - e _ t\Vert _ {L^2}^2 = \mathop{\mathrm{tr}}\nolimits\Sigma^{(p)} - \mathop{\mathrm{tr}}\nolimits\Sigma$ does not depend on $t$, so choosing a deterministic subsequence $p _ k \uparrow \infty$ with $\sum _ k(\mathop{\mathrm{tr}}\nolimits\Sigma^{(p _ k)} - \mathop{\mathrm{tr}}\nolimits\Sigma) \lt \infty$ (possible since the terms tend to ${0}$), Chebyshev and Borel-Cantelli give $e _ t^{(p _ k)} \to e _ t$ $ℙ$-a.s. at every $t$ with the same maps, so $e _ t = \limsup _ {k \to \infty} f _ {p _ k}(Y _ t, \dots, Y _ {t-p _ k})$ $ℙ$-a.s. for every $t \in ℤ$ via a single Borel-measurable map on $(ℝ^m)^{ℕ _ 0}$, whence $(e _ t) _ {t \in ℤ}$ is strictly stationary by `Theorem 14.2`.

**Note.** Section 15.3 Linear Projection. Source passage: Ch_15/Ch_15.md, lines 70-76; manuscript p. 513.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VectorInnovations.lean#L193-L224)
