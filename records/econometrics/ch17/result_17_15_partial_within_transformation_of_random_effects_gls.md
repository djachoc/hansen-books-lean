[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.15 partial within transformation of random effects GLS)

**Depends on:** Definition (17.6 random effects error covariance and equi-correlation model), Definition (17.6 random effects GLS estimator and cluster-robust variance estimator), Definition (17.8 within transformation and demeaning operators)

**Regime.** deterministic matrix algebra for the one-way random effects covariance matrix Omega_i = I_i + 1_i 1_i' sigma_u^2 / sigma_varepsilon^2

**Delivers.** orthogonal projection decomposition Omega_i^{-1/2} = M_i + rho_i P_i and partial within transformation representation of random effects GLS

**Statement.**
The random effects estimator can be written as

$$
    \widehat{\beta} _ {\mathrm{re}}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝒀 _ {i}\right)=\left(\sum _ {i=1}^{N} \mkern0mu \widetilde{𝑿} _ {i}^{\prime} \widetilde{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \widetilde{𝑿} _ {i}^{\prime} \widetilde{𝒀} _ {i}\right) \qquad (17.45)
$$

where $\widetilde{𝑿} _ {i}=\Omega _ {i}^{-1 / 2} 𝑿 _ {i}$ and $\widetilde{𝒀} _ {i}=\Omega _ {i}^{-1 / 2} 𝒀 _ {i}$. It is instructive to study these transformations.

Therefore the transformation used by the GLS estimator is

$$
    \tilde{𝒀} _ {i}=\left(𝑰 _ {i}-\left(1-\rho _ {i}\right) 𝑷 _ {i}\right) 𝒀 _ {i}=𝒀 _ {i}-\left(1-\rho _ {i}\right) 𝟏 _ {i} \bar{Y} _ {i}
$$

which is a partial within transformation.

**Proof.**
Define $𝑷 _ {i}=𝟏 _ {i}\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime}$ so that $𝑴 _ {i}=𝑰 _ {i}-𝑷 _ {i}$. Thus while $𝑴 _ {i}$ is the within operator, $𝑷 _ {i}$ can be called the individual-mean operator since $𝑷 _ {i} 𝒀 _ {i}=𝟏 _ {i} \bar{Y} _ {i}$. We can write

$$
    \Omega _ {i}=𝑰 _ {i}+𝟏 _ {i} 𝟏 _ {i}^{\prime} \sigma _ {u}^{2} / \sigma _ {\varepsilon}^{2}=𝑰 _ {i}+\frac{T _ {i} \sigma _ {u}^{2}}{\sigma _ {\varepsilon}^{2}} 𝑷 _ {i}=𝑴 _ {i}+\rho _ {i}^{-2} 𝑷 _ {i}
$$

where

$$
    \rho _ {i}=\frac{\sigma _ {\varepsilon}}{\sqrt{\sigma _ {\varepsilon}^{2}+T _ {i} \sigma _ {u}^{2}}} . \qquad (17.46)
$$

Since the matrices $𝑴 _ {i}$ and $𝑷 _ {i}$ are idempotent and orthogonal we find that $\Omega _ {i}^{-1}=𝑴 _ {i}+\rho _ {i}^{2} 𝑷 _ {i}$ and

$$
    \Omega _ {i}^{-1 / 2}=𝑴 _ {i}+\rho _ {i} 𝑷 _ {i}=𝑰 _ {i}-\left(1-\rho _ {i}\right) 𝑷 _ {i} . \qquad (17.47)
$$

**Note (addendum).** Mathematical completion (complete spectral verification of $\boldsymbol{\Omega} _ {i}^{-1}$, $\boldsymbol{\Omega} _ {i}^{-1/2}$, and (17.45)): Assume $T _ {i} \ge 1$, $\sigma _ {\varepsilon}^{2} \gt 0$, and $\sigma _ {u}^{2} \ge 0$, so $\rho _ {i} = \sigma _ {\varepsilon}/\sqrt{\sigma _ {\varepsilon}^{2} + T _ {i}\sigma _ {u}^{2}} \in (0, 1]$ ((17.46)) and $\rho _ {i}^{-2} = 1 + T _ {i}\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2} \ge 1$ are well-defined (Baltagi (2023, Definition (Eq. 10))). Since $𝑷 _ {i} = T _ {i}^{-1}𝟏 _ {i}𝟏 _ {i}^{\prime}$ and $𝑴 _ {i} = 𝑰 _ {i} - 𝑷 _ {i}$ satisfy $𝑴 _ {i}^{\prime} = 𝑴 _ {i}$, $𝑷 _ {i}^{\prime} = 𝑷 _ {i}$, $𝑴 _ {i}^{2} = 𝑴 _ {i}$, $𝑷 _ {i}^{2} = 𝑷 _ {i}$, $𝑴 _ {i}𝑷 _ {i} = 𝑷 _ {i}𝑴 _ {i} = 𝟎$, and $𝑴 _ {i} + 𝑷 _ {i} = 𝑰 _ {i}$, writing $\boldsymbol{\Omega} _ {i} = 𝑰 _ {i} + \frac{T _ {i}\sigma _ {u}^{2}}{\sigma _ {\varepsilon}^{2}}𝑷 _ {i} = (𝑴 _ {i} + 𝑷 _ {i}) + (\rho _ {i}^{-2} - 1)𝑷 _ {i} = 𝑴 _ {i} + \rho _ {i}^{-2}𝑷 _ {i}$ expresses $\boldsymbol{\Omega} _ {i}$ as its exact spectral decomposition with eigenvalues ${1}$ (on $\mathop{\mathrm{col}}\nolimits(𝑴 _ {i})$, multiplicity $T _ {i} - 1$) and $\rho _ {i}^{-2} \gt 0$ (on $\mathop{\mathrm{col}}\nolimits(𝑷 _ {i})$, multiplicity ${1}$), giving $\det(\boldsymbol{\Omega} _ {i}) = \rho _ {i}^{-2} \gt 0$. For any $c, d \in ℝ$, $(𝑴 _ {i} + c𝑷 _ {i})(𝑴 _ {i} + d𝑷 _ {i}) = 𝑴 _ {i}^{2} + d𝑴 _ {i}𝑷 _ {i} + c𝑷 _ {i}𝑴 _ {i} + c d𝑷 _ {i}^{2} = 𝑴 _ {i} + c d𝑷 _ {i}$ immediately verifies both $(𝑴 _ {i} + \rho _ {i}^{-2}𝑷 _ {i})(𝑴 _ {i} + \rho _ {i}^{2}𝑷 _ {i}) = 𝑴 _ {i} + 𝑷 _ {i} = 𝑰 _ {i}$ (so $\boldsymbol{\Omega} _ {i}^{-1} = 𝑴 _ {i} + \rho _ {i}^{2}𝑷 _ {i}$) and $(𝑴 _ {i} + \rho _ {i}𝑷 _ {i})^{2} = 𝑴 _ {i} + \rho _ {i}^{2}𝑷 _ {i} = \boldsymbol{\Omega} _ {i}^{-1}$; since $𝑴 _ {i} + \rho _ {i}𝑷 _ {i}$ is symmetric with strictly positive eigenvalues ${1}$ and $\rho _ {i} \gt 0$, it is the *unique* symmetric positive definite square root $\boldsymbol{\Omega} _ {i}^{-1/2} = 𝑴 _ {i} + \rho _ {i}𝑷 _ {i} = 𝑰 _ {i} - \lambda _ {i}𝑷 _ {i}$ where $\lambda _ {i} := 1 - \rho _ {i} \in [0, 1)$ is the quasi-demeaning weight (Horn and Johnson (2012, Theorem 7.2.6)). Finally, $\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝑿} _ {i} = 𝑿 _ {i}^{\prime}(\boldsymbol{\Omega} _ {i}^{-1/2})^{\prime}\boldsymbol{\Omega} _ {i}^{-1/2}𝑿 _ {i} = 𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} = \dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} + T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime}$ and $\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝒀} _ {i} = 𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝒀 _ {i}$ establish (17.45) whenever $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$.

**Note.** Derived in the intervening paragraph from the idempotency and orthogonality of $𝑴 _ i$ and $𝑷 _ i$. Section 17.15 Feasible GLS. Source passage: Ch_17/Ch_17.md, lines 834-840, 860-866; proof lines 842-858; manuscript p. 619.

**Note (references).** (1) Baltagi, B. H. (2023). "The two-way Mundlak estimator." Econometric Reviews, 42(2), 240–246. · [DOI 10.1080/07474938.2023.2178139](https://doi.org/10.1080/07474938.2023.2178139) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Within.lean#L134-L172). Also: [`result_17_15_partial_within_transformation_random_gls`](../../../lean/Hansen_METRICS/Ch17/Within.lean#L174-L222)
