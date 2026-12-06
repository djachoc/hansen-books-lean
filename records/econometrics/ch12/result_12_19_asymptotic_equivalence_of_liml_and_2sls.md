[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.19 asymptotic equivalence of LIML and 2SLS)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Result (12.13 k-class representation of the LIML estimator), Assumption 12.2, Theorem 12.2

**Regime.** i.i.d. strong-instrument asymptotics; same regularity conditions as 2SLS; inherited: Assumption 12.2

**Delivers.** n * mu_hat = O_p(1) and sqrt(n)(beta_hat_liml - beta) = sqrt(n)(beta_hat_2sls - beta) + o_p(1)

**Statement.**
In this section we show that the LIML estimator is asymptotically equivalent to the 2SLS estimator. We recommend, however, a different covariance matrix estimator based on the IV representation.

**Referenced equations:**

$$
    \begin{aligned}
    \vec{Y} & =\left[\begin{array}{cc}
    \lambda _ {1}^{\prime} & \lambda _ {2} \cr
    \Gamma _ {12}^{\prime} & \Gamma _ {22}^{\prime}
    \end{array}\right]\binom{Z _ {1}}{Z _ {2}}+u \cr
    & =\Pi _ {1}^{\prime} Z _ {1}+\Pi _ {2}^{\prime} Z _ {2}+u \qquad (12.33)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \lambda _ {2}=\Gamma _ {22} \beta _ {2}  \qquad (12.15)\cr
    & u _ {1}=u _ {2}^{\prime} \beta _ {2}+e .
    \end{aligned}
$$

**Proof.**
We start by deriving the asymptotic distribution. Recall that the LIML estimator has several representations including

$$
    \widehat{\beta} _ {\mathrm{liml}}=\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿\right)^{-1}\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1}\right)
$$

where

$$
    \widehat{\kappa}=\min _ {\gamma} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma}
$$

and $\gamma=\left(1,-\beta _ {2}^{\prime}\right)^{\prime}$. For the distribution theory it is useful to rewrite the slope coefficient as

$$
    \widehat{\beta} _ {\mathrm{liml}}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-\widehat{\mu} 𝑿^{\prime} 𝑴 _ {𝒁} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝒀 _ {1}-\widehat{\mu} 𝑿^{\prime} 𝑴 _ {𝒁} 𝒀 _ {1}\right)
$$

where

$$
    \widehat{\mu}=\widehat{\kappa}-1=\min _ {\gamma} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\left(𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)^{-1} 𝒁 _ {2}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} .
$$

This second equality holds because the span of $𝒁=\left[𝒁 _ {1}, 𝒁 _ {2}\right]$ equals the span of $\left[𝒁 _ {1}, 𝑴 _ {1} 𝒁 _ {2}\right]$. This implies

$$
    𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}=𝒁 _ {1}\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}+𝑴 _ {1} 𝒁 _ {2}\left(𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)^{-1} 𝒁 _ {2}^{\prime} 𝑴 _ {1} .
$$

We now show that $n \widehat{\mu}=O _ {p}(1)$. The reduced form (12.33) implies that

$$
    𝒀=𝒁 _ {1} \Pi _ {1}+𝒁 _ {2} \Pi _ {2}+𝒆 .
$$

It will be important to note that

$$
    \Pi _ {2}=\left[\lambda _ {2}, \Gamma _ {22}\right]=\left[\Gamma _ {22} \beta _ {2}, \Gamma _ {22}\right]
$$

using (12.15). It follows that $\Pi _ {2} \gamma=0$. Note $𝑼 \gamma=𝒆$. Then $𝑴 _ {𝒁} 𝒀 \gamma=𝑴 _ {𝒁} 𝒆$ and $𝑴 _ {1} 𝒀 \gamma=𝑴 _ {1} 𝒆$. Hence

$$
    \begin{aligned}
    n \widehat{\mu} & =\min _ {\gamma} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\left(𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)^{-1} 𝒁 _ {2}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \frac{1}{n} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \cr
    & \leq \frac{\left(\frac{1}{\sqrt{n}} 𝒆^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)\left(\frac{1}{n} 𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒆\right)}{\frac{1}{n} 𝒆^{\prime} 𝑴 _ {𝒁} 𝒆} \cr
    & =O _ {p}(1) .
    \end{aligned}
$$

It follows that

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{liml}}-\beta\right) & =\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-\widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝑿\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒆-\sqrt{n} \widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝒆\right) \cr
    & =\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-o _ {p}(1)\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒆-o _ {p}(1)\right) \cr
    & =\sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}-\beta\right)+o _ {p}(1)
    \end{aligned}
$$

which means that LIML and 2SLS have the same asymptotic distribution. This holds under the same assumptions as for 2SLS.

**Note (printed slip).** In the proof, the matrix reduced-form display prints $𝒀 = 𝒁 _ 1 \Pi _ 1 + 𝒁 _ 2 \Pi _ 2 + 𝒆$, writing the structural error $𝒆$ in place of the reduced-form error matrix $𝑼$ (and omitting the arrow on $\overrightarrow{𝒀}$, as used two sentences later in $𝑼\gamma = 𝒆$).

**Note (addendum).** Mathematical completion: Under `Assumption 12.2` (with *no* normality assumption required on the errors $(e, u _ {2})$!), every step of the asymptotic equivalence $\sqrt{n}(\widehat{\beta} _ {\mathrm{liml}} - \widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{p} 0$ admits a complete `Mathlib` proof: (1) *Orthogonal projection decomposition and* $\widehat{\mu} \ge 0$: On the w.p.a.-1 event $𝒁^{\prime}𝒁 \gt 0$, Schur-complement inversion (`Result (A.6 partitioned matrix inverse)`) implies $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$, $𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2} \gt 0$, and $𝑴 _ {1} - 𝑴 _ {𝒁} = 𝑷 _ {𝒁} - 𝑷 _ {1} = 𝑴 _ {1}𝒁 _ {2}(𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2})^{-1}𝒁 _ {2}^{\prime}𝑴 _ {1} \ge 0$, confirming the exact Rayleigh-quotient formula for $\widehat{\mu} = \widehat{\kappa} - 1 \ge 0$. (2) *Proof that* $n\widehat{\mu} = O _ {p}(1)$: Evaluating the Rayleigh quotient at the true vector $\gamma _ {0} := (1, -\beta _ {2}^{\prime})^{\prime} \neq 0$ (where $\overrightarrow{𝒀}\gamma _ {0} = 𝒀 _ {1} - 𝒀 _ {2}\beta _ {2} = 𝒁 _ {1}\beta _ {1} + 𝒆$, so $𝑴 _ {1}\overrightarrow{𝒀}\gamma _ {0} = 𝑴 _ {1}𝒆$ and $𝑴 _ {𝒁}\overrightarrow{𝒀}\gamma _ {0} = 𝑴 _ {𝒁}𝒆$) bounds $0 \le n\widehat{\mu} \le \frac{(n^{-1/2}𝒆^{\prime}𝑴 _ {1}𝒁 _ {2})(n^{-1}𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2})^{-1}(n^{-1/2}𝒁 _ {2}^{\prime}𝑴 _ {1}𝒆)}{n^{-1}𝒆^{\prime}𝑴 _ {𝒁}𝒆}$. Here $n^{-1}𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2} = \widehat{𝑸} _ {Z _ {2}Z _ {2}} - \widehat{𝑸} _ {Z _ {2}Z _ {1}}\widehat{𝑸} _ {Z _ {1}Z _ {1}}^{-1}\widehat{𝑸} _ {Z _ {1}Z _ {2}} \xrightarrow{p} 𝑸 _ {\widetilde{Z} _ {2}\widetilde{Z} _ {2}} \gt 0$ (`Theorem 6.1`, `Theorem 6.6`), $n^{-1/2}𝒁 _ {2}^{\prime}𝑴 _ {1}𝒆 = n^{-1/2}𝒁 _ {2}^{\prime}𝒆 - \widehat{𝑸} _ {Z _ {2}Z _ {1}}\widehat{𝑸} _ {Z _ {1}Z _ {1}}^{-1}(n^{-1/2}𝒁 _ {1}^{\prime}𝒆) = O _ {p}(1)$ by the CLT (`Theorem 6.3`), and $n^{-1}𝒆^{\prime}𝑴 _ {𝒁}𝒆 = n^{-1}𝒆^{\prime}𝒆 - (n^{-1}𝒆^{\prime}𝒁)\widehat{𝑸} _ {ZZ}^{-1}(n^{-1}𝒁^{\prime}𝒆) \xrightarrow{p} 𝔼[e^{2}] - 0 = \sigma _ {e}^{2} \gt 0$, where strict positivity $\sigma _ {e}^{2} \gt 0$ is guaranteed by part 4 of `Assumption 12.2` ($\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0 \implies ℙ(e \neq 0) \gt 0 \implies 𝔼[e^{2}] \gt 0$)! Hence $n\widehat{\mu} = O _ {p}(1)$, so $\widehat{\mu} = O _ {p}(n^{-1}) = o _ {p}(1)$ and $\sqrt{n}\widehat{\mu} = O _ {p}(n^{-1/2}) = o _ {p}(1)$ (indeed, under conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma _ {e}^{2}$, $n\widehat{\mu} \xrightarrow{d} \chi^{2} _ {\ell _ {2} - k _ {2}}$, the Anderson and Rubin (1950, Theorem 4) likelihood-ratio overidentification limit). (3) *k-class expansion and w.p.a.-1 existence*: By WLLN (`Theorem 6.1`), $n^{-1}𝑿^{\prime}𝑴 _ {𝒁}𝑿 = n^{-1}𝑿^{\prime}𝑿 - \widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX} \xrightarrow{p} 𝔼[XX^{\prime}] - 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} = O _ {p}(1)$ and $n^{-1}𝑿^{\prime}𝑴 _ {𝒁}𝒆 = n^{-1}𝑿^{\prime}𝒆 - \widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}(n^{-1}𝒁^{\prime}𝒆) \xrightarrow{p} 𝔼[Xe] = O _ {p}(1)$. Thus $n^{-1}𝑿^{\prime}(𝑷 _ {𝒁} - \widehat{\mu}𝑴 _ {𝒁})𝑿 = \widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX} - O _ {p}(n^{-1}) \xrightarrow{p} 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} \gt 0$ (ensuring w.p.a.-1 invertibility of the LIML denominator in (12.37) whenever $\Sigma _ {22} \gt 0$ or directly from $n^{-1}𝑿^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝑿 \gt 0$ w.p.a. 1!) and $\sqrt{n}\widehat{\mu}(n^{-1}𝑿^{\prime}𝑴 _ {𝒁}𝒆) = O _ {p}(n^{-1/2}) = o _ {p}(1)$. More generally, *every* k-class estimator with $\sqrt{n}(\kappa _ {n} - 1) \xrightarrow{p} 0$ (including Fuller's estimator in `Definition (12.22 Fuller modified LIML estimator)` with $K = \widehat{\kappa} - C/(n - k){}$) satisfies $\sqrt{n}(\widehat{\beta} _ {\kappa _ {n}} - \widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{p} 0$ and $\sqrt{n}(\widehat{\beta} _ {\kappa _ {n}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$.

**Note.** The derivation bounding $n\widehat{\mu} = n(\widehat{\kappa} - 1) = O _ p(1)$ and expanding $\sqrt{n}(\widehat{\beta} _ {\mathrm{liml}} - \beta)$ immediately follows the opening statement in Section 12.19. Section 12.19 LIML Asymptotic Distribution. Source passage: Ch_12/Ch_12.md, lines 1187-1187; proof lines 1189-1251; manuscript p. 356.

**Note (references).** (1) Anderson, Theodore W. and Herman Rubin (1950): “The asymptotic properties of estimates of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 21, 570-582. · [DOI 10.1214/aoms/1177729752](https://doi.org/10.1214/aoms/1177729752)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LIMLReadout.lean#L249-L304). Also: [`result_12_19_asymptotic_equivalence_liml_2sls_kclass_normal`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5382-L5437), [`result_12_19_asymptotic_equivalence_liml_2sls_normal`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5439-L5491), [`result_12_19_asymptotic_equivalence_liml_2sls`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L4747-L5380)
