[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.6 random effects estimates of firm investment equation)

**Depends on:** Example (17.4 pooled regression of firm investment equation), Assumption 17.1, Definition (17.6 random effects GLS estimator and cluster-robust variance estimator)

**Statement.**
To illustrate, in the second column of Table 17.2 we present the random effect regression estimates of the investment model (17.3) with cluster-robust standard errors (17.14). The point estimates are reasonably different from the pooled regression estimator. The coefficient on debt switches from positive to negative (the latter consistent with theories of liquidity constraints) and the coefficient on cash flow increases significantly in magnitude. These changes appear to be greater in magnitude than would be expected if Assumption 17.1 were correct. In the next section we consider a less restrictive specification.

**Referenced equations:**

$$
    I _ {i t}=\beta _ {1} Q _ {i t-1}+\beta _ {2} D _ {i t-1}+\beta _ {3} C F _ {i t-1}+\beta _ {4} T _ {i}+e _ {i t} \qquad (17.3)
$$

$$
    \widehat{𝑽} _ {\text {gls }}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} \widehat{𝒆} _ {i} \widehat{𝒆} _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1} \qquad (17.14)
$$

**Note (addendum).** Mathematical completion: Under `Assumption 17.1`, both $\widehat{\beta} _ {\mathrm{pool}}$ and feasible random effects $\widehat{\beta} _ {\mathrm{re}}$ are $\sqrt{N}$-consistent for the *same* parameter vector $\beta$, so $\widehat{\beta} _ {\mathrm{pool}} - \widehat{\beta} _ {\mathrm{re}} = O _ {p}(N^{-1/2})$; by contrast, on $N = 1962$ firms the debt coefficient shifts by ${0.0096} - (-0.0092) = 0.0188$ (nearly five cluster-robust standard errors), indicating violation of (17.8) $𝔼[u _ {i} \mid 𝑿 _ {i}] = 0$. When $\mathop{\mathrm{cov}}\nolimits(\bar{X} _ {i}, u _ {i}) \ne 𝟎$, random effects weights the biased between variation by $\widehat{\rho} _ {i}^{2} = \widehat{\sigma} _ {\varepsilon}^{2}/(\widehat{\sigma} _ {\varepsilon}^{2} + T _ {i}\widehat{\sigma} _ {u}^{2}) \lt 1$ relative to within variation (Mundlak (1978, Result (Eqs. 3.5-3.7))), pulling $\widehat{\beta} _ {\mathrm{re}}$ partway from $\widehat{\beta} _ {\mathrm{pool}}$ toward $\widehat{\beta} _ {\mathrm{fe}}$ (`-0.0139`) while remaining inconsistent for fixed $T _ {i}$.

**Note.** Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 326-326; manuscript p. 607.

**Note (references).** (1) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646)
