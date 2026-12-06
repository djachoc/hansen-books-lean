[Econometrics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.23 pairs bootstrap for 2SLS)

**Depends on:** Definition (12.12 two-stage least squares estimator)

**Statement.**
The standard bootstrap algorithm for IV, 2SLS, and GMM generates bootstrap samples by sampling the triplets ( $Y _ {1 i}^{\ast}, X _ {i}^{\ast}, Z _ {i}^{\ast}$ ) independently and with replacement from the original sample $\left\lbrace\left(Y _ {1 i}, X _ {i}, Z _ {i}\right): i=\right.$ $1, \ldots, n\rbrace$. Sampling $n$ such observations and stacking into observation matrices $\left(𝒀 _ {1}^{\ast}, 𝑿^{\ast}, 𝒁^{\ast}\right)$, the bootstrap 2SLS estimator is

$$
    \widehat{\beta} _ {2 \mathrm{sls}}^{\ast}=\left(𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1} 𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝒀 _ {1}^{\ast} .
$$

This is repeated $B$ times to create a sample of $B$ bootstrap draws. Given these draws bootstrap statistics can be calculated. This includes the bootstrap estimate of variance, standard errors, and confidence intervals, including percentile, BC percentile, $\mathrm{BC} _ {a}$ and percentile-t.

**Note (addendum).** Mathematical completion: Two formal points govern Lean 4 implementation of the pairs bootstrap: (1) *Singular bootstrap resamples*: Even when the original sample satisfies $𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, a discrete with-replacement resample $(𝒀 _ {1}^{\ast}, 𝑿^{\ast}, 𝒁^{\ast})$ has strictly positive conditional probability $ℙ^{\ast}(\det(𝒁^{\ast\prime}𝒁^{\ast}) = 0 \text{ or } \mathop{\mathrm{rank}}\nolimits(𝒁^{\ast\prime}𝑿^{\ast}) \lt k) \ge n^{-(n-1)} \gt 0$ (e.g., drawing observation ${1}$ all $n$ times when $k \ge 2$). Formally, one defines $\widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ via Moore–Penrose pseudoinverses (`Definition (A.6 Moore-Penrose generalized inverse)`) or sets a measurable fallback on singular draws; because $ℙ^{\ast}(\text{singular}) \xrightarrow{p} 0$ under `Assumption 12.1` (by the bootstrap WLLN in `Theorem 12.8`), asymptotic conditional distributions (`Theorem 12.8`) and bootstrap quantiles are unaffected, whereas exact conditional bootstrap moments $𝔼^{\ast}\Vert\widehat{\beta} _ {2\mathrm{sls}}^{\ast}\Vert^{2}$ are ill-posed (`Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)`). (2) *First-order validity versus second-order Edgeworth refinement*: In overidentified models ($\ell \gt k$), uncentered $\text{percentile-}t$ intervals based on $T^{\ast}$ in `Procedure (12.23 pairs bootstrap for 2SLS)` are first-order asymptotically valid (`Theorem 12.8`, Hahn (1996, Theorem 1)) but *fail* to achieve $O(n^{-1})$ Edgeworth coverage refinements because $𝔼^{\ast}[Z _ {i}^{\ast}e _ {i}^{\ast}] = n^{-1}𝒁^{\prime}\widehat{𝒆} = O _ {p}(n^{-1/2}) \neq 0$, requiring the Hall and Horowitz (1996, Theorem 2) recentering in `Definition (12.23 Hall-Horowitz recentered bootstrap 2SLS estimator)`.

**Note.** Describes i.i.d. resampling with replacement of triplets $(Y _ {1i}^\ast, X _ i^\ast, Z _ i^\ast)$ to form $B$ bootstrap 2SLS draws $\widehat{\beta} _ {2\mathrm{sls}}^\ast$. Section 12.23 Bootstrap for 2SLS. Source passage: Ch_12/Ch_12.md, lines 1362-1368; manuscript p. 360.

**Note (references).** (1) Hahn, Jinyong (1996): “A note on bootstrapping generalized method of moments estimators,” *Econometric Theory*, 12, 187-197. · [DOI 10.1017/s0266466600006496](https://doi.org/10.1017/s0266466600006496) (2) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)
