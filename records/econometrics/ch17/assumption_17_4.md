[Econometrics: records](../README.md) / [`ch17`](README.md)

### Assumption 17.4

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.28 fixed effects 2SLS model and estimator)

**Regime.** balanced panel with T >= 2; i.i.d. (varepsilon_i, X_i, Z_i); strict instrument exogeneity E[Z\_{is} varepsilon\_{it}] = 0; Q\_{ZZ} > 0 and rank(Q\_{ZX}) = k; finite fourth moments of varepsilon\_{it}, Z\_{it} and finite second moment of X\_{it}

**Statement.**
**Assumption 17.4**

1. $Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}$ for $i=1, \ldots, N$ and $t=1, \ldots, T$ with $T \geq 2$.
2. The variables $\left(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i}, 𝒁 _ {i}\right), i=1, \ldots, N$, are independent and identically distributed.
3. $𝔼\left[Z _ {i s} \varepsilon _ {i t}\right]=0$ for all $s=1, \ldots, T$.
4. $𝑸 _ {Z Z}=𝔼\left[\dot{𝒁} _ {i}^{\prime} \dot{𝒁} _ {i}\right]\gt0$.
5. $\mathop{\mathrm{rank}}\nolimits\left(𝑸 _ {Z X}\right)=k$ where $𝑸 _ {Z X}=𝔼\left[\dot{𝒁} _ {i}^{\prime} \dot{𝑿} _ {i}\right]$.
6. $𝔼\left[\varepsilon _ {i t}^{4}\right]\lt\infty$.
7. $𝔼\left\Vert X _ {i t}\right\Vert^{2}\lt\infty$.
8. $𝔼\left\Vert Z _ {i t}\right\Vert^{4}\lt\infty$.

**Note (addendum).** Mathematical completion: (1) *Reading part 3*: Part 3 ($𝔼[Z _ {is}\varepsilon _ {it}] = 0$ for all $s = 1, \dots, T$) holds across *all* pairs $(s, t) \in \lbrace1, \dots, T\rbrace^{2}$ (as required for $𝔼[\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] = \sum _ {t=1}^{T}𝔼[Z _ {it}\varepsilon _ {it}] - T^{-1}\sum _ {t=1}^{T}\sum _ {s=1}^{T}𝔼[Z _ {is}\varepsilon _ {it}] = 𝟎$), while leaving *both* $𝔼[Z _ {i s}u _ {i}]$ and $𝔼[X _ {i s}u _ {i}]$ completely unrestricted ($u _ {i}$ needs no moment or independence condition at all). (2) *Sharpness of part 7 (*$𝔼\Vert X _ {it}\Vert^{2} \lt \infty$): Notice why `Assumption 17.4` requires fourth moments on $\varepsilon _ {it}$ and $Z _ {i t}$ (parts 6 and 8) but only **second moments** $𝔼\Vert X _ {it}\Vert^{2} \lt \infty$ on $X _ {i t}$ (part 7, compare `Theorem 12.2`): $X _ {i t}$ enters `Theorem 17.4` only through the first-moment WLLN $N^{-1}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i} \xrightarrow{p} 𝑸 _ {ZX}$ (for which Cauchy–Schwarz $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}} \le (𝔼\Vert\dot{𝒁} _ {i}\Vert _ {\mathrm{F}}^{2})^{1/2}(𝔼\Vert\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2})^{1/2} \le (𝔼\Vert 𝒁 _ {i}\Vert _ {\mathrm{F}}^{2})^{1/2}(𝔼\Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}^{2})^{1/2} \lt \infty$ suffices!) and, remarkably, *even consistency of the cluster-robust covariance estimator* (`Definition (17.30 cluster-robust covariance estimator for fixed effects 2SLS)`) requires only $𝔼\Vert X _ {it}\Vert^{2} \lt \infty$ together with $𝔼\Vert Z _ {it}\Vert^{4} \lt \infty$, as proved below!

**Note.** Section 17.30 Asymptotic Distribution of Fixed Effects 2SLS Estimator. Source passage: Ch_17/Ch_17.md, lines 1502-1511; manuscript p. 633.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L261-L277)
