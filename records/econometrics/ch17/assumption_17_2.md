[Econometrics: records](../README.md) / [`ch17`](README.md)

### Assumption 17.2

**Depends on:** Definition (17.7 fixed effect model), Definition 17.1, Definition (17.8 within transformation and demeaning operators)

**Regime.** balanced panel with T >= 2 fixed; i.i.d. individuals; strict exogeneity E[X\_{is} varepsilon\_{it}] = 0; positive definite E[\dot{X}\_i' \dot{X}\_i]; finite fourth moments of varepsilon\_{it} and X\_{it}

**Statement.**
**Assumption 17.2**

1. $Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}$ for $i=1, \ldots, N$ and $t=1, \ldots, T$ with $T \geq 2$.
2. The variables $\left(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i}\right), i=1, \ldots, N$, are independent and identically distributed.
3. $𝔼\left[X _ {i s} \varepsilon _ {i t}\right]=0$ for all $s=1, \ldots, T$.
4. $𝑸 _ {T}=𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]\gt0$.
5. $𝔼\left[\varepsilon _ {i t}^{4}\right]\lt\infty$.
6. $𝔼\left\Vert X _ {i t}\right\Vert^{4}\lt\infty$.

**Note (addendum).** Mathematical completion: Two structural features of `Assumption 17.2` are essential for Lean 4 formalization: (1) *Complete absence of assumptions on* $u _ {i}$: part 2 requires i.i.d. $(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i})$ across $i = 1, \dots, N$ without requiring $u _ {i}$ to be i.i.d., independent across $i$, or even integrable, because $𝑴 _ {i}𝟏 _ {i}u _ {i} = 𝟎$ eliminates $u _ {i}$ algebraically from $\dot{𝒀} _ {i} = \dot{𝑿} _ {i}\beta + \dot{\boldsymbol{\varepsilon}} _ {i}$ before probability limits are taken! (2) *Moment bounds via Minkowski and Cauchy–Schwarz*: Under parts 5–6 ($𝔼[\varepsilon _ {it}^{4}] \lt \infty$ and $𝔼\Vert X _ {it}\Vert^{4} \lt \infty$ for $t = 1, \dots, T$), Jensen's inequality gives $𝔼\Vert\bar{X} _ {i}\Vert^{4} \le T^{-1}\sum _ {t=1}^{T}𝔼\Vert X _ {it}\Vert^{4} \lt \infty$ and $𝔼\Vert\dot{X} _ {it}\Vert^{4} \le 8(𝔼\Vert X _ {it}\Vert^{4} + 𝔼\Vert\bar{X} _ {i}\Vert^{4}) \lt \infty$, whence Cauchy–Schwarz yields both $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2} \lt \infty$ and $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert^{2} \le T\sum _ {t=1}^{T}(𝔼\Vert\dot{X} _ {it}\Vert^{4})^{1/2}(𝔼[\varepsilon _ {it}^{4}])^{1/2} \lt \infty$ (ensuring $\boldsymbol{\Omega} _ {T}$ is finite and symmetric positive semidefinite). Note that `Theorem 17.2` itself holds under the weaker second-moment conditions $𝔼\Vert X _ {it}\Vert^{2} \lt \infty$ and $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert^{2} \lt \infty$, whereas fourth moments in parts 5–6 additionally guarantee consistency of the cluster-robust covariance estimator $N\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}} \xrightarrow{p} 𝑽 _ {\beta}$ ((17.38)).

**Note.** Section 17.20 Asymptotic Distribution of Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 1055-1062; manuscript p. 623.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L230-L243)
