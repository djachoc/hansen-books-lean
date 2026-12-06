[Econometrics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.2

**Depends on:** Assumption 17.2, Definition (17.9 fixed effects estimator), Theorem 6.3

**Regime.** N -> infinity with T >= 2 fixed; inherited: Assumption 17.2

**Delivers.** sqrt(N)-asymptotic normality of the fixed effects estimator with cluster-sandwich asymptotic variance Q_T^{-1} Omega_T Q_T^{-1}

**Statement.**
**Theorem 17.2** Under Assumption 17.2, as $N \rightarrow \infty, \sqrt{N}\left(\widehat{\beta} _ {\mathrm{fe}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\boldsymbol{\beta}}\right)$ where $𝑽 _ {\beta}=𝑸 _ {T}^{-1} \Omega _ {T} 𝑸 _ {T}^{-1}$ and $\Omega _ {T}=𝔼\left[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \dot{𝑿} _ {i}\right]$.

**Proof.**
We now prove Theorem 17.2. The assumptions imply that the variables $\left(\dot{𝑿} _ {i}, \boldsymbol{\varepsilon} _ {i}\right)$ are i.i.d. across $i$ and have finite fourth moments. Thus by the WLLN

$$
    \frac{1}{N} \sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i} \underset{p}{\longrightarrow} 𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]=𝑸 _ {T} .
$$

Assumption 17.2.3 implies

$$
    𝔼\left[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}\right]=\sum _ {t=1}^{T} 𝔼\left[\dot{X} _ {i t} \varepsilon _ {i t}\right]=\sum _ {t=1}^{T} 𝔼\left[X _ {i t} \varepsilon _ {i t}\right]-\sum _ {t=1}^{T} \sum _ {j=1}^{T} 𝔼\left[X _ {i j} \varepsilon _ {i t}\right]=0
$$

so they are mean zero. Assumptions 17.2.5 and 17.2.6 imply that $\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}$ has a finite covariance matrix $\Omega _ {T}$. The assumptions for the CLT (Theorem 6.3) hold, thus

$$
    \frac{1}{\sqrt{N}} \sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \Omega _ {T}\right) .
$$

Together we find

$$
    \sqrt{N}\left(\widehat{\beta} _ {\mathrm{fe}}-\beta\right)=\left(\frac{1}{N} \sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\frac{1}{\sqrt{N}} \sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}\right) \xrightarrow[d]{ } 𝑸 _ {T}^{-1} \mathrm{\nobreakspace N}\left(0, \Omega _ {T}\right)=\mathrm{N}\left(0, 𝑽 _ {\beta}\right)
$$

as stated.

**Note (printed slip).** In the proof's expansion of $𝔼[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}]$, the double sum $-\sum _ {t=1}^{T} \sum _ {j=1}^{T} 𝔼[X _ {i j} \varepsilon _ {i t}]$ omits the factor ${1}/T$ from $\bar{X} _ i = T^{-1} \sum _ {j=1}^T X _ {ij}$ (each term is zero by Assumption 17.2.3, so the result is unaffected).

**Note (addendum).** Mathematical completion (rigorous verification of WLLN, CLT, invertibility w.p.a. 1, and Slutsky steps): Under `Assumption 17.2`, let $𝑾 _ {i} := (\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i})$ ($i = 1, \dots, N$), which are i.i.d. random elements in $ℝ^{T} \times ℝ^{T \times k}$. Since $𝑴 _ {T} = 𝑰 _ {T} - T^{-1}𝟏 _ {T}𝟏 _ {T}^{\prime}$ is a fixed Borel-measurable linear map, $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}$ and $𝒈 _ {i} := \dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}$ are i.i.d. across $i = 1, \dots, N$. By Cauchy–Schwarz and parts 5–6 of `Assumption 17.2`, $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}} \le \sum _ {t=1}^{T}𝔼\Vert X _ {it}\Vert^{2} \lt \infty$ and $𝔼\Vert 𝒈 _ {i}\Vert^{2} \le T\sum _ {t=1}^{T}(𝔼\Vert\dot{X} _ {it}\Vert^{4})^{1/2}(𝔼[\varepsilon _ {it}^{4}])^{1/2} \lt \infty$, so $\boldsymbol{\Omega} _ {T} = 𝔼[𝒈 _ {i}𝒈 _ {i}^{\prime}]$ is finite and symmetric positive semidefinite. By Khinchine's WLLN (`Theorem 6.1`), $\widehat{𝑸} _ {N} := N^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \xrightarrow{p} 𝑸 _ {T}$; since $𝑸 _ {T} \gt 𝟎$ (part 4) and the matrix inverse is continuous on the open cone of symmetric positive definite matrices, `Theorem 6.6` implies $ℙ(\widehat{𝑸} _ {N} \gt 𝟎) \to 1$ and $\widehat{𝑸} _ {N}^{-1} \xrightarrow{p} 𝑸 _ {T}^{-1}$. Using part 3 ((17.17)), $𝔼[𝒈 _ {i}] = \sum _ {t=1}^{T}𝔼[X _ {it}\varepsilon _ {it}] - T^{-1}\sum _ {t=1}^{T}\sum _ {j=1}^{T}𝔼[X _ {ij}\varepsilon _ {it}] = 𝟎$ (restoring the omitted $T^{-1}$ factor in the proof's display), so the multivariate Lindeberg–Lévy CLT (`Theorem 6.3`) yields $N^{-1/2}\sum _ {i=1}^{N}𝒈 _ {i} \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Omega} _ {T})$ (a possibly degenerate Gaussian supported on $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Omega} _ {T})$ if $\boldsymbol{\Omega} _ {T}$ is singular; nonsingular Gaussian inference additionally requires $\boldsymbol{\Omega} _ {T} \gt 𝟎$). Combining $\widehat{𝑸} _ {N}^{-1} \xrightarrow{p} 𝑸 _ {T}^{-1}$ with $N^{-1/2}\sum _ {i=1}^{N}𝒈 _ {i} \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Omega} _ {T})$ via Slutsky's theorem (`Theorem 6.7` / `hansen_2022_probabilitystatistics :: Theorem 8.7`) on the event $\lbrace\widehat{𝑸} _ {N} \gt 𝟎\rbrace$ (using $𝑴 _ {T}𝟏 _ {T}u _ {i} = 𝟎$ to eliminate $u _ {i}$ identically without any assumptions on $u _ {i}$) yields $\sqrt{N}(\widehat{\beta} _ {\mathrm{fe}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, 𝑸 _ {T}^{-1}\boldsymbol{\Omega} _ {T}𝑸 _ {T}^{-1})$. *Counterexample if part 3 is weakened to contemporaneous exogeneity*: As shown in `Definition 17.1`, for $T = 2$ with $(X _ {i1}, \varepsilon _ {i1}, \varepsilon _ {i2}) \sim \mathrm{N}(𝟎, 𝑰 _ {3})$ and $X _ {i2} = \varepsilon _ {i1}$, $𝔼[X _ {it}\varepsilon _ {it}] = 0$ holds for $t = 1, 2$ yet $\widehat{\beta} _ {\mathrm{fe}} - \beta \xrightarrow{p} -1/2 \ne 0$.

**Note.** Proved in running text following the discussion of Assumption 17.2 ('We now prove Theorem 17.2.'). Section 17.20 Asymptotic Distribution of Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 1066-1066; proof lines 1082-1106; manuscript p. 623.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L426-L454). Also: [`theorem_17_2_second_moments`](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L488-L531), [`theorem_17_2`](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L360-L402)
