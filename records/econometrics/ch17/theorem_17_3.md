[Econometrics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.3

**Depends on:** Assumption 17.3, Definition (17.21 selection indicators and unbalanced within operator)

**Regime.** N -> infinity with T fixed on an unbalanced panel under random selection; inherited: Assumption 17.3

**Delivers.** sqrt(N)-asymptotic normality of the unbalanced-panel fixed effects estimator with sandwich asymptotic variance Q_T^{-1} Omega_T Q_T^{-1}

**Statement.**
**Theorem 17.3** Under Assumption 17.3, as $N \rightarrow \infty, \sqrt{N}\left(\widehat{\beta} _ {\mathrm{fe}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}=𝑸 _ {T}^{-1} \Omega _ {T} 𝑸 _ {T}^{-1}$ and $\Omega _ {T}=𝔼\left[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \dot{𝑿} _ {i}\right]$.

**Proof.**
We now prove Theorem 17.3. The assumptions imply that the variables $\left(\dot{𝑿} _ {i}, \boldsymbol{\varepsilon} _ {i}\right)$ are i.i.d. across $i$ and have finite fourth moments. By the WLLN

$$
    \frac{1}{N} \sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i} \underset{p}{\longrightarrow} 𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]=𝑸 _ {T} .
$$

The random vectors $\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}$ are i.i.d. The matrix $\dot{𝑿} _ {i}$ is a function of $\left(𝑿 _ {i}, 𝒔 _ {i}\right)$ only. Assumption 17.3.3 and the law of iterated expectations implies

$$
    𝔼\left[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}\right]=𝔼\left[\dot{𝑿} _ {i}^{\prime} 𝔼\left[\boldsymbol{\varepsilon} _ {i} \mid 𝑿 _ {i}, 𝒔 _ {i}\right]\right]=0 .
$$

so that $\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}$ is mean zero. Assumptions 17.3.5 and 17.3.6 and the fact that $𝒔 _ {i}$ is bounded implies that $\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}$ has a finite covariance matrix, which is $\Omega _ {T}$. The assumptions for the CLT hold, thus

$$
    \frac{1}{\sqrt{N}} \sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \Omega _ {T}\right) .
$$

Together we obtain the stated result.

**Note (addendum).** Mathematical completion (complete verification of measurability, moment bounds, and Slutsky steps): Under `Assumption 17.3`, $𝑴 _ {i} = 𝑺 _ {i} - T _ {i}^{-1}\mathbb{1}\lbrace T _ {i} \ge 1\rbrace 𝒔 _ {i}𝒔 _ {i}^{\prime}$ is a bounded Borel-measurable function of $𝒔 _ {i} \in \lbrace0, 1\rbrace^{T}$ satisfying operator-norm bound $\Vert 𝑴 _ {i}\Vert _ {\mathrm{op}} \le 1$ everywhere (as an orthogonal projector on $ℝ^{T}$). Consequently, $(\dot{𝑿} _ {i}, \dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}) _ {i=1}^{N}$ are i.i.d. across $i$ (`Assumption 17.3`.2), with $\Vert\dot{𝑿} _ {i}\Vert _ {\mathrm{F}} = \Vert 𝑴 _ {i}𝑿 _ {i}\Vert _ {\mathrm{F}} \le \Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}$ and $\Vert\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert = \Vert 𝑿 _ {i}^{\prime}𝑴 _ {i}\boldsymbol{\varepsilon} _ {i}\Vert \le \Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}\Vert\boldsymbol{\varepsilon} _ {i}\Vert$, so parts 5–6 and Cauchy–Schwarz yield $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2} \le 𝔼\Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}^{4} \lt \infty$ and $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert^{2} \le (𝔼\Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}^{4})^{1/2}(𝔼\Vert\boldsymbol{\varepsilon} _ {i}\Vert^{4})^{1/2} \lt \infty$. Since $\dot{𝑿} _ {i}$ is $\sigma(𝑿 _ {i}, 𝒔 _ {i})$-measurable, `Theorem 2.3` and `Assumption 17.3`.3 give $𝔼[\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] = 𝔼[\dot{𝑿} _ {i}^{\prime}𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿 _ {i}, 𝒔 _ {i}]] = 𝟎$. Applying `Theorem 6.1` gives $N^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \xrightarrow{p} 𝑸 _ {T} \gt 𝟎$ (hence invertibility w.p.a. 1 by `Theorem 6.6`), `Theorem 6.3` gives $N^{-1/2}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i} \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Omega} _ {T})$, and Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{N}(\widehat{\beta} _ {\mathrm{fe}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, 𝑸 _ {T}^{-1}\boldsymbol{\Omega} _ {T}𝑸 _ {T}^{-1})$. Note that although the *sampling* size is random ($n = \sum _ {i=1}^{N} T _ {i}$ with $n/N \xrightarrow{p} 𝔼[T _ {i}] \in [2, T]$), normalizing by $\sqrt{n}$ instead of $\sqrt{N}$ simply scales the asymptotic variance by $𝔼[T _ {i}]$, and studentized $t$/Wald statistics using (17.38) are invariant to whether $N$ or $n$ is used as the scaling rate.

**Note.** Proved in the paragraph immediately following the theorem statement ('We now prove Theorem 17.3.'). Section 17.21 Asymptotic Distribution for Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 1151-1151; proof lines 1153-1171; manuscript p. 625.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L700-L733). Also: [`theorem_17_3`](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L635-L698)
