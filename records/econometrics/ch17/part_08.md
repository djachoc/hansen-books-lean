[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 8 of 12

### Result (17.28 within-transformation representation of fixed effects 2SLS)

**Depends on:** Theorem 17.1, Definition (17.28 fixed effects 2SLS model and estimator)

**Regime.** deterministic sample algebra for panel 2SLS of Y on (X, D) using instruments (Z, D)

**Delivers.** algebraic equivalence between dummy-variable 2SLS on (17.69) and 2SLS applied to the within-transformed variables (\dot{Y}, \dot{X}, \dot{Z})

**Statement.**

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(\dot{𝑿}^{\prime} \dot{𝒁}\left(\dot{𝒁}^{\prime} \dot{𝒁}\right)^{-1} \dot{𝒁}^{\prime} \dot{𝑿}\right)^{-1}\left(\dot{𝑿}^{\prime} \dot{𝒁}\left(\dot{𝒁}^{\prime} \dot{𝒁}\right)^{-1} \dot{𝒁}^{\prime} \dot{𝒀}\right) .
$$

This is convenient. It shows that the 2SLS estimator for the fixed effects model can be calculated by applying 2SLS to the within-transformed $Y _ {i t}, X _ {i t}$, and $Z _ {i t}$. The 2SLS residuals are $\widehat{𝒆}=\dot{𝒀}-\dot{𝑿} \widehat{\beta} _ {2 \text { sls }}$.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {1}\right) . \qquad (12.32)
    \end{aligned}
$$

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.68)
$$

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.69)
$$

**Proof.**
Theorem 17.1 shows that the fixed effects estimator for $\beta$ can be calculated by least squares estimation of (17.69). Thus the dummies $𝑫$ should be viewed as included exogenous variables.

Since the dimension of $𝑫$ can be excessively large, as discussed in Section 17.11, it is advisable to use residual regression to compute the 2SLS estimator as we now describe.

In Section 12.12, we described several alternative representations for the 2SLS estimator. The fifth (equation (12.32)) shows that the 2SLS estimator for $\beta$ equals

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(𝑿^{\prime} 𝑴 _ {𝑫} 𝒁\left(𝒁^{\prime} 𝑴 _ {𝑫} 𝒁\right)^{-1} 𝒁^{\prime} 𝑴 _ {𝑫} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑴 _ {𝑫} 𝒁\left(𝒁^{\prime} 𝑴 _ {𝑫} 𝒁\right)^{-1} 𝒁^{\prime} 𝑴 _ {𝑫} 𝒀\right)
$$

where $𝑴 _ {𝑫}=𝑰 _ {n}-𝑫\left(𝑫^{\prime} 𝑫\right)^{-1} 𝑫^{\prime}$. The latter is the matrix within operator, thus $𝑴 _ {𝑫} 𝒀=\dot{𝒀}, 𝑴 _ {𝑫} 𝑿=\dot{𝑿}$, and $𝑴 _ {𝑫} 𝒁=\dot{𝒁}$. It follows that the 2SLS estimator is

**Note (addendum).** Mathematical completion (self-contained verification of partitioned 2SLS projection (12.32) and residual identity): Assume $T _ {i} \ge 1$ for all $i = 1, \dots, N$, $\dot{𝒁}^{\prime}\dot{𝒁} = 𝒁^{\prime}𝑴 _ {𝑫}𝒁 \gt 𝟎$, and $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$ ($\ell \ge k$, $n - N \ge \ell$). Let $\overline{𝒁} := [𝒁, 𝑫] \in ℝ^{n \times (\ell + N)}$. Because $𝑫^{\prime}𝑫 = \mathop{\mathrm{diag}}\nolimits(T _ {1}, \dots, T _ {N}) \gt 𝟎$ and the Schur complement is $𝒁^{\prime}𝑴 _ {𝑫}𝒁 = \dot{𝒁}^{\prime}\dot{𝒁} \gt 𝟎$, $\overline{𝒁}$ has full column rank $\ell + N$, and decomposing $\mathop{\mathrm{col}}\nolimits([𝒁, 𝑫]) = \mathop{\mathrm{col}}\nolimits(𝑫) \oplus \mathop{\mathrm{col}}\nolimits(𝑴 _ {𝑫}𝒁) = \mathop{\mathrm{col}}\nolimits(𝑫) \oplus \mathop{\mathrm{col}}\nolimits(\dot{𝒁})$ into orthogonal subspaces ($𝑫^{\prime}\dot{𝒁} = 𝑫^{\prime}𝑴 _ {𝑫}𝒁 = 𝟎$) gives the orthogonal projection decomposition $𝑷 _ {[𝒁, 𝑫]} = 𝑷 _ {𝑫} + 𝑷 _ {\dot{𝒁}}$ where $𝑷 _ {𝑫} = 𝑫(𝑫^{\prime}𝑫)^{-1}𝑫^{\prime}$ and $𝑷 _ {\dot{𝒁}} = \dot{𝒁}(\dot{𝒁}^{\prime}\dot{𝒁})^{-1}\dot{𝒁}^{\prime}$. In Stage 1 of 2SLS on (17.69), projecting $[𝑿, 𝑫]$ onto $\mathop{\mathrm{col}}\nolimits([𝒁, 𝑫])$ gives $[\widehat{𝑿}, 𝑫]$ with $\widehat{𝑿} = 𝑷 _ {[𝒁, 𝑫]}𝑿 = 𝑷 _ {𝑫}𝑿 + 𝑷 _ {\dot{𝒁}}𝑿$. In Stage 2, OLS of $𝒀$ on $[\widehat{𝑿}, 𝑫]$ partials out $𝑫$ via `Theorem 3.5`: since $𝑴 _ {𝑫}𝑷 _ {𝑫} = 𝟎$ and $𝑴 _ {𝑫}𝑷 _ {\dot{𝒁}} = 𝑷 _ {\dot{𝒁}}$ (as $\dot{𝒁} = 𝑴 _ {𝑫}𝒁$), we obtain $𝑴 _ {𝑫}\widehat{𝑿} = 𝑷 _ {\dot{𝒁}}𝑿 = 𝑷 _ {\dot{𝒁}}\dot{𝑿}$. Because $𝑷 _ {\dot{𝒁}}$ is symmetric idempotent, $(𝑴 _ {𝑫}\widehat{𝑿})^{\prime}(𝑴 _ {𝑫}\widehat{𝑿}) = \dot{𝑿}^{\prime}𝑷 _ {\dot{𝒁}}\dot{𝑿} = \dot{𝑿}^{\prime}\dot{𝒁}(\dot{𝒁}^{\prime}\dot{𝒁})^{-1}\dot{𝒁}^{\prime}\dot{𝑿} \gt 𝟎$ (by $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$ and $\dot{𝒁}^{\prime}\dot{𝒁} \gt 𝟎$) and $(𝑴 _ {𝑫}\widehat{𝑿})^{\prime}𝑴 _ {𝑫}𝒀 = \dot{𝑿}^{\prime}𝑷 _ {\dot{𝒁}}\dot{𝒀}$, establishing the displayed formula for $\widehat{\beta} _ {2\mathrm{sls}}$, the estimated individual effects $\widehat{u} = (𝑫^{\prime}𝑫)^{-1}𝑫^{\prime}(𝒀 - 𝑿\widehat{\beta} _ {2\mathrm{sls}})$ (using actual $𝑿$, not $\widehat{𝑿}$, in structural 2SLS residuals; Section 12.11), and the exact residual equality $𝒀 - 𝑿\widehat{\beta} _ {2\mathrm{sls}} - 𝑫\widehat{u} = 𝑴 _ {𝑫}(𝒀 - 𝑿\widehat{\beta} _ {2\mathrm{sls}}) = \dot{𝒀} - \dot{𝑿}\widehat{\beta} _ {2\mathrm{sls}} = \widehat{𝒆}$. When $\ell = k$ (just-identified), $\dot{𝒁}^{\prime}\dot{𝑿} \in ℝ^{k \times k}$ is invertible and $\widehat{\beta} _ {2\mathrm{sls}}$ collapses to $\widehat{\beta} _ {\mathrm{iv}} = (\dot{𝒁}^{\prime}\dot{𝑿})^{-1}\dot{𝒁}^{\prime}\dot{𝒀}$ (`Result (12.12 reduction of 2SLS to IV under just-identification)`).

**Note.** Derived in the preceding paragraphs by applying the partitioned 2SLS residual-regression representation (12.32) with annihilator $𝑴 _ {𝑫}$. Section 17.28 Instrumental Variables. Source passage: Ch_17/Ch_17.md, lines 1450-1454; proof lines 1436-1436, 1440-1448; manuscript p. 631-632.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/WithinIV.lean#L109-L223)

---

### Condition (17.29 identification conditions for fixed effects IV model)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.28 fixed effects 2SLS model and estimator)

**Regime.** fixed effects linear IV model with l >= k instruments

**Statement.**
Thus for identification of the fixed effects instrumental variables model we need

$$
    𝔼\left[\dot{𝒁} _ {i}^{\prime} \dot{𝒁} _ {i}\right]\gt0 \qquad (17.70)
$$

and

$$
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[\dot{𝒁} _ {i}^{\prime} \dot{𝑿} _ {i}\right]\right)=k . \qquad (17.71)
$$

Condition (17.70) is the same as the condition for identification in fixed effects regression - the instruments must have full variation after the within transformation. Condition (17.71) is analogous to the relevance condition for identification of instrumental variable regression in the cross-section context but applies to the within-transformed instruments and regressors.

**Note (addendum).** Mathematical completion: Well-posedness of (17.70) and (17.71) requires $T \ge 2$ (or $ℙ(T _ {i} \ge 2) \gt 0$ on unbalanced panels under `Definition (17.21 selection indicators and unbalanced within operator)`), $\ell \ge k$ (order condition), and finite second moments $𝔼\Vert 𝒁 _ {i}\Vert^{2} \lt \infty$, $𝔼\Vert 𝑿 _ {i}\Vert^{2} \lt \infty$, and $𝔼\Vert\boldsymbol{\varepsilon} _ {i}\Vert^{2} \lt \infty$ (ensuring $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\dot{𝒁} _ {i}\Vert \lt \infty$, $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert \lt \infty$, and $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert \lt \infty$ by Cauchy–Schwarz). Under strict instrument exogeneity $𝔼[Z _ {is}\varepsilon _ {it}] = 𝟎$ for all $s, t \in \lbrace1, \dots, T\rbrace$ (`Assumption 17.4`.3), within-demeaning (17.68) gives $\dot{𝒀} _ {i} = \dot{𝑿} _ {i}\beta + \dot{\boldsymbol{\varepsilon}} _ {i}$ and hence the ${\ell \times 1}$ population linear system $𝑸 _ {ZX}\beta = 𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝒀} _ {i}]$ where $𝑸 _ {ZX} := 𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i}] \in ℝ^{\ell \times k}$. Rank condition (17.71) ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$) is **both necessary and sufficient** for unique identification of $\beta$ from $𝔼[\dot{𝒁} _ {i}^{\prime}(\dot{𝒀} _ {i} - \dot{𝑿} _ {i}\beta)] = 𝟎$ (since $𝑸 _ {ZX}(\beta _ {1} - \beta _ {2}) = 𝟎 \iff \beta _ {1} = \beta _ {2}$ iff $\mathop{\mathrm{ker}}\nolimits(𝑸 _ {ZX}) = \lbrace 𝟎\rbrace$), while (17.70) ($𝑸 _ {ZZ} := 𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝒁} _ {i}] \gt 𝟎$) rules out redundant/time-invariant linear combinations of instruments so $𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} \gt 𝟎$ and $\beta = (𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝒀} _ {i}]$.

**Note.** Section 17.29 Identification with Instrumental Variables. Source passage: Ch_17/Ch_17.md, lines 1480-1492; manuscript p. 632-633.

---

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

---

### Theorem 17.4

**Depends on:** Assumption 17.4, Definition (17.28 fixed effects 2SLS model and estimator), Result (17.28 within-transformation representation of fixed effects 2SLS)

**Regime.** N -> infinity with T >= 2 fixed on a balanced panel; inherited: Assumption 17.4

**Delivers.** sqrt(N)-asymptotic normality of the fixed effects 2SLS estimator with cluster-sandwich asymptotic variance V_beta

**Statement.**
**Theorem 17.4** Under Assumption 17.4, as $N \rightarrow \infty, \sqrt{N}\left(\widehat{\beta} _ {2 \text { sls }}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where

$$
    \begin{aligned}
    𝑽 _ {\beta} & =\left(𝑸 _ {Z X}^{\prime} \mkern0mu \Omega _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1}\left(𝑸 _ {Z X}^{\prime} \mkern0mu \Omega _ {Z Z}^{-1} \Omega _ {Z \varepsilon} \Omega _ {Z Z}^{-1} 𝑸 _ {Z X}\right)\left(𝑸 _ {Z X}^{\prime} \mkern0mu \Omega _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} \cr
    \Omega _ {Z \varepsilon} & =𝔼\left[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \dot{𝒁} _ {i}\right] .
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "The proof of the result is similar to Theorem 17.2 so is omitted."

**Note (printed slip).** In the display for $𝑽 _ {\beta}$, the undefined symbol $\Omega _ {Z Z}^{-1}$ is printed three times; read $𝑸 _ {Z Z}^{-1}$, where $𝑸 _ {Z Z} = 𝔼[\dot{𝒁} _ {i}^{\prime} \dot{𝒁} _ {i}]$ is defined in Assumption 17.4.4.

**Note (addendum).** Mathematical completion (omitted complete proof of `Theorem 17.4` with corrected $𝑸 _ {Z Z}^{-1}$ and unbalanced-panel extension): Assume `Assumption 17.4` (reading $𝑸 _ {Z Z}^{-1}$ for all three occurrences of printed $\boldsymbol{\Omega} _ {ZZ}^{-1}$ in $𝑽 _ {\beta}$). Step 1 (*Sample representation*): Since $\dot{𝒀} _ {i} = 𝑴 _ {T}𝒀 _ {i} = \dot{𝑿} _ {i}\beta + 𝑴 _ {T}\boldsymbol{\varepsilon} _ {i}$ (as $𝑴 _ {T}𝟏 _ {T}u _ {i} = 𝟎$) and $\dot{𝒁} _ {i}^{\prime}𝑴 _ {T}\boldsymbol{\varepsilon} _ {i} = 𝒁 _ {i}^{\prime}𝑴 _ {T}^{2}\boldsymbol{\varepsilon} _ {i} = \dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}$, `Result (17.28 within-transformation representation of fixed effects 2SLS)` gives $\sqrt{N}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) = (\widehat{𝑸} _ {ZX}^{\prime}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX})^{-1}\widehat{𝑸} _ {ZX}^{\prime}\widehat{𝑸} _ {ZZ}^{-1}(\frac{1}{\sqrt{N}}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i})$ whenever $\widehat{𝑸} _ {ZZ} := \frac{1}{N}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\dot{𝒁} _ {i} \gt 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸} _ {ZX}) = k$, where $\widehat{𝑸} _ {ZX} := \frac{1}{N}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i}$. Step 2 (*WLLN and invertibility w.p.a. 1*): By part 2 of `Assumption 17.4`, $(\dot{𝒁} _ {i}, \dot{𝑿} _ {i}, \boldsymbol{\varepsilon} _ {i})$ are i.i.d. across $i = 1, \dots, N$. By parts 7–8 and Cauchy–Schwarz, $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\dot{𝒁} _ {i}\Vert _ {\mathrm{F}} \le 𝔼\Vert 𝒁 _ {i}\Vert _ {\mathrm{F}}^{2} \lt \infty$ and $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}} \le (𝔼\Vert 𝒁 _ {i}\Vert _ {\mathrm{F}}^{2})^{1/2}(𝔼\Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}^{2})^{1/2} \lt \infty$, so Khinchine's WLLN (`Theorem 6.1`) yields $\widehat{𝑸} _ {ZZ} \xrightarrow{p} 𝑸 _ {ZZ}$ and $\widehat{𝑸} _ {ZX} \xrightarrow{p} 𝑸 _ {ZX}$. Since $𝑸 _ {ZZ} \gt 𝟎$ (part 4) and $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$ (part 5), for every $c \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$ we have $𝑸 _ {ZX}c \ne 𝟎$ and hence $c^{\prime}(𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})c = \Vert 𝑸 _ {ZZ}^{-1/2}𝑸 _ {ZX}c\Vert^{2} \gt 0$, proving $𝑨 := 𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} \gt 𝟎$. By continuous mapping (`Theorem 6.6`), $\widehat{𝑸} _ {ZZ}^{-1} \xrightarrow{p} 𝑸 _ {ZZ}^{-1}$, $\widehat{𝑨} := \widehat{𝑸} _ {ZX}^{\prime}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX} \xrightarrow{p} 𝑨 \gt 𝟎$ (so $ℙ(\widehat{𝑸} _ {ZZ} \gt 𝟎 \text{ and } \widehat{𝑨} \gt 𝟎) \to 1$), and $\widehat{𝑨}^{-1}\widehat{𝑸} _ {ZX}^{\prime}\widehat{𝑸} _ {ZZ}^{-1} \xrightarrow{p} 𝑨^{-1}𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}$. Step 3 (*CLT and Slutsky*): By part 3, $𝔼[\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] = \sum _ {t=1}^{T}𝔼[Z _ {it}\varepsilon _ {it}] - T^{-1}\sum _ {t=1}^{T}\sum _ {s=1}^{T}𝔼[Z _ {is}\varepsilon _ {it}] = 𝟎$, and by parts 6 and 8 with Cauchy–Schwarz, $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert^{2} \le T\sum _ {t=1}^{T}(𝔼\Vert\dot{Z} _ {it}\Vert^{4})^{1/2}(𝔼[\varepsilon _ {it}^{4}])^{1/2} \lt \infty$, so $\boldsymbol{\Omega} _ {Z\varepsilon} = 𝔼[\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime}\dot{𝒁} _ {i}]$ is finite and symmetric positive semidefinite. Applying the multivariate CLT (`Theorem 6.3`) gives $\frac{1}{\sqrt{N}}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i} \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Omega} _ {Z\varepsilon})$, and Slutsky's theorem (`Theorem 6.7` / `hansen_2022_probabilitystatistics :: Theorem 8.7`) yields $\sqrt{N}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, 𝑨^{-1}𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}\boldsymbol{\Omega} _ {Z\varepsilon}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}𝑨^{-1})$. (*Unbalanced extension*: Replacing $𝑴 _ {T}$ by $𝑴 _ {i} = 𝑺 _ {i} - T _ {i}^{-1}\mathbb{1}\lbrace T _ {i} \ge 1\rbrace 𝒔 _ {i}𝒔 _ {i}^{\prime}$ under i.i.d. $(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i}, 𝒁 _ {i}, 𝒔 _ {i})$ with $𝔼[\varepsilon _ {it} \mid 𝒁 _ {i}, 𝒔 _ {i}] = 0$ yields the identical limit theorem via $\Vert 𝑴 _ {i}\Vert _ {\mathrm{op}} \le 1$.)

**Note.** Section 17.30 Asymptotic Distribution of Fixed Effects 2SLS Estimator. Source passage: Ch_17/Ch_17.md, lines 1515-1522; manuscript p. 633.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L891-L935). Also: [`theorem_17_4`](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L807-L887)

---

### Definition (17.30 cluster-robust covariance estimator for fixed effects 2SLS)

**Depends on:** Assumption 17.4, Definition (17.28 fixed effects 2SLS model and estimator)

**Statement.**
If the idiosyncratic errors $\varepsilon _ {i t}$ are homoskedastic and serially uncorrelated then the covariance matrix simplifies to

$$
    𝑽 _ {\beta}=\left(𝑸 _ {Z X}^{\prime} \mkern0mu \Omega _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} \sigma _ {\varepsilon}^{2} .
$$

In this case a classical homoskedastic covariance matrix estimator can be used. Otherwise a cluster-robust covariance matrix estimator can be used, and takes the form

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}} & =\left(\dot{𝑿}^{\prime} \dot{𝒁}\left(\dot{𝒁}^{\prime} \dot{𝒁}\right)^{-1} \dot{𝒁}^{\prime} \dot{𝑿}\right)^{-1}\left(\dot{𝑿}^{\prime} \dot{𝒁}\right)\left(\dot{𝒁}^{\prime} \dot{𝒁}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝒁} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝒁} _ {i}\right) \cr
    & \times\left(\dot{𝒁}^{\prime} \dot{𝒁}\right)^{-1}\left(\dot{𝒁}^{\prime} \dot{𝑿}\right)\left(\dot{𝑿}^{\prime} \dot{𝒁}\left(\dot{𝒁}^{\prime} \dot{𝒁}\right)^{-1} \dot{𝒁}^{\prime} \dot{𝑿}\right)^{-1} .
    \end{aligned}
$$

**Note (printed slip).** In the homoskedastic covariance matrix display, $\Omega _ {Z Z}^{-1}$ is printed for $𝑸 _ {Z Z}^{-1}$.

**Note (addendum).** Mathematical completion: (1) *Homoskedastic simplification and degrees of freedom*: Under conditional homoskedasticity and zero serial correlation $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝒁 _ {i}] = \sigma _ {\varepsilon}^{2}𝑰 _ {T}$, `Theorem 2.3` and $𝑴 _ {T}^{2} = 𝑴 _ {T}$ give $\boldsymbol{\Omega} _ {Z\varepsilon} = 𝔼[\dot{𝒁} _ {i}^{\prime}𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝒁 _ {i}]\dot{𝒁} _ {i}] = \sigma _ {\varepsilon}^{2}𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝒁} _ {i}] = \sigma _ {\varepsilon}^{2}𝑸 _ {ZZ}$, reducing $𝑽 _ {\beta}$ in `Theorem 17.4` to $\sigma _ {\varepsilon}^{2}(𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}$ (reading $𝑸 _ {Z Z}^{-1}$ for printed $\boldsymbol{\Omega} _ {ZZ}^{-1}$); note that the consistent homoskedastic variance estimator divides $\sum _ {i=1}^{N}\widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i}$ (where $\widehat{\boldsymbol{\varepsilon}} _ {i} = \dot{𝒀} _ {i} - \dot{𝑿} _ {i}\widehat{\beta} _ {2\mathrm{sls}}$) by $n - N$ or $n - N - k$—*never* $n$ or $n - k$, which suffers Neyman–Scott $(T - 1)/T$ downward inconsistency as $N \to \infty$ for fixed $T$! (2) *Proof that* $N\widehat{𝑽} _ {\widehat{\beta}} \xrightarrow{p} 𝑽 _ {\beta}$ *under `Assumption 17.4` using only* $𝔼\Vert X _ {it}\Vert^{2} \lt \infty$: Write $\widehat{\boldsymbol{\varepsilon}} _ {i} = \dot{\boldsymbol{\varepsilon}} _ {i} - \dot{𝑿} _ {i}\widehat{\delta} _ {N}$ where $\widehat{\delta} _ {N} := \widehat{\beta} _ {2\mathrm{sls}} - \beta = O _ {p}(N^{-1/2})$ by `Theorem 17.4`, and note $\dot{𝒁} _ {i}^{\prime}\dot{\boldsymbol{\varepsilon}} _ {i} = \dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}$. Expanding $\widehat{\boldsymbol{\Omega}} _ {Z\varepsilon} := \frac{1}{N}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i}\widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime}\dot{𝒁} _ {i}$ gives $\frac{1}{N}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime}\dot{𝒁} _ {i} - 𝑹 _ {1N} - 𝑹 _ {1N}^{\prime} + 𝑹 _ {2N}$ where $𝑹 _ {1N} := \frac{1}{N}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\widehat{\delta} _ {N}^{\prime}\dot{𝑿} _ {i}^{\prime}\dot{𝒁} _ {i}$ and $𝑹 _ {2N} := \frac{1}{N}\sum _ {i=1}^{N}(\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i})\widehat{\delta} _ {N}\widehat{\delta} _ {N}^{\prime}(\dot{𝑿} _ {i}^{\prime}\dot{𝒁} _ {i})$. By `Theorem 6.1` and parts 6, 8 of `Assumption 17.4`, $\frac{1}{N}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime}\dot{𝒁} _ {i} \xrightarrow{p} \boldsymbol{\Omega} _ {Z\varepsilon}$. For the remainders (where $\Vert\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}$ has only ${2}\text{nd}$ moments, so $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2}$ need not be finite!), apply Cauchy–Schwarz across $i$ plus Marcinkiewicz–Zygmund / Borel–Cantelli $\max _ {1 \le i \le N}\Vert\dot{𝒁} _ {i}\Vert _ {\mathrm{F}} = o _ {p}(N^{1/4})$ (since $𝔼\Vert\dot{𝒁} _ {i}\Vert _ {\mathrm{F}}^{4} \lt \infty$ implies $ℙ(\max _ {i \le N}\Vert\dot{𝒁} _ {i}\Vert _ {\mathrm{F}} \gt \eta N^{1/4}) \le Nℙ(\Vert\dot{𝒁} _ {i}\Vert _ {\mathrm{F}}^{4} \gt \eta^{4}N) \le \eta^{-4}𝔼[\Vert\dot{𝒁} _ {i}\Vert _ {\mathrm{F}}^{4}\mathbb{1}\lbrace\Vert\dot{𝒁} _ {i}\Vert _ {\mathrm{F}}^{4} \gt \eta^{4}N\rbrace] \to 0$!): then $\Vert 𝑹 _ {2N}\Vert _ {\mathrm{F}} \le \Vert\widehat{\delta} _ {N}\Vert^{2}(\max _ {i \le N}\Vert\dot{𝒁} _ {i}\Vert _ {\mathrm{F}}^{2})(\frac{1}{N}\sum _ {i=1}^{N}\Vert\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2}) = O _ {p}(N^{-1})\cdot o _ {p}(N^{1/2})\cdot O _ {p}(1) = o _ {p}(N^{-1/2}) = o _ {p}(1)$ and $\Vert 𝑹 _ {1N}\Vert _ {\mathrm{F}} \le (\frac{1}{N}\sum _ {i=1}^{N}\Vert\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert^{2})^{1/2}𝑹 _ {2N,\mathrm{diag}}^{1/2} = O _ {p}(1)\cdot o _ {p}(1) = o _ {p}(1)$, proving $\widehat{\boldsymbol{\Omega}} _ {Z\varepsilon} \xrightarrow{p} \boldsymbol{\Omega} _ {Z\varepsilon}$ and $N\widehat{𝑽} _ {\widehat{\beta}} \xrightarrow{p} 𝑽 _ {\beta}$ (Hansen and Lee (2019, Theorem 9))!

**Note.** Section 17.30 Asymptotic Distribution of Fixed Effects 2SLS Estimator. Source passage: Ch_17/Ch_17.md, lines 1528-1541; manuscript p. 634.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Definition (17.31 fixed effects linear GMM estimator)

**Depends on:** Assumption 17.4, Definition (17.28 fixed effects 2SLS model and estimator)

**Statement.**
Consider the just-identified 2SLS estimator. It solves the equation $\dot{𝒁}^{\prime}(\dot{𝒀}-\dot{𝑿} \beta)=0$. These are sample analogs of the population moment condition $𝔼\left[\dot{𝒁} _ {i}^{\prime}\left(\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \beta\right)\right]=0$. These population conditions hold at the true $\beta$ because $\dot{𝒁}^{\prime} u=𝒁^{\prime} 𝑴 𝑫 u=0$ as $u$ lies in the null space of $𝑫$, and $𝔼\left[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon}\right]=0$ is implied by Assumption 17.4.3.

The population orthogonality conditions hold in the overidentified case as well. In this case an alternative to 2SLS is GMM. Let $\widehat{𝑾}$ be an estimator of $𝑾=𝔼\left[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \dot{𝒁} _ {i}\right]$, for example

$$
    \widehat{𝑾}=\frac{1}{N} \sum _ {i=1}^{N} \dot{𝒁} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝒁} _ {i} \qquad (17.72)
$$

where $\widehat{\boldsymbol{\varepsilon}} _ {i}$ are the 2SLS fixed effects residuals. The GMM fixed effects estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(\dot{𝑿}^{\prime} \dot{𝒁} \widehat{𝑾}^{-1} \dot{𝒁}^{\prime} \dot{𝑿}\right)^{-1}\left(\dot{𝑿}^{\prime} \dot{𝒁} \widehat{𝑾}^{-1} \dot{𝒁}^{\prime} \dot{𝒀}\right) . \qquad (17.73)
$$

**Note (printed slip).** The opening paragraph prints $\text{'}\dot{𝒁}^{\prime} u = 𝒁^{\prime} 𝑴 𝑫 u = 0$ as $u$ lies in the null space of $𝑫$, and $𝔼[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon}] = 0$'; read $\dot{𝒁}^{\prime} 𝑫 u = 𝒁^{\prime} 𝑴 _ {𝑫} 𝑫 u = 0$ (since $𝑫 u$ lies in the null space of $𝑴 _ {𝑫}$) and $𝔼[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}] = 0$.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of (17.72)–(17.73) requires $\widehat{𝑾} \gt 𝟎$ (hence $N \ge \ell$ since $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑾}) \le \min(\ell, N)$, plus preliminary existence of $\widehat{\beta} _ {2\mathrm{sls}}$, i.e. $\dot{𝒁}^{\prime}\dot{𝒁} \gt 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$) and $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$ (making $\dot{𝑿}^{\prime}\dot{𝒁}\widehat{𝑾}^{-1}\dot{𝒁}^{\prime}\dot{𝑿} \gt 𝟎$). Under `Assumption 17.4` plus strict positive definiteness $𝑾 = \boldsymbol{\Omega} _ {Z\varepsilon} = 𝔼[\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime}\dot{𝒁} _ {i}] \gt 𝟎$ (an essential extra hypothesis beyond `Assumption 17.4`! For instance, if an instrument vector contains two variables whose within deviations are collinear on the support of $\boldsymbol{\varepsilon} _ {i} \ne 𝟎$, $𝑾$ is singular even when $𝑸 _ {ZZ} \gt 𝟎$), consistency $\widehat{𝑾} \xrightarrow{p} 𝑾$ (`Definition (17.30 cluster-robust covariance estimator for fixed effects 2SLS)`) and `Theorem 13.4` yield $\sqrt{N}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, (𝑸 _ {ZX}^{\prime}𝑾^{-1}𝑸 _ {ZX})^{-1})$, achieving the semiparametric linear-moment efficiency bound $(𝑸 _ {ZX}^{\prime}𝑾^{-1}𝑸 _ {ZX})^{-1} \le 𝑽 _ {\beta}^{2\mathrm{sls}}$ (Section 13.8) and admitting Hansen's overidentifying restrictions test $J = N(\frac{1}{N}\sum _ {i=1}^{N}\widehat{\boldsymbol{\varepsilon}} _ {i,\mathrm{gmm}}^{\prime}\dot{𝒁} _ {i})\widehat{𝑾}^{-1}(\frac{1}{N}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i,\mathrm{gmm}}) \xrightarrow{d} \chi _ {\ell - k}^{2}$ when $\ell \gt k$ (`Theorem 13.14`).

**Note.** Section 17.31 Linear GMM. Source passage: Ch_17/Ch_17.md, lines 1549-1561; manuscript p. 634.

---

[Previous part](part_07.md) · [Next part](part_09.md)
