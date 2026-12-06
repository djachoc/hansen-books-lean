[Econometrics: records](../README.md) / [`ch17`](README.md)

### Assumption 17.3

**Depends on:** Definition (17.7 fixed effect model), Definition (17.21 selection indicators and unbalanced within operator)

**Regime.** unbalanced panel with T_i >= 2; i.i.d. (varepsilon_i, X_i, s_i) across individuals; strict mean independence E[varepsilon\_{it} &#124; X_i, s_i] = 0 given regressors and selection; positive definite Q_T; finite fourth moments

**Statement.**
**Assumption 17.3**

1. $Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}$ for $i=1, \ldots, N$ with $T _ {i} \geq 2$.
2. The variables $\left(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i}, 𝒔 _ {i}\right), i=1, \ldots, N$, are independent and identically distributed.
3. $𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}, 𝒔 _ {i}\right]=0$.
4. $𝑸 _ {T}=𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]\gt0$.
5. $𝔼\left[\varepsilon _ {i t}^{4}\right]\lt\infty$.
6. $𝔼\left\Vert X _ {i t}\right\Vert^{4}\lt\infty$.

**Note (addendum).** Mathematical completion: Part 3 ($𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, 𝒔 _ {i}] = 0$ for all $t = 1, \dots, T$) is a *joint* strict exogeneity and ignorable-selection (missing-at-random with respect to $\boldsymbol{\varepsilon} _ {i}$) condition (Wooldridge (2019, Eq. 2.2)): crucially, because $u _ {i}$ is eliminated by $𝑴 _ {i}𝟏 _ {T}u _ {i} = 𝟎$ (`Definition (17.21 selection indicators and unbalanced within operator)`), selection $𝒔 _ {i}$ is allowed to depend arbitrarily on both the regressors $𝑿 _ {i}$ and the unobserved individual heterogeneity $u _ {i}$ (e.g., permanent firm exit or attrition driven by time-invariant productivity $u _ {i}$) without inducing selection bias in $\widehat{\beta} _ {\mathrm{fe}}$! By contrast, if selection $s _ {i t}$ responds to past or contemporaneous idiosyncratic shocks $\varepsilon _ {is}$ (for instance, firms drop out of Compustat in period $t = 2$ when $\varepsilon _ {i1} \lt c$), part 3 fails and $𝔼[\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] \ne 𝟎$ renders $\widehat{\beta} _ {\mathrm{fe}}$ inconsistent. Note also two technical weakenings for Lean 4 formalization: (i) $T _ {i} \ge 2$ a.s. in part 1 can be relaxed to $ℙ(T _ {i} \ge 2) \gt 0$ provided part 4 ($𝑸 _ {T} = 𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] \gt 𝟎$) holds, since singleton units with $T _ {i} \le 1$ simply contribute $\dot{𝑿} _ {i} = 𝟎$; and (ii) part 3 can be weakened from conditional mean independence to conditional orthogonality given $𝒔 _ {i}$, $𝔼[X _ {is}\varepsilon _ {it} \mid 𝒔 _ {i}] = 𝟎$ for all $s, t \in \lbrace1, \dots, T\rbrace$ (unconditional orthogonality does not suffice because of the random weight $T _ {i}^{-1}$; since $\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i} = \sum _ {t=1}^{T} s _ {it}X _ {it}\varepsilon _ {it} - T _ {i}^{-1}\mathbb{1}\lbrace T _ {i} \ge 1\rbrace\sum _ {s=1}^{T}\sum _ {t=1}^{T} s _ {is}s _ {it}X _ {is}\varepsilon _ {it}$, which has mean zero under $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, 𝒔 _ {i}] = 0$ and also under $𝔼[X _ {is}\varepsilon _ {it} \mid 𝒔 _ {i}] = 𝟎$).

**Note.** Section 17.21 Asymptotic Distribution for Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 1138-1145; manuscript p. 625.

**Note (references).** (1) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L245-L259)
