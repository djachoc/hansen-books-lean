[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.9 variance comparison of fixed effects and pooled estimators Eq. 17.28)

**Depends on:** Definition (17.4 pooled regression model and estimator), Result (17.9 conditional unbiasedness and variance of fixed effects estimator), Exercise 17.5

**Regime.** fixed effects model with u_i = 0 under strict mean independence (17.18), conditional homoskedasticity (17.25), and serial uncorrelation (17.26)

**Delivers.** Loewner-order inequality V_fe^0 >= V_pool showing efficiency loss from within-demeaning when individual effects are absent

**Statement.**
It is instructive to compare the variances of the fixed-effects and pooled estimators under (17.25)-(17.26) and the assumption that there is no individual-specific effect $u _ {i}=0$. In this case we see that

$$
    𝑽 _ {\mathrm{fe}}^{0}=\sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} \geq \sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}=𝑽 _ {\text {pool }} . \qquad (17.28)
$$

The inequality holds since the demeaned variables $\dot{𝑿} _ {i}$ have reduced variation relative to the original observations $𝑿 _ {i}$. (See Exercise 17.28.) This shows the cost of using fixed effects relative to pooled estimation. The estimation variance increases due to reduced variation in the regressors. This reduction in efficiency is a necessary by-product of the robustness of the estimator to the individual effects $u _ {i}$.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {\varepsilon}^{2}  \qquad (17.25)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i j} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.26)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 17.28.)"

**Note (printed slip).** The pointer '(See Exercise 17.28.)' cites a nonexistent exercise (Chapter 17 ends at Exercise 17.18); Exercise 17.5 asks to show (17.28).

**Note (addendum).** Mathematical completion (omitted proof of Loewner-order variance inequality (17.28)): Assume $u _ {i} \equiv 0$, $\sigma _ {\varepsilon}^{2} \ge 0$, (17.18) and (17.25)–(17.26) conditional on $𝑿$ with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$), and $𝑨 := \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$. Set $𝑩 := \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i}$ and $𝑷 _ {i} := 𝑰 _ {i} - 𝑴 _ {i} = T _ {i}^{-1}𝟏 _ {i}𝟏 _ {i}^{\prime}$. Since each $𝑷 _ {i}$ is symmetric idempotent ($𝑷 _ {i}^{\prime}𝑷 _ {i} = 𝑷 _ {i}$), for every $i = 1, \dots, N$ we have $𝑿 _ {i}^{\prime}𝑿 _ {i} - \dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} = 𝑿 _ {i}^{\prime}(𝑰 _ {i} - 𝑴 _ {i})𝑿 _ {i} = 𝑿 _ {i}^{\prime}𝑷 _ {i}𝑿 _ {i} = (𝑷 _ {i}𝑿 _ {i})^{\prime}(𝑷 _ {i}𝑿 _ {i}) = T _ {i}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \ge 𝟎$. Summing over $i = 1, \dots, N$ gives $𝑩 - 𝑨 = \sum _ {i=1}^{N} T _ {i}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \ge 𝟎$, hence $𝑩 \ge 𝑨 \gt 𝟎$ (so $𝑩$ is automatically symmetric positive definite and invertible). Conjugating $𝑩 - 𝑨 \ge 𝟎$ by the symmetric positive definite square root $𝑨^{-1/2}$ gives $𝑪 := 𝑨^{-1/2}𝑩𝑨^{-1/2} \ge 𝑰 _ {k}$; by the spectral theorem (Horn and Johnson (2012, Corollary 7.7.4(a))), every eigenvalue of $𝑪$ lies in $[1, \infty)$, so every eigenvalue of $𝑪^{-1} = 𝑨^{1/2}𝑩^{-1}𝑨^{1/2}$ lies in $(0, 1]$, giving $𝑰 _ {k} - 𝑨^{1/2}𝑩^{-1}𝑨^{1/2} \ge 𝟎$. Conjugating again by $𝑨^{-1/2}$ yields $𝑨^{-1} - 𝑩^{-1} \ge 𝟎$ (explicitly, by the Woodbury identity with $\overline{𝑿} := 𝑷 _ {𝑫}𝑿$, $𝑨^{-1} - 𝑩^{-1} = 𝑨^{-1}\overline{𝑿}^{\prime}(𝑰 _ {n} + \overline{𝑿}𝑨^{-1}\overline{𝑿}^{\prime})^{-1}\overline{𝑿}𝑨^{-1} \ge 𝟎$), and multiplying by $\sigma _ {\varepsilon}^{2} \ge 0$ establishes (17.28) $𝑽 _ {\mathrm{fe}}^{0} = \sigma _ {\varepsilon}^{2}𝑨^{-1} \ge \sigma _ {\varepsilon}^{2}𝑩^{-1} = 𝑽 _ {\mathrm{pool}}$ (with equality when $\sigma _ {\varepsilon}^{2} \gt 0$ if and only if $\bar{X} _ {i} = 𝟎$ for every $i = 1, \dots, N$).

**Note.** The book defers the proof to Exercise 17.5 (misprinted as Exercise 17.28), which is marked UNVERIFIED (an exercise posed without a solution). Section 17.9 Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 543-549; manuscript p. 612.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dummies.lean#L130-L163)
