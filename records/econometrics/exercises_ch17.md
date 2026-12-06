<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch17.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 18 entries (18 Exercise); 18 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 17.1

**Depends on:** Assumption 17.1, Definition (17.4 pooled regression model and estimator), Definition (17.6 random effects GLS estimator and cluster-robust variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.1**

(a) Show (17.11) and (17.12).
(b) Show (17.13).

**Referenced equations:**

$$
    𝑽 _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1} \sigma _ {\varepsilon}^{2} . \qquad (17.11)
$$

$$
    𝑽 _ {\text {pool }}=\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \Omega _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1} . \qquad (17.12)
$$

$$
    𝑽 _ {\text {gls }} \leq 𝑽 _ {\text {pool }} \qquad (17.13)
$$

**Note (addendum).** Part (a) asks to show (17.11) and (17.12), but as printed in Section 17.6 both formulas sum over $i = 1, \ldots, n$ instead of $i = 1, \ldots, N$, and (17.12) carries an erroneous inverse exponent $^{-1}$ on its middle factor $\sum _ {i=1}^{N} 𝑿 _ {i}^{\prime} \Omega _ {i} 𝑿 _ {i}$ while omitting the scalar factor $\sigma _ {\varepsilon}^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to the corrections to (17.11) and (17.12) (summing over $i = 1, \dots, N$, removing $^{-1}$ on $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}𝑿 _ {i}$, and multiplying (17.12) by $\sigma _ {\varepsilon}^{2}$), assume $\sigma _ {\varepsilon}^{2} \gt 0$, $\sigma _ {u}^{2} \ge 0$, full column rank $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} \gt 𝟎$, and `Assumption 17.1` strengthened to condition on the full-sample regressor matrix $𝑿$ with cross-individual conditional uncorrelatedness $𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿] = 𝟎$ for all $i \ne j$, interpreting $\le$ in (17.13) in the Loewner positive semidefinite order.

**Note.** Asks for a proof of equations (17.11), (17.12), and Result (17.6 Gauss-Markov efficiency of random effects GLS Eq. 17.13). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2406-2409; manuscript p. 651.

---

### Exercise 17.2

**Depends on:** Definition (17.7 fixed effect model), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.2** Is $𝔼\left[\varepsilon _ {i t} \mid X _ {i t}\right]=0$ sufficient for $\widehat{\beta} _ {\mathrm{fe}}$ to be unbiased for $\beta$ ? Explain why or why not.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the linear panel model (17.15) with $T _ {i} \ge 2$ for at least one individual, $𝔼\Vert\boldsymbol{\varepsilon} _ {i}\Vert \lt \infty$, and $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$ on the conditioning event when evaluating conditional unbiasedness $𝔼[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿] = \beta$ (plus $𝔼\Vert\widehat{\beta} _ {\mathrm{fe}}\Vert \lt \infty$ if unconditional unbiasedness $𝔼[\widehat{\beta} _ {\mathrm{fe}}] = \beta$ is considered).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2411-2411; manuscript p. 651.

---

### Exercise 17.3

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.3** Show that $\mathop{\mathrm{var}}\nolimits\left[\dot{X} _ {i t}\right] \leq \mathop{\mathrm{var}}\nolimits\left[X _ {i t}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $T _ {i} = \vert S _ {i}\vert \ge 1$ is deterministic (or condition on $S _ {i}$) with finite second moments $𝔼\Vert X _ {it}\Vert^{2} \lt \infty$ for all $t \in S _ {i}$, interpreting $\le$ in the Loewner positive semidefinite sense when $X _ {it} \in ℝ^{k}$. Note an omitted symmetry/averaging premise: at a *single* fixed period $t \in S _ {i}$, the pointwise inequality $\mathop{\mathrm{var}}\nolimits[\dot{X} _ {it}] \le \mathop{\mathrm{var}}\nolimits[X _ {it}]$ requires an exchangeability or equicorrelated-covariance condition across $s \in S _ {i}$ (such as $\mathop{\mathrm{var}}\nolimits[X _ {is}] = \boldsymbol{\Sigma} _ {X,i}$ and $\mathop{\mathrm{cov}}\nolimits[X _ {is}, X _ {ir}] = \boldsymbol{\Gamma} _ {X,i}$ for all $s \ne r$ in $S _ {i}$), whereas without temporal symmetry the inequality holds unconditionally when summed or averaged across $t \in S _ {i}$, i.e. $\sum _ {t \in S _ {i}}\mathop{\mathrm{var}}\nolimits[\dot{X} _ {it}] \le \sum _ {t \in S _ {i}}\mathop{\mathrm{var}}\nolimits[X _ {it}]$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2413-2413; manuscript p. 651.

---

### Exercise 17.4

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.4** Show (17.24).

**Referenced equations:**

$$
    𝑽 _ {\mathrm{fe}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \Sigma _ {i} \dot{𝑿} _ {i}\right)\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.24)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume (17.16) with $T _ {i} \ge 1$ ($i = 1, \dots, N$), full within rank $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$ on the conditioning event, finite conditional second moments $𝔼[\Vert\boldsymbol{\varepsilon} _ {i}\Vert^{2} \mid 𝑿] \lt \infty$, and (17.18) together with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} _ {i}$ and cross-individual conditional uncorrelatedness $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$) given the full-sample regressor matrix $𝑿$.

**Note.** Asks for a derivation of the fixed effects conditional variance formula (17.24). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2415-2415; manuscript p. 651.

---

### Exercise 17.5

**Depends on:** Definition (17.4 pooled regression model and estimator), Result (17.9 conditional unbiasedness and variance of fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.5** Show (17.28).

**Referenced equations:**

$$
    𝑽 _ {\mathrm{fe}}^{0}=\sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} \geq \sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}=𝑽 _ {\text {pool }} . \qquad (17.28)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume (17.16) with $u _ {i} \equiv 0$ (so $𝑽 _ {\mathrm{pool}}$ in (17.28) equals $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿]$), $\sigma _ {\varepsilon}^{2} \ge 0$, $T _ {i} \ge 1$, full within rank $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, and (17.18), (17.25), (17.26) holding conditional on $𝑿$ with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$), reading $\ge$ in the Loewner positive semidefinite order.

**Note.** Asks for a proof of Result (17.9 variance comparison of fixed effects and pooled estimators Eq. 17.28). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2417-2417; manuscript p. 651.

---

### Exercise 17.6

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.10 first-differencing transformation and differenced estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.6** Show that when $T=2$ the differenced estimator equals the fixed effects estimator.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a balanced two-period panel $S _ {i} = \lbrace1, 2\rbrace$ ($T _ {i} = 2$ for $i = 1, \dots, N$) and full rank $\sum _ {i=1}^{N}\Delta X _ {i2}\Delta X _ {i2}^{\prime} \gt 𝟎$ (equivalently $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, excluding an intercept or time-invariant regressors from $X _ {i t}$).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2419-2419; manuscript p. 651.

---

### Exercise 17.7

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects), Definition (17.14 between estimator and individual-effect variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.7** In Section 17.14 it is described how to estimate the individual-effect variance $\sigma _ {u}^{2}$ using the between residuals. Develop an alternative estimator of $\sigma _ {u}^{2}$ only using the fixed effects error variance $\widehat{\sigma} _ {\varepsilon}^{2}$ and the levels error variance $\widehat{\sigma} _ {e}^{2}=n^{-1} \sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \widehat{e} _ {i t}^{2}$ where $\widehat{e} _ {i t}=Y _ {i t}-X _ {i t}^{\prime} \widehat{\beta} _ {\mathrm{fe}}$ are computed from the levels variables.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the random-effects error structure `Assumption 17.1` in a zero-intercept specification $Y _ {it} = X _ {it}^{\prime}\beta + u _ {i} + \varepsilon _ {it}$ with $𝔼[u _ {i} \mid 𝑿] = 0$ (or else include the estimated intercept $\widehat{\alpha} _ {\mathrm{fe}}$ from Section 17.16 in $\widehat{e} _ {it}$ when $Y _ {i t}$ has a nonzero grand mean), together with $T _ {i} \ge 1$, $n - N - k \gt 0$, $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, cross-individual conditional independence given $𝑿$ (for an unbiased estimator) or i.i.d. individuals with finite fourth moments as $N \to \infty$ (for a consistent method-of-moments estimator), and specify whether nonnegativity $\sigma _ {u}^{2} \ge 0$ is enforced by truncation at zero.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2421-2421; manuscript p. 651.

---

### Exercise 17.8

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.8** Verify that $\widehat{\sigma} _ {\varepsilon}^{2}$ defined in (17.37) is unbiased for $\sigma _ {\varepsilon}^{2}$ under (17.18), (17.25) and (17.26).

**Referenced equations:**

$$
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.18)
$$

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

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Read upper summation limit $N$ in place of printed $n$ in (17.37), and assume $T _ {i} \ge 1$ ($i = 1, \dots, N$), $n - N - k \gt 0$, $\mathop{\mathrm{rank}}\nolimits(\dot{𝑿}) = k$ ($\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$), and (17.18), (17.25), (17.26) holding conditional on the full-sample regressor matrix $𝑿$ with cross-individual conditional uncorrelatedness $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ for all $i \ne j$ (plus $ℙ(\mathop{\mathrm{rank}}\nolimits(\dot{𝑿}) = k) = 1$ for unconditional unbiasedness).

**Note.** Asks for a proof of Result (17.12 unbiasedness of fixed effects error variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2423-2423; manuscript p. 651.

---

### Exercise 17.9

**Depends on:** Definition (17.10 first-differencing transformation and differenced estimator), Assumption 17.2, Theorem 17.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.9** Develop a version of Theorem 17.2 for the differenced estimator $\widehat{\beta} _ {\Delta}$. Can you weaken Assumption 17.2.3? State an appropriate version which is sufficient for asymptotic normality.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a balanced panel (17.15) with $T \ge 2$ fixed as $N \to \infty$, i.i.d. $(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i})$ across $i = 1, \dots, N$, nonsingularity of the first-differenced population second-moment matrix $𝔼[\Delta 𝑿 _ {i}^{\prime}\Delta 𝑿 _ {i}] \gt 𝟎$ in place of `Assumption 17.2`.4, and finite fourth moments as in `Assumption 17.2`.5–6 (so the replacement for `Assumption 17.2`.3 need only ensure zero mean of the differenced score $\Delta 𝑿 _ {i}^{\prime}\Delta\boldsymbol{\varepsilon} _ {i}$).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2425-2425; manuscript p. 652.

---

### Exercise 17.10

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.10** Show (17.57).

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i j} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.26)
    \end{aligned}
$$

$$
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right]=\sigma _ {i t}^{2} . \qquad (17.55)
$$

$$
    𝔼\left[\widehat{\varepsilon} _ {i t}^{2} \mid 𝑿 _ {i}\right]=\left(\frac{T-2}{T}\right) \sigma _ {i t}^{2}+\frac{\bar{\sigma} _ {i}^{2}}{T} \qquad (17.57)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): As in the derivation in Section 17.22, assume a balanced panel ($T \ge 1$), idealized within residuals $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it} = \varepsilon _ {it} - T^{-1}\sum _ {j=1}^{T}\varepsilon _ {ij}$ evaluated at the true $\beta$, (17.18) $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$, (17.26) $𝔼[\varepsilon _ {ij}\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ for all $j \ne t$, and (17.55) $𝔼[\varepsilon _ {it}^{2} \mid 𝑿 _ {i}] = \sigma _ {it}^{2} \lt \infty$ with $\bar{\sigma} _ {i}^{2} := T^{-1}\sum _ {j=1}^{T}\sigma _ {ij}^{2}$.

**Note.** Asks for a derivation of equation (17.57) used in Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2427-2427; manuscript p. 652.

---

### Exercise 17.11

**Depends on:** Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator), Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.11**

(a) For $\widehat{\sigma} _ {i}^{2}$ defined in (17.59) show $𝔼\left[\widehat{\sigma} _ {i}^{2} \mid 𝑿 _ {i}\right]=\bar{\sigma} _ {i}^{2}$.
(b) For $\widetilde{𝑽} _ {\mathrm{fe}}$ defined in (17.58) show $𝔼\left[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿\right]=𝑽 _ {\mathrm{fe}}$.

**Referenced equations:**

$$
    \begin{aligned}
    \widetilde{𝑽} _ {\mathrm{fe}} & =\left(\frac{T-1}{T-2}\right) \widehat{𝑽} _ {\mathrm{fe}}-\frac{1}{T-1} \widehat{𝑩} _ {\mathrm{fe}}  \qquad (17.58)\cr
    \widehat{𝑩} _ {\mathrm{fe}} & =\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i} \widehat{\sigma} _ {i}^{2}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\sigma} _ {i}^{2} & =\frac{1}{T-1} \sum _ {t=1}^{T} \widehat{\varepsilon} _ {i t}^{2} . \qquad (17.59)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Maintain the idealized-residual setup of Section 17.22 ($\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it}$ evaluated at the true $\beta$, $k = 0$ in $\widehat{𝑽} _ {\mathrm{fe}}$, balanced $T \gt 2$, $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$, and (17.18), (17.26) for $j \ne t$, (17.55) holding conditional on the full-sample matrix $𝑿$ with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ for $i \ne j$). **Printed-formula correction for part (b)**: In (17.58), read $-\frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}}$ in place of printed $-\frac{1}{T - 1}\widehat{𝑩} _ {\mathrm{fe}}$ (matching Stock and Watson (2008, Eq. 6) and the balanced case of (17.60)), as required for exact conditional unbiasedness $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$.

**Note.** Asks for a proof of Result (17.22 unbiasedness of Stock-Watson variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2429-2432; manuscript p. 652.

**Note (references).** (1) Stock, James H. and Mark W. Watson (2008): “Heteroskedasticity-robust standard errors for fixed effects panel data regression,” *Econometrica*, 76, 155-174. · [DOI 10.1111/j.0012-9682.2008.00821.x](https://doi.org/10.1111/j.0012-9682.2008.00821.x)

---

### Exercise 17.12

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.23 unbalanced-panel bias-corrected heteroskedasticity-robust variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.12**

(a) Show (17.61).
(b) Show (17.62).
(c) For $\widetilde{𝑽} _ {\mathrm{fe}}$ defined in (17.60) show $𝔼\left[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿\right]=𝑽 _ {\mathrm{fe}}$.

**Referenced equations:**

$$
    \begin{aligned}
    & \widetilde{𝑽} _ {\mathrm{fe}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \widetilde{\Omega} _ {\mathrm{fe}}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}  \qquad (17.60)\cr
    & \widetilde{\Omega} _ {\mathrm{fe}}=\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\left[\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}-\widehat{\sigma} _ {i}^{2}}{T _ {i}-2}\right) \mathbb{1}\left\lbrace T _ {i}\gt2\right\rbrace+\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}}{T _ {i}-1}\right) \mathbb{1}\left\lbrace T _ {i}=2\right\rbrace\right]
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝔼\left[\widehat{\varepsilon} _ {i t}^{2} \mid 𝑿 _ {i}\right]=\left(\frac{T _ {i}-2}{T _ {i}}\right) \sigma _ {i t}^{2}+\frac{\bar{\sigma} _ {i}^{2}}{T _ {i}}  \qquad (17.61)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝔼\left[\widehat{\sigma} _ {i}^{2} \mid 𝑿 _ {i}\right]=\bar{\sigma} _ {i}^{2} . \qquad (17.62)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Maintain the idealized-residual setup of Section 17.23 on an unbalanced panel with deterministic observation sets $S _ {i}$ satisfying $T _ {i} = \vert S _ {i}\vert \ge 2$ for $i = 1, \dots, N$ (or condition on $(𝑿, 𝑺)$ with $T _ {i} \le 1$ units contributing $𝟎$), $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it} = \varepsilon _ {it} - T _ {i}^{-1}\sum _ {j \in S _ {i}}\varepsilon _ {ij}$ evaluated at the true $\beta$, $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$, and (17.18), (17.26) ($j \ne t$), (17.55) ($\sigma _ {it}^{2} \lt \infty$, $\bar{\sigma} _ {i}^{2} := T _ {i}^{-1}\sum _ {j \in S _ {i}}\sigma _ {ij}^{2}$) holding conditional on the full-sample regressor matrix $𝑿$ with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ for $i \ne j$.

**Note.** Asks for a proof of Result (17.23 unbiasedness of unbalanced-panel bias-corrected variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2434-2438; manuscript p. 652.

---

### Exercise 17.13

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.13** Take the fixed effects model $Y _ {i t}=X _ {i t} \beta _ {1}+X _ {i t}^{2} \beta _ {2}+u _ {i}+\varepsilon _ {i t}$. A researcher estimates the model by first obtaining the within transformed $\dot{Y} _ {i t}$ and $\dot{X} _ {i t}$ and then regressing $\dot{Y} _ {i t}$ on $\dot{X} _ {i t}$ and $\dot{X} _ {i t}^{2}$. Is the correct estimation method? If not, describe the correct fixed effects estimator.

**Note (addendum).** Mathematical completion (problem hypotheses): Read "Is this the correct estimation method?" in the problem prompt, and assume $T _ {i} \ge 2$ (with $n - N \ge 2$), strict conditional mean independence $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ (or $𝔼[X _ {is}\varepsilon _ {it}] = 𝔼[X _ {is}^{2}\varepsilon _ {it}] = 0$ for all $s, t \in S _ {i}$ with $𝔼[X _ {it}^{4} + \varepsilon _ {it}^{2}] \lt \infty$), and full within rank of the two-column regressor matrix $W _ {it} := (X _ {it}, X _ {it}^{2})^{\prime}$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2440-2440; manuscript p. 652.

---

### Exercise 17.14

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.17 least squares estimators of individual fixed effects), Definition (17.33 Hausman-Taylor model and 2SLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.14** In Section 17.33 verify that in the just-identified case the 2SLS estimator $\widehat{\beta} _ {2 \text { sls }}$ simplifies as claimed: $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are the fixed effects estimator. $\widehat{\gamma} _ {1}$ and $\widehat{\gamma} _ {2}$ equal the 2SLS estimator from a regression of $\widehat{𝒖}$ on $𝒁 _ {1}$ and $𝒁 _ {2}$ using $\overline{𝑿} _ {1}$ as an instrument for $𝒁 _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume exact just-identification $k _ {1} = \ell _ {2}$, full within rank $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$ for $\dot{𝑿} = [\dot{𝑿} _ {1}, \dot{𝑿} _ {2}]$, and nonsingularity of the $(\ell _ {1} + \ell _ {2}) \times (\ell _ {1} + \ell _ {2})$ cross-product $[𝒁 _ {1}, \overline{𝑿} _ {1}]^{\prime}[𝒁 _ {1}, 𝒁 _ {2}]$; note that in the matrix notation of Section 17.33, $\widehat{𝒖} = \overline{𝒀} - \overline{𝑿} _ {1}\widehat{\beta} _ {1} - \overline{𝑿} _ {2}\widehat{\beta} _ {2}$, $𝒁 _ {1}$, $𝒁 _ {2}$, and $\overline{𝑿} _ {1}$ are $n$-row observation-stacked matrices (so on unbalanced panels the second-step 2SLS regression runs at the $n$-observation level, equivalently weighting each individual $i$ by $T _ {i}$, and reduces to unweighted individual-level 2SLS when the panel is balanced).

**Note.** Asks for a proof of Result (17.33 two-step simplification of just-identified Hausman-Taylor 2SLS estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2442-2442; manuscript p. 652.

---

### Exercise 17.15

**Depends on:** Definition (17.27 two-way error component model and two-way within estimator), Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.15** In this exercise you will replicate and extend the empirical work reported in Arellano and Bond (1991) and Blundell and Bond (1998). Arellano-Bond gathered a dataset of 1031 observations from an unbalanced panel of 140 U.K. companies for 1976-1984 and is in the datafile AB1991 on the textbook webpage. The variables we will be using are log employment $(N)$, log real wages ( $W$ ), and log capital ( $K$ ). See the description file for definitions.

(a) Estimate the panel AR(1) $K _ {i t}=\alpha K _ {i t-1}+u _ {i}+v _ {t}+\varepsilon _ {i t}$ using Arellano-Bond one-step GMM with clustered standard errors. Note that the model includes year fixed effects.
(b) Re-estimate using Blundell-Bond one-step GMM with clustered standard errors.
(c) Explain the difference in the estimates.

**Note (addendum).** Mathematical completion (problem hypotheses): On the unbalanced `AB1991` panel ($N = 140$ firms, $1976\text{--}1984$), replicability requires specifying the instrument set: following Arellano and Bond (1991) and Blundell and Bond (1998), use all available lagged levels $K _ {i,1}, \dots, K _ {i,t-2}$ in the first-differenced equations, add $\Delta K _ {i,t-1}$ and an intercept in the level equations for part (b), and treat the year fixed effects $v _ {t}$ as strictly exogenous instruments in both equations under serially uncorrelated $\varepsilon _ {it}$ (plus initial-condition orthogonality (17.101) for part (b)).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2444-2448; manuscript p. 652.

**Note (references).** (1) Arellano, Manuel and Stephen Bond (1991): “Some tests of specification for panel data: Monte Carlo evidence and an application to employment equations,” *Review of Economic Studies*, 58, 277-297. · [DOI 10.2307/2297968](https://doi.org/10.2307/2297968) (2) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)

---

### Exercise 17.16

**Depends on:** Exercise 17.15, Definition 17.1, Definition 17.2, Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.16** This exercise uses the same dataset as the previous question. Blundell and Bond (1998) estimated a dynamic panel regression of log employment $N$ on log real wages $W$ and log capital $K$. The following specification ${ }^{1}$ used the Arellano-Bond one-step estimator, treating $W _ {i, t-1}$ and $K _ {i, t-1}$ as predetermined.

$$
    N _ {i t}=\underset{(.0842)}{.7075} N _ {i, t-1}-\underset{(.1171)}{.7088} W _ {i t}+\underset{(.1113)}{.5000} W _ {i, t-1}+\underset{(.1010)}{.4660} K _ {i t}-\underset{(.0859)}{.2151} K _ {i, t-1} . \qquad (17.114)
$$

This equation also included year dummies and the standard errors are clustered.

(a) Estimate (17.114) using the Arellano-Bond one-step estimator treating $W _ {i t}$ and $K _ {i t}$ as strictly exogenous.
(b) Estimate (17.114) treating $W _ {i, t-1}$ and $K _ {i, t-1}$ as predetermind to verify the results in (17.114). What is the difference between the estimates treating the regressors as strictly exogenous versus predetermined?
(c) Estimate the equation using the Blundell-Bond one-step systems GMM estimator.
(d) Interpret the coefficient estimates viewing (17.114) as a firm-level labor demand equation.
(e) Describe the impact on the standard errors of the Blundell-Bond estimates in part (c) if you forget to use clustering. (You do not have to list all the standard errors, but describe the magnitude of the impact.)

**Note (addendum).** Mathematical completion (problem hypotheses): Note an essential terminology convention from Blundell and Bond (1998, Table 4, col. 3) needed to replicate (17.114) in part (b): because (17.114) includes *contemporaneous* $(W _ {i t}, K _ {i t})$ alongside $(W _ {i,t-1}, K _ {i,t-1})$, saying $\text{"}W _ {i,t-1}$ and $K _ {i,t-1}$ are predetermined" ($𝔼[W _ {i,t-1-s}\varepsilon _ {it}] = 𝔼[K _ {i,t-1-s}\varepsilon _ {it}] = 0$ for $s \ge 0$) means contemporaneous $(W _ {i t}, K _ {i t})$ are treated as **endogenous** with respect to $\varepsilon _ {it}$, so GMM instruments in the differenced equation start at lag $t - 2$ ($(N _ {i1}, \dots, N _ {i,t-2}, W _ {i1}, \dots, W _ {i,t-2}, K _ {i1}, \dots, K _ {i,t-2})$, plus differenced year dummies) and level-equation instruments in part (c) use $(\Delta N _ {i,t-1}, \Delta W _ {i,t-1}, \Delta K _ {i,t-1})$ plus an intercept and year dummies (whereas part (a) treats $(W _ {i t}, K _ {i t})$ as strictly exogenous, using $(\Delta W _ {it}, \Delta W _ {i,t-1}, \Delta K _ {it}, \Delta K _ {i,t-1})$ as standard IV instruments alongside GMM lags $N _ {i1}, \dots, N _ {i,t-2}$).

**Note.** Footnote 1 cites Blundell and Bond (1998), Table 4, column 3. Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2450-2462; manuscript p. 652-653.

**Note (references).** (1) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)

---

### Exercise 17.17

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.17** Use the datafile Invest1993 on the textbook webpage. You will be estimating the panel AR(1) $D _ {i t}=\alpha D _ {i, t-1}+u _ {i}+\varepsilon _ {i t}$ for $D=$ debt $/$ assets (this is debta in the datafile). See the description file for definitions.

(a) Estimate the model using Arellano-Bond twostep GMM with clustered standard errors.
(b) Re-estimate using Blundell-Bond twostep GMM.
(c) Experiment with your results, trying twostep versus onestep, AR(1) versus AR(2), number of lags used as instruments, and classical versus robust standard errors. What makes the most difference for the coefficient estimates? For the standard errors?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of two-step GMM on `Invest1993` ($N = 1962$, $1970\text{--}1991$) requires specifying the baseline lag window for GMM instruments (all available lags $s \ge 2$ vs capped lags such as $2 \le s \le 6$ in Section 17.44, ensuring total moment count $\ell \le N$ so $\widehat{\boldsymbol{\Omega}} _ {2}$ is invertible), whether year dummies are included alongside a level-equation intercept in part (b), and absence of serial correlation in $\varepsilon _ {it}$ (plus (17.101) in part (b)).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2464-2468; manuscript p. 653.

---

### Exercise 17.18

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition 17.2, Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.18** Use the datafile Invest1993 on the textbook webpage. You will be estimating the model

$$
    D _ {i t}=\alpha D _ {i, t-1}+\beta _ {1} I _ {i, t-1}+\beta _ {2} Q _ {i, t-1}+\beta _ {3} C F _ {i, t-1}+u _ {i}+\varepsilon _ {i t} .
$$

The variables are debta, inva, vala, and cfa in the datafile. See the description file for definitions.

(a) Estimate the above regression using Arellano-Bond two-step GMM with clustered standard errors treating all regressors as predetermined.
(b) Re-estimate using Blundell-Bond two-step GMM treating all regressors as predetermined.
(c) Experiment with your results, trying two-step versus one-step, number of lags used as instruments, and classical versus robust standard errors. What makes the most difference for the coefficient estimates? For the standard errors?

**Note (addendum).** Mathematical completion (problem hypotheses): Because the regressors $(I _ {i,t-1}, Q _ {i,t-1}, C F _ {i,t-1})$ in the structural equation are already lagged one period relative to $D _ {i t}$, treating $(I _ {i,t-1}, Q _ {i,t-1}, C F _ {i,t-1})$ as predetermined (`Definition 17.2`, $𝔼[X _ {i,t-1-s}\varepsilon _ {it}] = 𝟎$ for $s \ge 0$) makes $(D _ {i,t-2}, I _ {i,t-2}, Q _ {i,t-2}, C F _ {i,t-2})$ and deeper lags valid instruments in the differenced equation (17.99) and $(\Delta D _ {i,t-1}, \Delta I _ {i,t-1}, \Delta Q _ {i,t-1}, \Delta CF _ {i,t-1})$ (plus an intercept) valid instruments in the level equation (17.103)–(17.104), requiring $\ell \le N$ for nonsingularity of the two-step weight matrix $\widehat{\boldsymbol{\Omega}} _ {2}$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2470-2480; manuscript p. 653.
