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
\boldsymbol{V}_{\mathrm{gls}}=\left(\sum_{i=1}^{n} \boldsymbol{X}_{i}^{\prime} \Omega_{i}^{-1} \boldsymbol{X}_{i}\right)^{-1} \sigma_{\varepsilon}^{2} . \tag{17.11}
$$

$$
\boldsymbol{V}_{\text {pool }}=\left(\sum_{i=1}^{n} \boldsymbol{X}_{i}^{\prime} \boldsymbol{X}_{i}\right)^{-1}\left(\sum_{i=1}^{n} \boldsymbol{X}_{i}^{\prime} \Omega_{i} \boldsymbol{X}_{i}\right)^{-1}\left(\sum_{i=1}^{n} \boldsymbol{X}_{i}^{\prime} \boldsymbol{X}_{i}\right)^{-1} . \tag{17.12}
$$

$$
\boldsymbol{V}_{\text {gls }} \leq \boldsymbol{V}_{\text {pool }} \tag{17.13}
$$

**Note (addendum).** Part (a) asks to show (17.11) and (17.12), but as printed in Section 17.6 both formulas sum over $i = 1, \ldots, n$ instead of $i = 1, \ldots, N$, and (17.12) carries an erroneous inverse exponent $^{-1}$ on its middle factor $\sum_{i=1}^{N} \boldsymbol{X}_{i}^{\prime} \Omega_{i} \boldsymbol{X}_{i}$ while omitting the scalar factor $\sigma_{\varepsilon}^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to the corrections to (17.11) and (17.12) (summing over $i = 1, \dots, N$, removing $^{-1}$ on $\sum_{i=1}^{N}\boldsymbol{X}_{i}^{\prime}\boldsymbol{\Omega}_{i}\boldsymbol{X}_{i}$, and multiplying (17.12) by $\sigma_{\varepsilon}^{2}$), assume $\sigma_{\varepsilon}^{2} > 0$, $\sigma_{u}^{2} \ge 0$, full column rank $\sum_{i=1}^{N}\boldsymbol{X}_{i}^{\prime}\boldsymbol{X}_{i} > \boldsymbol{0}$, and `Assumption 17.1` strengthened to condition on the full-sample regressor matrix $\boldsymbol{X}$ with cross-individual conditional uncorrelatedness $\mathbb{E}[\boldsymbol{e}_{i}\boldsymbol{e}_{j}^{\prime} \mid \boldsymbol{X}] = \boldsymbol{0}$ for all $i \ne j$, interpreting $\le$ in (17.13) in the Loewner positive semidefinite order.

**Note.** Asks for a proof of equations (17.11), (17.12), and Result (17.6 Gauss-Markov efficiency of random effects GLS Eq. 17.13). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2406-2409; manuscript p. 651.

---

### Exercise 17.2

**Depends on:** Definition (17.7 fixed effect model), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.2** Is $\mathbb{E}\left[\varepsilon_{i t} \mid X_{i t}\right]=0$ sufficient for $\widehat{\beta}_{\mathrm{fe}}$ to be unbiased for $\beta$ ? Explain why or why not.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the linear panel model (17.15) with $T_{i} \ge 2$ for at least one individual, $\mathbb{E}\|\boldsymbol{\varepsilon}_{i}\| < \infty$, and $\sum_{i=1}^{N}\dot{\boldsymbol{X}}_{i}^{\prime}\dot{\boldsymbol{X}}_{i} > \boldsymbol{0}$ on the conditioning event when evaluating conditional unbiasedness $\mathbb{E}[\widehat{\beta}_{\mathrm{fe}} \mid \boldsymbol{X}] = \beta$ (plus $\mathbb{E}\|\widehat{\beta}_{\mathrm{fe}}\| < \infty$ if unconditional unbiasedness $\mathbb{E}[\widehat{\beta}_{\mathrm{fe}}] = \beta$ is considered).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2411-2411; manuscript p. 651.

---

### Exercise 17.3

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.3** Show that $\operatorname{var}\left[\dot{X}_{i t}\right] \leq \operatorname{var}\left[X_{i t}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $T_{i} = |S_{i}| \ge 1$ is deterministic (or condition on $S_{i}$) with finite second moments $\mathbb{E}\|X_{it}\|^{2} < \infty$ for all $t \in S_{i}$, interpreting $\le$ in the Loewner positive semidefinite sense when $X_{it} \in \mathbb{R}^{k}$. Note an omitted symmetry/averaging premise: at a *single* fixed period $t \in S_{i}$, the pointwise inequality $\operatorname{var}[\dot{X}_{it}] \le \operatorname{var}[X_{it}]$ requires an exchangeability or equicorrelated-covariance condition across $s \in S_{i}$ (such as $\operatorname{var}[X_{is}] = \boldsymbol{\Sigma}_{X,i}$ and $\operatorname{cov}[X_{is}, X_{ir}] = \boldsymbol{\Gamma}_{X,i}$ for all $s \ne r$ in $S_{i}$), whereas without temporal symmetry the inequality holds unconditionally when summed or averaged across $t \in S_{i}$, i.e. $\sum_{t \in S_{i}}\operatorname{var}[\dot{X}_{it}] \le \sum_{t \in S_{i}}\operatorname{var}[X_{it}]$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2413-2413; manuscript p. 651.

---

### Exercise 17.4

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.4** Show (17.24).

**Referenced equations:**

$$
\boldsymbol{V}_{\mathrm{fe}}=\operatorname{var}\left[\widehat{\beta}_{\mathrm{fe}} \mid \boldsymbol{X}\right]=\left(\sum_{i=1}^{N} \dot{\boldsymbol{X}}_{i}^{\prime} \dot{\boldsymbol{X}}_{i}\right)^{-1}\left(\sum_{i=1}^{N} \dot{\boldsymbol{X}}_{i}^{\prime} \Sigma_{i} \dot{\boldsymbol{X}}_{i}\right)\left(\sum_{i=1}^{N} \dot{\boldsymbol{X}}_{i}^{\prime} \dot{\boldsymbol{X}}_{i}\right)^{-1} . \tag{17.24}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume (17.16) with $T_{i} \ge 1$ ($i = 1, \dots, N$), full within rank $\sum_{i=1}^{N}\dot{\boldsymbol{X}}_{i}^{\prime}\dot{\boldsymbol{X}}_{i} > \boldsymbol{0}$ on the conditioning event, finite conditional second moments $\mathbb{E}[\|\boldsymbol{\varepsilon}_{i}\|^{2} \mid \boldsymbol{X}] < \infty$, and (17.18) together with $\mathbb{E}[\boldsymbol{\varepsilon}_{i}\boldsymbol{\varepsilon}_{i}^{\prime} \mid \boldsymbol{X}] = \boldsymbol{\Sigma}_{i}$ and cross-individual conditional uncorrelatedness $\mathbb{E}[\boldsymbol{\varepsilon}_{i}\boldsymbol{\varepsilon}_{j}^{\prime} \mid \boldsymbol{X}] = \boldsymbol{0}$ ($i \ne j$) given the full-sample regressor matrix $\boldsymbol{X}$.

**Note.** Asks for a derivation of the fixed effects conditional variance formula (17.24). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2415-2415; manuscript p. 651.

---

### Exercise 17.5

**Depends on:** Definition (17.4 pooled regression model and estimator), Result (17.9 conditional unbiasedness and variance of fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.5** Show (17.28).

**Referenced equations:**

$$
\boldsymbol{V}_{\mathrm{fe}}^{0}=\sigma_{\varepsilon}^{2}\left(\sum_{i=1}^{N} \dot{\boldsymbol{X}}_{i}^{\prime} \dot{\boldsymbol{X}}_{i}\right)^{-1} \geq \sigma_{\varepsilon}^{2}\left(\sum_{i=1}^{N} \boldsymbol{X}_{i}^{\prime} \boldsymbol{X}_{i}\right)^{-1}=\boldsymbol{V}_{\text {pool }} . \tag{17.28}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume (17.16) with $u_{i} \equiv 0$ (so $\boldsymbol{V}_{\mathrm{pool}}$ in (17.28) equals $\operatorname{var}[\widehat{\beta}_{\mathrm{pool}} \mid \boldsymbol{X}]$), $\sigma_{\varepsilon}^{2} \ge 0$, $T_{i} \ge 1$, full within rank $\sum_{i=1}^{N}\dot{\boldsymbol{X}}_{i}^{\prime}\dot{\boldsymbol{X}}_{i} > \boldsymbol{0}$, and (17.18), (17.25), (17.26) holding conditional on $\boldsymbol{X}$ with $\mathbb{E}[\boldsymbol{\varepsilon}_{i}\boldsymbol{\varepsilon}_{j}^{\prime} \mid \boldsymbol{X}] = \boldsymbol{0}$ ($i \ne j$), reading $\ge$ in the Loewner positive semidefinite order.

**Note.** Asks for a proof of Result (17.9 variance comparison of fixed effects and pooled estimators Eq. 17.28). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2417-2417; manuscript p. 651.

---

### Exercise 17.6

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.10 first-differencing transformation and differenced estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.6** Show that when $T=2$ the differenced estimator equals the fixed effects estimator.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a balanced two-period panel $S_{i} = \{1, 2\}$ ($T_{i} = 2$ for $i = 1, \dots, N$) and full rank $\sum_{i=1}^{N}\Delta X_{i2}\Delta X_{i2}^{\prime} > \boldsymbol{0}$ (equivalently $\sum_{i=1}^{N}\dot{\boldsymbol{X}}_{i}^{\prime}\dot{\boldsymbol{X}}_{i} > \boldsymbol{0}$, excluding an intercept or time-invariant regressors from $X_{it}$).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2419-2419; manuscript p. 651.

---

### Exercise 17.7

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects), Definition (17.14 between estimator and individual-effect variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.7** In Section 17.14 it is described how to estimate the individual-effect variance $\sigma_{u}^{2}$ using the between residuals. Develop an alternative estimator of $\sigma_{u}^{2}$ only using the fixed effects error variance $\widehat{\sigma}_{\varepsilon}^{2}$ and the levels error variance $\widehat{\sigma}_{e}^{2}=n^{-1} \sum_{i=1}^{N} \sum_{t \in S_{i}} \widehat{e}_{i t}^{2}$ where $\widehat{e}_{i t}=Y_{i t}-X_{i t}^{\prime} \widehat{\beta}_{\mathrm{fe}}$ are computed from the levels variables.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the random-effects error structure `Assumption 17.1` in a zero-intercept specification $Y_{it} = X_{it}^{\prime}\beta + u_{i} + \varepsilon_{it}$ with $\mathbb{E}[u_{i} \mid \boldsymbol{X}] = 0$ (or else include the estimated intercept $\widehat{\alpha}_{\mathrm{fe}}$ from Section 17.16 in $\widehat{e}_{it}$ when $Y_{it}$ has a nonzero grand mean), together with $T_{i} \ge 1$, $n - N - k > 0$, $\sum_{i=1}^{N}\dot{\boldsymbol{X}}_{i}^{\prime}\dot{\boldsymbol{X}}_{i} > \boldsymbol{0}$, cross-individual conditional independence given $\boldsymbol{X}$ (for an unbiased estimator) or i.i.d. individuals with finite fourth moments as $N \to \infty$ (for a consistent method-of-moments estimator), and specify whether nonnegativity $\sigma_{u}^{2} \ge 0$ is enforced by truncation at zero.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2421-2421; manuscript p. 651.

---

### Exercise 17.8

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.8** Verify that $\widehat{\sigma}_{\varepsilon}^{2}$ defined in (17.37) is unbiased for $\sigma_{\varepsilon}^{2}$ under (17.18), (17.25) and (17.26).

**Referenced equations:**

$$
\mathbb{E}\left[\varepsilon_{i t} \mid \boldsymbol{X}_{i}\right]=0 . \tag{17.18}
$$

$$
\begin{aligned}
\mathbb{E}\left[\varepsilon_{i t}^{2} \mid \boldsymbol{X}_{i}\right] & =\sigma_{\varepsilon}^{2}  \tag{17.25}
\end{aligned}
$$

$$
\begin{aligned}
\mathbb{E}\left[\varepsilon_{i j} \varepsilon_{i t} \mid \boldsymbol{X}_{i}\right] & =0 \tag{17.26}
\end{aligned}
$$

$$
\widehat{\sigma}_{\varepsilon}^{2}=\frac{1}{n-N-k} \sum_{i=1}^{n} \sum_{t \in S_{i}} \widehat{\varepsilon}_{i t}^{2}=\frac{1}{n-N-k} \sum_{i=1}^{n} \widehat{\boldsymbol{\varepsilon}}_{i}^{\prime} \widehat{\boldsymbol{\varepsilon}}_{i} . \tag{17.37}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Read upper summation limit $N$ in place of printed $n$ in (17.37), and assume $T_{i} \ge 1$ ($i = 1, \dots, N$), $n - N - k > 0$, $\operatorname{rank}(\dot{\boldsymbol{X}}) = k$ ($\dot{\boldsymbol{X}}^{\prime}\dot{\boldsymbol{X}} > \boldsymbol{0}$), and (17.18), (17.25), (17.26) holding conditional on the full-sample regressor matrix $\boldsymbol{X}$ with cross-individual conditional uncorrelatedness $\mathbb{E}[\boldsymbol{\varepsilon}_{i}\boldsymbol{\varepsilon}_{j}^{\prime} \mid \boldsymbol{X}] = \boldsymbol{0}$ for all $i \ne j$ (plus $\mathbb{P}(\operatorname{rank}(\dot{\boldsymbol{X}}) = k) = 1$ for unconditional unbiasedness).

**Note.** Asks for a proof of Result (17.12 unbiasedness of fixed effects error variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2423-2423; manuscript p. 651.

---

### Exercise 17.9

**Depends on:** Definition (17.10 first-differencing transformation and differenced estimator), Assumption 17.2, Theorem 17.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.9** Develop a version of Theorem 17.2 for the differenced estimator $\widehat{\beta}_{\Delta}$. Can you weaken Assumption 17.2.3? State an appropriate version which is sufficient for asymptotic normality.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a balanced panel (17.15) with $T \ge 2$ fixed as $N \to \infty$, i.i.d. $(\boldsymbol{\varepsilon}_{i}, \boldsymbol{X}_{i})$ across $i = 1, \dots, N$, nonsingularity of the first-differenced population second-moment matrix $\mathbb{E}[\Delta\boldsymbol{X}_{i}^{\prime}\Delta\boldsymbol{X}_{i}] > \boldsymbol{0}$ in place of `Assumption 17.2`.4, and finite fourth moments as in `Assumption 17.2`.5–6 (so the replacement for `Assumption 17.2`.3 need only ensure zero mean of the differenced score $\Delta\boldsymbol{X}_{i}^{\prime}\Delta\boldsymbol{\varepsilon}_{i}$).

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
\mathbb{E}\left[\varepsilon_{i j} \varepsilon_{i t} \mid \boldsymbol{X}_{i}\right] & =0 \tag{17.26}
\end{aligned}
$$

$$
\mathbb{E}\left[\varepsilon_{i t}^{2} \mid \boldsymbol{X}_{i}\right]=\sigma_{i t}^{2} . \tag{17.55}
$$

$$
\mathbb{E}\left[\widehat{\varepsilon}_{i t}^{2} \mid \boldsymbol{X}_{i}\right]=\left(\frac{T-2}{T}\right) \sigma_{i t}^{2}+\frac{\bar{\sigma}_{i}^{2}}{T} \tag{17.57}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): As in the derivation in Section 17.22, assume a balanced panel ($T \ge 1$), idealized within residuals $\widehat{\varepsilon}_{it} = \dot{\varepsilon}_{it} = \varepsilon_{it} - T^{-1}\sum_{j=1}^{T}\varepsilon_{ij}$ evaluated at the true $\beta$, (17.18) $\mathbb{E}[\varepsilon_{it} \mid \boldsymbol{X}_{i}] = 0$, (17.26) $\mathbb{E}[\varepsilon_{ij}\varepsilon_{it} \mid \boldsymbol{X}_{i}] = 0$ for all $j \ne t$, and (17.55) $\mathbb{E}[\varepsilon_{it}^{2} \mid \boldsymbol{X}_{i}] = \sigma_{it}^{2} < \infty$ with $\bar{\sigma}_{i}^{2} := T^{-1}\sum_{j=1}^{T}\sigma_{ij}^{2}$.

**Note.** Asks for a derivation of equation (17.57) used in Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2427-2427; manuscript p. 652.

---

### Exercise 17.11

**Depends on:** Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator), Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.11**

(a) For $\widehat{\sigma}_{i}^{2}$ defined in (17.59) show $\mathbb{E}\left[\widehat{\sigma}_{i}^{2} \mid \boldsymbol{X}_{i}\right]=\bar{\sigma}_{i}^{2}$.
(b) For $\widetilde{\boldsymbol{V}}_{\mathrm{fe}}$ defined in (17.58) show $\mathbb{E}\left[\widetilde{\boldsymbol{V}}_{\mathrm{fe}} \mid \boldsymbol{X}\right]=\boldsymbol{V}_{\mathrm{fe}}$.

**Referenced equations:**

$$
\begin{aligned}
\widetilde{\boldsymbol{V}}_{\mathrm{fe}} & =\left(\frac{T-1}{T-2}\right) \widehat{\boldsymbol{V}}_{\mathrm{fe}}-\frac{1}{T-1} \widehat{\boldsymbol{B}}_{\mathrm{fe}}  \tag{17.58}\\
\widehat{\boldsymbol{B}}_{\mathrm{fe}} & =\left(\dot{\boldsymbol{X}}^{\prime} \dot{\boldsymbol{X}}\right)^{-1}\left(\sum_{i=1}^{N} \dot{\boldsymbol{X}}_{i}^{\prime} \dot{\boldsymbol{X}}_{i} \widehat{\sigma}_{i}^{2}\right)\left(\dot{\boldsymbol{X}}^{\prime} \dot{\boldsymbol{X}}\right)^{-1}
\end{aligned}
$$

$$
\begin{aligned}
\widehat{\sigma}_{i}^{2} & =\frac{1}{T-1} \sum_{t=1}^{T} \widehat{\varepsilon}_{i t}^{2} . \tag{17.59}
\end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Maintain the idealized-residual setup of Section 17.22 ($\widehat{\varepsilon}_{it} = \dot{\varepsilon}_{it}$ evaluated at the true $\beta$, $k = 0$ in $\widehat{\boldsymbol{V}}_{\mathrm{fe}}$, balanced $T > 2$, $\dot{\boldsymbol{X}}^{\prime}\dot{\boldsymbol{X}} > \boldsymbol{0}$, and (17.18), (17.26) for $j \ne t$, (17.55) holding conditional on the full-sample matrix $\boldsymbol{X}$ with $\mathbb{E}[\boldsymbol{\varepsilon}_{i}\boldsymbol{\varepsilon}_{j}^{\prime} \mid \boldsymbol{X}] = \boldsymbol{0}$ for $i \ne j$). **Printed-formula correction for part (b)**: In (17.58), read $-\frac{1}{T - 2}\widehat{\boldsymbol{B}}_{\mathrm{fe}}$ in place of printed $-\frac{1}{T - 1}\widehat{\boldsymbol{B}}_{\mathrm{fe}}$ (matching Stock and Watson (2008, Eq. 6) and the balanced case of (17.60)), as required for exact conditional unbiasedness $\mathbb{E}[\widetilde{\boldsymbol{V}}_{\mathrm{fe}} \mid \boldsymbol{X}] = \boldsymbol{V}_{\mathrm{fe}}$.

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
(c) For $\widetilde{\boldsymbol{V}}_{\mathrm{fe}}$ defined in (17.60) show $\mathbb{E}\left[\widetilde{\boldsymbol{V}}_{\mathrm{fe}} \mid \boldsymbol{X}\right]=\boldsymbol{V}_{\mathrm{fe}}$.

**Referenced equations:**

$$
\begin{aligned}
& \widetilde{\boldsymbol{V}}_{\mathrm{fe}}=\left(\dot{\boldsymbol{X}}^{\prime} \dot{\boldsymbol{X}}\right)^{-1} \widetilde{\Omega}_{\mathrm{fe}}\left(\dot{\boldsymbol{X}}^{\prime} \dot{\boldsymbol{X}}\right)^{-1}  \tag{17.60}\\
& \widetilde{\Omega}_{\mathrm{fe}}=\sum_{i=1}^{N} \sum_{t \in S_{i}} \dot{X}_{i t} \dot{X}_{i t}^{\prime}\left[\left(\frac{T_{i} \widehat{\varepsilon}_{i t}^{2}-\widehat{\sigma}_{i}^{2}}{T_{i}-2}\right) \mathbb{1}\left\{T_{i}>2\right\}+\left(\frac{T_{i} \widehat{\varepsilon}_{i t}^{2}}{T_{i}-1}\right) \mathbb{1}\left\{T_{i}=2\right\}\right]
\end{aligned}
$$

$$
\begin{aligned}
& \mathbb{E}\left[\widehat{\varepsilon}_{i t}^{2} \mid \boldsymbol{X}_{i}\right]=\left(\frac{T_{i}-2}{T_{i}}\right) \sigma_{i t}^{2}+\frac{\bar{\sigma}_{i}^{2}}{T_{i}}  \tag{17.61}
\end{aligned}
$$

$$
\begin{aligned}
& \mathbb{E}\left[\widehat{\sigma}_{i}^{2} \mid \boldsymbol{X}_{i}\right]=\bar{\sigma}_{i}^{2} . \tag{17.62}
\end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Maintain the idealized-residual setup of Section 17.23 on an unbalanced panel with deterministic observation sets $S_{i}$ satisfying $T_{i} = |S_{i}| \ge 2$ for $i = 1, \dots, N$ (or condition on $(\boldsymbol{X}, \boldsymbol{S})$ with $T_{i} \le 1$ units contributing $\boldsymbol{0}$), $\widehat{\varepsilon}_{it} = \dot{\varepsilon}_{it} = \varepsilon_{it} - T_{i}^{-1}\sum_{j \in S_{i}}\varepsilon_{ij}$ evaluated at the true $\beta$, $\dot{\boldsymbol{X}}^{\prime}\dot{\boldsymbol{X}} > \boldsymbol{0}$, and (17.18), (17.26) ($j \ne t$), (17.55) ($\sigma_{it}^{2} < \infty$, $\bar{\sigma}_{i}^{2} := T_{i}^{-1}\sum_{j \in S_{i}}\sigma_{ij}^{2}$) holding conditional on the full-sample regressor matrix $\boldsymbol{X}$ with $\mathbb{E}[\boldsymbol{\varepsilon}_{i}\boldsymbol{\varepsilon}_{j}^{\prime} \mid \boldsymbol{X}] = \boldsymbol{0}$ for $i \ne j$.

**Note.** Asks for a proof of Result (17.23 unbiasedness of unbalanced-panel bias-corrected variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2434-2438; manuscript p. 652.

---

### Exercise 17.13

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.13** Take the fixed effects model $Y_{i t}=X_{i t} \beta_{1}+X_{i t}^{2} \beta_{2}+u_{i}+\varepsilon_{i t}$. A researcher estimates the model by first obtaining the within transformed $\dot{Y}_{i t}$ and $\dot{X}_{i t}$ and then regressing $\dot{Y}_{i t}$ on $\dot{X}_{i t}$ and $\dot{X}_{i t}^{2}$. Is the correct estimation method? If not, describe the correct fixed effects estimator.

**Note (addendum).** Mathematical completion (problem hypotheses): Read "Is this the correct estimation method?" in the problem prompt, and assume $T_{i} \ge 2$ (with $n - N \ge 2$), strict conditional mean independence $\mathbb{E}[\varepsilon_{it} \mid \boldsymbol{X}_{i}] = 0$ (or $\mathbb{E}[X_{is}\varepsilon_{it}] = \mathbb{E}[X_{is}^{2}\varepsilon_{it}] = 0$ for all $s, t \in S_{i}$ with $\mathbb{E}[X_{it}^{4} + \varepsilon_{it}^{2}] < \infty$), and full within rank of the two-column regressor matrix $W_{it} := (X_{it}, X_{it}^{2})^{\prime}$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2440-2440; manuscript p. 652.

---

### Exercise 17.14

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.17 least squares estimators of individual fixed effects), Definition (17.33 Hausman-Taylor model and 2SLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.14** In Section 17.33 verify that in the just-identified case the 2SLS estimator $\widehat{\beta}_{2 \text { sls }}$ simplifies as claimed: $\widehat{\beta}_{1}$ and $\widehat{\beta}_{2}$ are the fixed effects estimator. $\widehat{\gamma}_{1}$ and $\widehat{\gamma}_{2}$ equal the 2SLS estimator from a regression of $\widehat{\boldsymbol{u}}$ on $\boldsymbol{Z}_{1}$ and $\boldsymbol{Z}_{2}$ using $\overline{\boldsymbol{X}}_{1}$ as an instrument for $\boldsymbol{Z}_{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume exact just-identification $k_{1} = \ell_{2}$, full within rank $\dot{\boldsymbol{X}}^{\prime}\dot{\boldsymbol{X}} > \boldsymbol{0}$ for $\dot{\boldsymbol{X}} = [\dot{\boldsymbol{X}}_{1}, \dot{\boldsymbol{X}}_{2}]$, and nonsingularity of the $(\ell_{1} + \ell_{2}) \times (\ell_{1} + \ell_{2})$ cross-product $[\boldsymbol{Z}_{1}, \overline{\boldsymbol{X}}_{1}]^{\prime}[\boldsymbol{Z}_{1}, \boldsymbol{Z}_{2}]$; note that in the matrix notation of Section 17.33, $\widehat{\boldsymbol{u}} = \overline{\boldsymbol{Y}} - \overline{\boldsymbol{X}}_{1}\widehat{\beta}_{1} - \overline{\boldsymbol{X}}_{2}\widehat{\beta}_{2}$, $\boldsymbol{Z}_{1}$, $\boldsymbol{Z}_{2}$, and $\overline{\boldsymbol{X}}_{1}$ are $n$-row observation-stacked matrices (so on unbalanced panels the second-step 2SLS regression runs at the $n$-observation level, equivalently weighting each individual $i$ by $T_{i}$, and reduces to unweighted individual-level 2SLS when the panel is balanced).

**Note.** Asks for a proof of Result (17.33 two-step simplification of just-identified Hausman-Taylor 2SLS estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2442-2442; manuscript p. 652.

---

### Exercise 17.15

**Depends on:** Definition (17.27 two-way error component model and two-way within estimator), Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.15** In this exercise you will replicate and extend the empirical work reported in Arellano and Bond (1991) and Blundell and Bond (1998). Arellano-Bond gathered a dataset of 1031 observations from an unbalanced panel of 140 U.K. companies for 1976-1984 and is in the datafile AB1991 on the textbook webpage. The variables we will be using are log employment $(N)$, log real wages ( $W$ ), and log capital ( $K$ ). See the description file for definitions.

(a) Estimate the panel AR(1) $K_{i t}=\alpha K_{i t-1}+u_{i}+v_{t}+\varepsilon_{i t}$ using Arellano-Bond one-step GMM with clustered standard errors. Note that the model includes year fixed effects.
(b) Re-estimate using Blundell-Bond one-step GMM with clustered standard errors.
(c) Explain the difference in the estimates.

**Note (addendum).** Mathematical completion (problem hypotheses): On the unbalanced `AB1991` panel ($N = 140$ firms, $1976\text{--}1984$), replicability requires specifying the instrument set: following Arellano and Bond (1991) and Blundell and Bond (1998), use all available lagged levels $K_{i,1}, \dots, K_{i,t-2}$ in the first-differenced equations, add $\Delta K_{i,t-1}$ and an intercept in the level equations for part (b), and treat the year fixed effects $v_{t}$ as strictly exogenous instruments in both equations under serially uncorrelated $\varepsilon_{it}$ (plus initial-condition orthogonality (17.101) for part (b)).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2444-2448; manuscript p. 652.

**Note (references).** (1) Arellano, Manuel and Stephen Bond (1991): “Some tests of specification for panel data: Monte Carlo evidence and an application to employment equations,” *Review of Economic Studies*, 58, 277-297. · [DOI 10.2307/2297968](https://doi.org/10.2307/2297968) (2) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)

---

### Exercise 17.16

**Depends on:** Exercise 17.15, Definition 17.1, Definition 17.2, Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.16** This exercise uses the same dataset as the previous question. Blundell and Bond (1998) estimated a dynamic panel regression of log employment $N$ on log real wages $W$ and log capital $K$. The following specification ${ }^{1}$ used the Arellano-Bond one-step estimator, treating $W_{i, t-1}$ and $K_{i, t-1}$ as predetermined.

$$
N_{i t}=\underset{(.0842)}{.7075} N_{i, t-1}-\underset{(.1171)}{.7088} W_{i t}+\underset{(.1113)}{.5000} W_{i, t-1}+\underset{(.1010)}{.4660} K_{i t}-\underset{(.0859)}{.2151} K_{i, t-1} . \tag{17.114}
$$

This equation also included year dummies and the standard errors are clustered.

(a) Estimate (17.114) using the Arellano-Bond one-step estimator treating $W_{i t}$ and $K_{i t}$ as strictly exogenous.
(b) Estimate (17.114) treating $W_{i, t-1}$ and $K_{i, t-1}$ as predetermind to verify the results in (17.114). What is the difference between the estimates treating the regressors as strictly exogenous versus predetermined?
(c) Estimate the equation using the Blundell-Bond one-step systems GMM estimator.
(d) Interpret the coefficient estimates viewing (17.114) as a firm-level labor demand equation.
(e) Describe the impact on the standard errors of the Blundell-Bond estimates in part (c) if you forget to use clustering. (You do not have to list all the standard errors, but describe the magnitude of the impact.)

**Note (addendum).** Mathematical completion (problem hypotheses): Note an essential terminology convention from Blundell and Bond (1998, Table 4, col. 3) needed to replicate (17.114) in part (b): because (17.114) includes *contemporaneous* $(W_{it}, K_{it})$ alongside $(W_{i,t-1}, K_{i,t-1})$, saying "$W_{i,t-1}$ and $K_{i,t-1}$ are predetermined" ($\mathbb{E}[W_{i,t-1-s}\varepsilon_{it}] = \mathbb{E}[K_{i,t-1-s}\varepsilon_{it}] = 0$ for $s \ge 0$) means contemporaneous $(W_{it}, K_{it})$ are treated as **endogenous** with respect to $\varepsilon_{it}$, so GMM instruments in the differenced equation start at lag $t - 2$ ($(N_{i1}, \dots, N_{i,t-2}, W_{i1}, \dots, W_{i,t-2}, K_{i1}, \dots, K_{i,t-2})$, plus differenced year dummies) and level-equation instruments in part (c) use $(\Delta N_{i,t-1}, \Delta W_{i,t-1}, \Delta K_{i,t-1})$ plus an intercept and year dummies (whereas part (a) treats $(W_{it}, K_{it})$ as strictly exogenous, using $(\Delta W_{it}, \Delta W_{i,t-1}, \Delta K_{it}, \Delta K_{i,t-1})$ as standard IV instruments alongside GMM lags $N_{i1}, \dots, N_{i,t-2}$).

**Note.** Footnote 1 cites Blundell and Bond (1998), Table 4, column 3. Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2450-2462; manuscript p. 652-653.

**Note (references).** (1) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)

---

### Exercise 17.17

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.17** Use the datafile Invest1993 on the textbook webpage. You will be estimating the panel AR(1) $D_{i t}=\alpha D_{i, t-1}+u_{i}+\varepsilon_{i t}$ for $D=$ debt $/$ assets (this is debta in the datafile). See the description file for definitions.

(a) Estimate the model using Arellano-Bond twostep GMM with clustered standard errors.
(b) Re-estimate using Blundell-Bond twostep GMM.
(c) Experiment with your results, trying twostep versus onestep, AR(1) versus AR(2), number of lags used as instruments, and classical versus robust standard errors. What makes the most difference for the coefficient estimates? For the standard errors?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of two-step GMM on `Invest1993` ($N = 1962$, $1970\text{--}1991$) requires specifying the baseline lag window for GMM instruments (all available lags $s \ge 2$ vs capped lags such as $2 \le s \le 6$ in Section 17.44, ensuring total moment count $\ell \le N$ so $\widehat{\boldsymbol{\Omega}}_{2}$ is invertible), whether year dummies are included alongside a level-equation intercept in part (b), and absence of serial correlation in $\varepsilon_{it}$ (plus (17.101) in part (b)).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2464-2468; manuscript p. 653.

---

### Exercise 17.18

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition 17.2, Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.18** Use the datafile Invest1993 on the textbook webpage. You will be estimating the model

$$
D_{i t}=\alpha D_{i, t-1}+\beta_{1} I_{i, t-1}+\beta_{2} Q_{i, t-1}+\beta_{3} C F_{i, t-1}+u_{i}+\varepsilon_{i t} .
$$

The variables are debta, inva, vala, and cfa in the datafile. See the description file for definitions.

(a) Estimate the above regression using Arellano-Bond two-step GMM with clustered standard errors treating all regressors as predetermined.
(b) Re-estimate using Blundell-Bond two-step GMM treating all regressors as predetermined.
(c) Experiment with your results, trying two-step versus one-step, number of lags used as instruments, and classical versus robust standard errors. What makes the most difference for the coefficient estimates? For the standard errors?

**Note (addendum).** Mathematical completion (problem hypotheses): Because the regressors $(I_{i,t-1}, Q_{i,t-1}, CF_{i,t-1})$ in the structural equation are already lagged one period relative to $D_{it}$, treating $(I_{i,t-1}, Q_{i,t-1}, CF_{i,t-1})$ as predetermined (`Definition 17.2`, $\mathbb{E}[X_{i,t-1-s}\varepsilon_{it}] = \boldsymbol{0}$ for $s \ge 0$) makes $(D_{i,t-2}, I_{i,t-2}, Q_{i,t-2}, CF_{i,t-2})$ and deeper lags valid instruments in the differenced equation (17.99) and $(\Delta D_{i,t-1}, \Delta I_{i,t-1}, \Delta Q_{i,t-1}, \Delta CF_{i,t-1})$ (plus an intercept) valid instruments in the level equation (17.103)–(17.104), requiring $\ell \le N$ for nonsingularity of the two-step weight matrix $\widehat{\boldsymbol{\Omega}}_{2}$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2470-2480; manuscript p. 653.
