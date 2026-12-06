<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch13.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 28 entries (28 Exercise); 28 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 13.1

**Depends on:** Definition (13.3 method of moments estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.1** Take the model

$$
\begin{aligned}
Y & =X^{\prime} \beta+e \\
\mathbb{E}[X e] & =0 \\
e^{2} & =Z^{\prime} \gamma+\eta \\
\mathbb{E}[Z \eta] & =0 .
\end{aligned}
$$

Find the method of moments estimators $(\widehat{\beta}, \widehat{\gamma})$ for $(\beta, \gamma)$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the population moments to be finite and the sample method-of-moments estimators $(\widehat{\beta}, \widehat{\gamma})$ on an $n$-observation sample $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ ($X_{i} \in \mathbb{R}^{k}$, $Z_{i} \in \mathbb{R}^{\ell}$) to exist uniquely in closed form, assume $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}\|X\|^{4} < \infty$, $\mathbb{E}\|Z\|^{2} < \infty$, $\mathbb{E}[|\eta|\|Z\|] < \infty$, and sample design nonsingularity $\det(\sum_{i=1}^{n}X_{i}X_{i}^{\prime}) \ne 0$ and $\det(\sum_{i=1}^{n}Z_{i}Z_{i}^{\prime}) \ne 0$ ($n \ge \max(k, \ell)$, with $\mathbb{E}[XX^{\prime}] > 0$ and $\mathbb{E}[ZZ^{\prime}] > 0$ in the population).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1007-1018; manuscript p. 437.

---

### Exercise 13.2

**Depends on:** Definition 13.1, Theorem 13.1, Theorem 13.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.2** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid Z]=0$. Let $\widehat{\beta}_{\text {gmm }}$ be the GMM estimator using the weight matrix $\boldsymbol{W}_{n}=\left(\boldsymbol{Z}^{\prime} \boldsymbol{Z}\right)^{-1}$. Under the assumption $\mathbb{E}\left[e^{2} \mid Z\right]=\sigma^{2}$ show that

$$
\sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{~N}\left(0, \sigma^{2}\left(\boldsymbol{Q}^{\prime} \boldsymbol{M}^{-1} \boldsymbol{Q}\right)^{-1}\right)
$$

where $\boldsymbol{Q}=\mathbb{E}\left[Z X^{\prime}\right]$ and $\boldsymbol{M}=\mathbb{E}\left[Z Z^{\prime}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Reading $\widehat{\beta}$ in the display as $\widehat{\beta}_{\mathrm{gmm}}$, assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ ($Y_{i} \in \mathbb{R}$, $X_{i} \in \mathbb{R}^{k}$, $Z_{i} \in \mathbb{R}^{\ell}$ with $\ell \ge k$) are i.i.d. with $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}\|X\|^{2} < \infty$, $\mathbb{E}\|Z\|^{2} < \infty$ (because $\mathbb{E}[e^{2} \mid Z] = \sigma^{2}$ is constant, $\mathbb{E}[\|Z\|^{2}e^{2}] = \sigma^{2}\mathbb{E}\|Z\|^{2} < \infty$ holds under finite second moments without requiring fourth moments!), $\sigma^{2} > 0$, $\boldsymbol{M} = \mathbb{E}[ZZ^{\prime}] > 0$, and full rank $\operatorname{rank}(\boldsymbol{Q}) = k$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1020-1026; manuscript p. 437.

---

### Exercise 13.3

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.3** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[Z e]=0$. Let $\widetilde{e}_{i}=Y_{i}-X_{i}^{\prime} \widetilde{\beta}$ where $\widetilde{\beta}$ is consistent for $\beta$ (e.g. a GMM estimator with some weight matrix). An estimator of the optimal GMM weight matrix is

$$
\widehat{\boldsymbol{W}}=\left(\frac{1}{n} \sum_{i=1}^{n} Z_{i} Z_{i}^{\prime} \widetilde{e}_{i}^{2}\right)^{-1} .
$$

Show that $\widehat{\boldsymbol{W}} \underset{p}{\longrightarrow} \Omega^{-1}$ where $\Omega=\mathbb{E}\left[Z Z^{\prime} e^{2}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ are i.i.d. ($Y_{i} \in \mathbb{R}$, $X_{i} \in \mathbb{R}^{k}$, $Z_{i} \in \mathbb{R}^{\ell}$) with finite fourth moments $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}\|X\|^{4} < \infty$, and $\mathbb{E}\|Z\|^{4} < \infty$ (ensuring $\Omega = \mathbb{E}[ZZ^{\prime}e^{2}]$ is finite and residual estimation error is controlled), together with strict positive definiteness $\Omega > 0$ so that $\Omega^{-1}$ exists and $\widehat{\boldsymbol{W}}$ is invertible w.p.a. 1.

**Note.** Used in the proof of Theorem 13.7 to establish consistency of the two-step optimal weight matrix estimator. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1028-1034; manuscript p. 437.

---

### Exercise 13.4

**Depends on:** Theorem 13.3, Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.4** In the linear model estimated by GMM with general weight matrix $\boldsymbol{W}$ the asymptotic variance of $\widehat{\beta}_{\text {gmm }}$ is

$$
\boldsymbol{V}=\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} \boldsymbol{Q}^{\prime} \boldsymbol{W} \Omega \boldsymbol{W} \boldsymbol{Q}\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} .
$$

(a) Let $\boldsymbol{V}_{0}$ be this matrix when $\boldsymbol{W}=\Omega^{-1}$. Show that $\boldsymbol{V}_{0}=\left(\boldsymbol{Q}^{\prime} \Omega^{-1} \boldsymbol{Q}\right)^{-1}$.
(b) We want to show that for any $\boldsymbol{W}, \boldsymbol{V}-\boldsymbol{V}_{0}$ is positive semi-definite (for then $\boldsymbol{V}_{0}$ is the smaller possible covariance matrix and $\boldsymbol{W}=\Omega^{-1}$ is the efficient weight matrix). To do this start by finding matrices $\boldsymbol{A}$ and $\boldsymbol{B}$ such that $\boldsymbol{V}=\boldsymbol{A}^{\prime} \Omega \boldsymbol{A}$ and $\boldsymbol{V}_{0}=\boldsymbol{B}^{\prime} \Omega \boldsymbol{B}$.
(c) Show that $\boldsymbol{B}^{\prime} \Omega \boldsymbol{A}=\boldsymbol{B}^{\prime} \Omega \boldsymbol{B}$ and therefore that $\boldsymbol{B}^{\prime} \Omega(\boldsymbol{A}-\boldsymbol{B})=0$.
(d) Use the expressions $\boldsymbol{V}=\boldsymbol{A}^{\prime} \boldsymbol{\Omega} \boldsymbol{A}, \boldsymbol{A}=\boldsymbol{B}+(\boldsymbol{A}-\boldsymbol{B})$, and $\boldsymbol{B}^{\prime} \boldsymbol{\Omega}(\boldsymbol{A}-\boldsymbol{B})=0$ to show that $\boldsymbol{V} \geq \boldsymbol{V}_{0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Omega \in \mathbb{R}^{\ell \times \ell}$ is symmetric positive definite ($\Omega > 0$), $\boldsymbol{Q} \in \mathbb{R}^{\ell \times k}$ has full column rank $\operatorname{rank}(\boldsymbol{Q}) = k \le \ell$ (so $\boldsymbol{Q}^{\prime}\Omega^{-1}\boldsymbol{Q} > 0$ is invertible), and $\boldsymbol{W} \in \mathbb{R}^{\ell \times \ell}$ is symmetric with $\boldsymbol{Q}^{\prime}\boldsymbol{W}\boldsymbol{Q}$ nonsingular (for example, any symmetric $\boldsymbol{W} > 0$).

**Note.** Asks for a proof of Theorem 13.5 (and part (a) verifies the variance formula in Theorem 13.4). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1036-1045; manuscript p. 437.

---

### Exercise 13.5

**Depends on:** Definition (13.14 GMM Wald statistic), Theorem 13.3, Definition (13.12 GMM covariance matrix estimators and standard errors), Assumption 12.2, Assumption 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.5** Prove Theorem 13.8.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $1 \le q \le k$, $\alpha \in (0, 1)$, symmetric estimation weight $\widehat{\boldsymbol{W}}$ satisfying $c_{n}\widehat{\boldsymbol{W}} \xrightarrow{p} \boldsymbol{W} > 0$, $\widehat{\boldsymbol{V}}_{\beta}$ consistently estimating $\boldsymbol{V}_{\beta}$ via (13.10) or (13.11), and interpret $\widehat{\boldsymbol{V}}_{\widehat{\theta}}^{-1}$ in Section 13.14's display $W = n(\widehat{\theta} - \theta_{0})^{\prime}\widehat{\boldsymbol{V}}_{\widehat{\theta}}^{-1}(\widehat{\theta} - \theta_{0})$ as $\widehat{\boldsymbol{V}}_{\theta}^{-1} = (\widehat{\boldsymbol{R}}^{\prime}\widehat{\boldsymbol{V}}_{\beta}\widehat{\boldsymbol{R}})^{-1}$ at the $\sqrt{n}$-scaled asymptotic covariance level.

**Note.** Asks for a proof of Theorem 13.8. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1047-1047; manuscript p. 437.

---

### Exercise 13.6

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Theorem 13.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.6** Derive the constrained GMM estimator (13.16).

**Referenced equations:**

$$
\widehat{\beta}_{\mathrm{cgmm}}=\widehat{\beta}_{\mathrm{gmm}}-\left(\boldsymbol{X}^{\prime} \boldsymbol{Z} \boldsymbol{W} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\left(\boldsymbol{R}^{\prime}\left(\boldsymbol{X}^{\prime} \boldsymbol{Z} \boldsymbol{W} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\right)^{-1}\left(\boldsymbol{R}^{\prime} \widehat{\beta}_{\mathrm{gmm}}-\boldsymbol{c}\right) . \tag{13.16}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the linear IV model (`Definition (13.5 overidentified linear IV moment model)`) with symmetric weight matrix $\boldsymbol{W} \in \mathbb{R}^{\ell \times \ell}$ such that $\boldsymbol{X}^{\prime}\boldsymbol{Z}\boldsymbol{W}\boldsymbol{Z}^{\prime}\boldsymbol{X} > 0$ (e.g., $\boldsymbol{W} > 0$ and $\operatorname{rank}(\boldsymbol{Z}^{\prime}\boldsymbol{X}) = k$) and constraint matrix $\boldsymbol{R} \in \mathbb{R}^{k \times q}$ ($1 \le q \le k$) satisfying $\operatorname{rank}(\boldsymbol{R}) = q$.

**Note.** Asks for a derivation of (13.16) in Result (13.15 closed-form linearly constrained GMM estimator). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1049-1049; manuscript p. 437.

---

### Exercise 13.7

**Depends on:** Result (13.15 closed-form linearly constrained GMM estimator), Definition (13.8 efficient GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.7** Show that the constrained GMM estimator (13.16) with the efficient weight matrix is (13.19).

**Referenced equations:**

$$
\widehat{\beta}_{\mathrm{cgmm}}=\widehat{\beta}_{\mathrm{gmm}}-\left(\boldsymbol{X}^{\prime} \boldsymbol{Z} \boldsymbol{W} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\left(\boldsymbol{R}^{\prime}\left(\boldsymbol{X}^{\prime} \boldsymbol{Z} \boldsymbol{W} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\right)^{-1}\left(\boldsymbol{R}^{\prime} \widehat{\beta}_{\mathrm{gmm}}-\boldsymbol{c}\right) . \tag{13.16}
$$

$$
\widehat{\beta}_{\mathrm{cgmm}}=\widehat{\beta}_{\mathrm{gmm}}-\widehat{\boldsymbol{V}}_{\beta} \boldsymbol{R}\left(\boldsymbol{R}^{\prime} \widehat{\boldsymbol{V}}_{\boldsymbol{\beta}} \boldsymbol{R}\right)^{-1}\left(\boldsymbol{R}^{\prime} \widehat{\beta}_{\mathrm{gmm}}-\boldsymbol{c}\right) \tag{13.19}
$$

$$
\widehat{\boldsymbol{V}}_{\beta}=\left(\widehat{\boldsymbol{Q}}^{\prime} \widehat{\Omega}^{-1} \widehat{\boldsymbol{Q}}\right)^{-1}=\left(\left(\frac{1}{n} \boldsymbol{X}^{\prime} \boldsymbol{Z}\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)\right)^{-1} . \tag{13.11}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\widehat{\Omega} > 0$, $\operatorname{rank}(\boldsymbol{Z}^{\prime}\boldsymbol{X}) = k$, and $\operatorname{rank}(\boldsymbol{R}) = q$ ($1 \le q \le k$), with $\widehat{\boldsymbol{V}}_{\beta} = (\widehat{\boldsymbol{Q}}^{\prime}\widehat{\Omega}^{-1}\widehat{\boldsymbol{Q}})^{-1}$ defined by the efficient GMM covariance formula (13.11) where $\widehat{\boldsymbol{Q}} = n^{-1}\boldsymbol{Z}^{\prime}\boldsymbol{X}$.

**Note.** Asks for a derivation of (13.19) in Result (13.15 efficient linearly constrained GMM estimator). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1051-1051; manuscript p. 437.

---

### Exercise 13.8

**Depends on:** Result (13.15 closed-form linearly constrained GMM estimator), Theorem 13.3, Definition (13.7 linear GMM population matrices), Assumption 12.2, Assumption 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.8** Prove Theorem 13.9.

**Referenced equations:**

$$
\widehat{\beta}_{\mathrm{cgmm}}=\widehat{\beta}_{\mathrm{gmm}}-\left(\boldsymbol{X}^{\prime} \boldsymbol{Z} \boldsymbol{W} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\left(\boldsymbol{R}^{\prime}\left(\boldsymbol{X}^{\prime} \boldsymbol{Z} \boldsymbol{W} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\right)^{-1}\left(\boldsymbol{R}^{\prime} \widehat{\beta}_{\mathrm{gmm}}-\boldsymbol{c}\right) . \tag{13.16}
$$

$$
\sqrt{n}\left(\widehat{\beta}_{\mathrm{cgmm}}-\beta\right)=\left(\boldsymbol{I}_{k}-\left(\boldsymbol{X}^{\prime} \boldsymbol{Z} \boldsymbol{W} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\left(\boldsymbol{R}^{\prime}\left(\boldsymbol{X}^{\prime} \boldsymbol{Z} \boldsymbol{W} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime}\right) \sqrt{n}\left(\widehat{\beta}_{\mathrm{gmm}}-\beta\right) . \tag{13.17}
$$

$$
\begin{aligned}
\boldsymbol{V}_{\mathrm{cgmm}} & =\boldsymbol{V}_{\beta}-\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} \boldsymbol{R}\left(\boldsymbol{R}^{\prime}\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime} \boldsymbol{V}_{\beta}  \tag{13.18}\\
& -\boldsymbol{V}_{\beta} \boldsymbol{R}\left(\boldsymbol{R}^{\prime}\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime}\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} \\
& +\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} \boldsymbol{R}\left(\boldsymbol{R}^{\prime}\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime} \boldsymbol{V}_{\beta} \boldsymbol{R}\left(\boldsymbol{R}^{\prime}\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime}\left(\boldsymbol{Q}^{\prime} \boldsymbol{W} \boldsymbol{Q}\right)^{-1} .
\end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume symmetric $\boldsymbol{W} > 0$ (or random symmetric $\widehat{\boldsymbol{W}}$ with $c_{n}\widehat{\boldsymbol{W}} \xrightarrow{p} \boldsymbol{W} > 0$) alongside `Assumption 12.2`, and specialize `Assumption 8.3` to the linear constraint $r(\beta) = \boldsymbol{R}^{\prime}\beta - \boldsymbol{c}$ so that $\boldsymbol{R}^{\prime}\beta = \boldsymbol{c}$ holds at the true $\beta$ with $\operatorname{rank}(\boldsymbol{R}) = q$ ($1 \le q \le k$).

**Note.** Asks for a proof of Theorem 13.9. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1053-1053; manuscript p. 437.

---

### Exercise 13.9

**Depends on:** Result (13.15 efficient linearly constrained GMM estimator), Theorem 13.4, Theorem 13.9, Assumption 12.2, Assumption 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.9** Prove Theorem 13.10.

**Referenced equations:**

$$
\widehat{\beta}_{\mathrm{cgmm}}=\widehat{\beta}_{\mathrm{gmm}}-\widehat{\boldsymbol{V}}_{\beta} \boldsymbol{R}\left(\boldsymbol{R}^{\prime} \widehat{\boldsymbol{V}}_{\boldsymbol{\beta}} \boldsymbol{R}\right)^{-1}\left(\boldsymbol{R}^{\prime} \widehat{\beta}_{\mathrm{gmm}}-\boldsymbol{c}\right) \tag{13.19}
$$

$$
\boldsymbol{V}_{\mathrm{cgmm}}=\boldsymbol{V}_{\beta}-\boldsymbol{V}_{\beta} \boldsymbol{R}\left(\boldsymbol{R}^{\prime} \boldsymbol{V}_{\beta} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime} \boldsymbol{V}_{\beta} . \tag{13.20}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 12.2` (including $\Omega > 0$), a consistent efficient covariance matrix estimator $\widehat{\Omega} \xrightarrow{p} \Omega$ (such as two-step or iterated GMM), and `Assumption 8.3` specialized to $\boldsymbol{R}^{\prime}\beta = \boldsymbol{c}$ with $\operatorname{rank}(\boldsymbol{R}) = q$ ($1 \le q \le k$).

**Note.** Asks for a proof of Theorem 13.10. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1055-1055; manuscript p. 437.

---

### Exercise 13.10

**Depends on:** Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.10** The equation of interest is $Y=m(X, \beta)+e$ with $\mathbb{E}[Z e]=0$ where $m(x, \beta)$ is a known function, $\beta$ is $k \times 1$ and $Z$ is $\ell \times 1$. Show how to construct an efficient GMM estimator for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ are i.i.d., $\ell \ge k \ge 1$, the parameter space $B \subset \mathbb{R}^{k}$ is compact with $\beta_{0} \in \operatorname{int}(B)$ uniquely solving $\mathbb{E}[Z_{i}(Y_{i} - m(X_{i}, \beta))] = 0$ on $B$, $\beta \mapsto m(X_{i}, \beta)$ is continuously differentiable near $\beta_{0}$ a.s. with integrable uniform moment/Jacobian envelopes (`Proposition 13.1`), $\operatorname{rank}(\mathbb{E}[Z_{i}\frac{\partial}{\partial\beta^{\prime}}m(X_{i}, \beta_{0})]) = k$, and $\Omega = \mathbb{E}[Z_{i}Z_{i}^{\prime}e_{i}^{2}] > 0$ is finite.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1057-1057; manuscript p. 438.

---

### Exercise 13.11

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Theorem 13.2, Exercise 12.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.11** As a continuation of Exercise 12.7 derive the efficient GMM estimator using the instrument $Z=\left(\begin{array}{ll}X & X^{2}\end{array}\right)^{\prime}$. Does this differ from 2SLS and/or OLS?

**Note (addendum).** Mathematical completion (problem hypotheses): Inheriting the scalar-regressor setup of `Exercise 12.7` ($Y = X\beta + e$, $k = 1$, $\ell = 2$), well-posedness of efficient GMM with $Z = (X, X^{2})^{\prime}$ requires i.i.d. $(Y_{i}, X_{i})_{i=1}^{n}$, $\mathbb{E}[e \mid X] = 0$ (or $\mathbb{E}[Xe] = \mathbb{E}[X^{2}e] = 0$), finite moments $\mathbb{E}[Y^{4}] < \infty$ and $\mathbb{E}[X^{8}] < \infty$ (since $\mathbb{E}\|Z\|^{4} < \infty$ requires $\mathbb{E}[X^{8}] < \infty$), and that the support of $X$ is not contained in $\{0, c\}$ for any single scalar $c \in \mathbb{R}$ (so $X$ and $X^{2}$ are linearly independent in $L^{2}$ and $\Omega = \mathbb{E}[ZZ^{\prime}e^{2}] > 0$ when $\mathbb{E}[e^{2} \mid X] > 0$ a.s.).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1059-1059; manuscript p. 438.

---

### Exercise 13.12

**Depends on:** Definition 13.1, Definition (13.16 nonlinearly constrained GMM estimator), Definition (13.19 GMM distance statistic), Definition (13.14 GMM Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.12** In the linear model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$ the GMM criterion function for $\beta$ is

$$
J(\beta)=\frac{1}{n}(\boldsymbol{Y}-\boldsymbol{X} \beta)^{\prime} \boldsymbol{X} \widehat{\Omega}^{-1} \boldsymbol{X}^{\prime}(\boldsymbol{Y}-\boldsymbol{X} \beta) \tag{13.29}
$$

where $\widehat{\Omega}=n^{-1} \sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}, \widehat{e}_{i}=Y_{i}-X_{i}^{\prime} \widehat{\beta}$ are the OLS residuals, and $\widehat{\beta}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \boldsymbol{Y}$ is least squares. The GMM estimator of $\beta$ subject to the restriction $r(\beta)=0$ is

$$
\widetilde{\beta}=\underset{r(\beta)=0}{\operatorname{argmin}} J_{n}(\beta) .
$$

The GMM test statistic (the distance statistic) of the hypothesis $r(\beta)=0$ is

$$
D=J(\widetilde{\beta})=\min _{r(\beta)=0} J(\beta) . \tag{13.30}
$$

(a) Show that you can rewrite $J(\beta)$ in (13.29) as
$$
J(\beta)=n(\beta-\widehat{\beta})^{\prime} \widehat{\boldsymbol{V}}_{\beta}^{-1}(\beta-\widehat{\beta})
$$
and thus $\widetilde{\beta}$ is the same as the minimum distance estimator.
(b) Show that under linear hypotheses the distance statistic $D$ in (13.30) equals the Wald statistic.

**Note (printed slip).** The display defining the constrained estimator $\widetilde{\beta}$ writes the criterion as $J_{n}(\beta)$; read $J(\beta)$ as defined in (13.29).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n > k$, $\operatorname{rank}(\boldsymbol{X}) = k$ ($\widehat{\boldsymbol{Q}}_{XX} := n^{-1}\boldsymbol{X}^{\prime}\boldsymbol{X} > 0$), $\widehat{\Omega} = n^{-1}\sum_{i=1}^{n}X_{i}X_{i}^{\prime}\widehat{e}_{i}^{2} > 0$, and $\{b \in \mathbb{R}^{k} : r(b) = 0\} \ne \emptyset$; in part (a) take $\widehat{\boldsymbol{V}}_{\beta} = \widehat{\boldsymbol{Q}}_{XX}^{-1}\widehat{\Omega}\widehat{\boldsymbol{Q}}_{XX}^{-1}$ (the HC0 estimator (7.19), equal here to (13.11)), and in part (b) assume $r(\beta) = \boldsymbol{R}^{\prime}\beta - \boldsymbol{c}$ with $\operatorname{rank}(\boldsymbol{R}) = q \le k$ and evaluate the Wald statistic using the same $\widehat{\boldsymbol{V}}_{\beta}$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1061-1084; manuscript p. 438.

---

### Exercise 13.13

**Depends on:** Definition (13.21 GMM overidentification statistic), Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.13** Take the linear model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[Z e]=0$. Consider the GMM estimator $\widehat{\beta}$ of $\beta$. Let $J=n \bar{g}_{n}(\widehat{\beta})^{\prime} \widehat{\Omega}^{-1} \bar{g}_{n}(\widehat{\beta})$ denote the test of overidentifying restrictions. Show that $J \xrightarrow[d]{ } \chi_{\ell-k}^{2}$ as $n \rightarrow \infty$ by demonstrating each of the following.

(a) Since $\Omega>0$, we can write $\Omega^{-1}=\boldsymbol{C} \boldsymbol{C}^{\prime}$ and $\Omega=\boldsymbol{C}^{\prime-1} \boldsymbol{C}^{-1}$ for some matrix $\boldsymbol{C}$.
(b) $J=n\left(\boldsymbol{C}^{\prime} \bar{g}_{n}(\widehat{\beta})\right)^{\prime}\left(\boldsymbol{C}^{\prime} \widehat{\Omega} \boldsymbol{C}\right)^{-1} \boldsymbol{C}^{\prime} \bar{g}_{n}(\widehat{\beta})$.
(c) $\boldsymbol{C}^{\prime} \bar{g}_{n}(\widehat{\beta})=\boldsymbol{D}_{n} \boldsymbol{C}^{\prime} \bar{g}_{n}(\beta)$ where $\bar{g}_{n}(\beta)=\frac{1}{n} \boldsymbol{Z}^{\prime} \boldsymbol{e}$ and
$$
\boldsymbol{D}_{n}=\boldsymbol{I}_{\ell}-\boldsymbol{C}^{\prime}\left(\frac{1}{n} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)\left(\left(\frac{1}{n} \boldsymbol{X}^{\prime} \boldsymbol{Z}\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} \boldsymbol{Z}^{\prime} \boldsymbol{X}\right)\right)^{-1}\left(\frac{1}{n} \boldsymbol{X}^{\prime} \boldsymbol{Z}\right) \widehat{\Omega}^{-1} \boldsymbol{C}^{\prime-1} .
$$
(d) $\boldsymbol{D}_{n} \underset{p}{\longrightarrow} \boldsymbol{I}_{\ell}-\boldsymbol{R}\left(\boldsymbol{R}^{\prime} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime}$ where $\boldsymbol{R}=\boldsymbol{C}^{\prime} \mathbb{E}\left[Z X^{\prime}\right]$.
(e) $n^{1 / 2} \boldsymbol{C}^{\prime} \bar{g}_{n}(\beta) \xrightarrow[d]{ } u \sim \mathrm{~N}\left(0, \boldsymbol{I}_{\ell}\right)$.
(f) $J \underset{d}{\longrightarrow} u^{\prime}\left(\boldsymbol{I}_{\ell}-\boldsymbol{R}\left(\boldsymbol{R}^{\prime} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime}\right) u$.
(g) $u^{\prime}\left(\boldsymbol{I}_{\ell}-\boldsymbol{R}\left(\boldsymbol{R}^{\prime} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime}\right) u \sim \chi_{\ell-k}^{2}$.

**Hint (unverified, from source exercise, not a proof):**
Hint: $\boldsymbol{I}_{\ell}-\boldsymbol{R}\left(\boldsymbol{R}^{\prime} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime}$ is a projection matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ satisfy `Assumption 12.2` (i.i.d., finite fourth moments, $\mathbb{E}[Ze] = 0$, $\Omega = \mathbb{E}[ZZ^{\prime}e^{2}] > 0$, $\operatorname{rank}(\mathbb{E}[ZX^{\prime}]) = k$), strict overidentification $\ell > k$ (so $\ell - k \ge 1$ in part (g)), and that $\widehat{\beta}$ in part (c) is the efficient GMM estimator $\widehat{\beta} = (\boldsymbol{X}^{\prime}\boldsymbol{Z}\widehat{\Omega}^{-1}\boldsymbol{Z}^{\prime}\boldsymbol{X})^{-1}(\boldsymbol{X}^{\prime}\boldsymbol{Z}\widehat{\Omega}^{-1}\boldsymbol{Z}^{\prime}\boldsymbol{Y})$ built with the *same* consistent matrix $\widehat{\Omega} \xrightarrow{p} \Omega$ used in $J$ (with nonsingular $\boldsymbol{C} \in \mathbb{R}^{\ell \times \ell}$ in part (a)).

**Note.** Asks for a proof of Theorem 13.14. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1086-1097; manuscript p. 438.

---

### Exercise 13.14

**Depends on:** Definition (13.4 GMM criterion function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.14** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[Z e]=0, Y \in \mathbb{R}, X \in \mathbb{R}^{k}, Z \in \mathbb{R}^{\ell}, \ell \geq k$. Consider the statistic

$$
\begin{aligned}
J(\beta) & =n \bar{m}_{n}(\beta)^{\prime} \boldsymbol{W} \bar{m}_{n}(\beta) \\
\bar{m}_{n}(\beta) & =\frac{1}{n} \sum_{i=1}^{n} Z_{i}\left(Y_{i}-X_{i}^{\prime} \beta\right)
\end{aligned}
$$

for some weight matrix $\boldsymbol{W}>0$.

(a) Take the hypothesis $\mathbb{H}_{0}: \beta=\beta_{0}$. Derive the asymptotic distribution of $J\left(\beta_{0}\right)$ under $\mathbb{H}_{0}$ as $n \rightarrow \infty$.
(b) What choice for $\boldsymbol{W}$ yields a known asymptotic distribution in part (a)? (Be specific about degrees of freedom.)
(c) Write down an appropriate estimator $\widehat{\boldsymbol{W}}$ for $\boldsymbol{W}$ which takes advantage of $\mathbb{H}_{0}$. (You do not need to demonstrate consistency or unbiasedness.)
(d) Describe an asymptotic test of $\mathbb{H}_{0}$ against $\mathbb{H}_{1}: \beta \neq \beta_{0}$ based on this statistic.
(e) Use the result in part (d) to construct a confidence region for $\beta$. What can you say about the form of this region? For example, does the confidence region take the form of an ellipse, similar to conventional confidence regions?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ are i.i.d. with $\mathbb{E}[\|Z_{i}\|^{2}(Y_{i} - X_{i}^{\prime}\beta_{0})^{2}] < \infty$ and $\Omega(\beta_{0}) := \mathbb{E}[Z_{i}Z_{i}^{\prime}(Y_{i} - X_{i}^{\prime}\beta_{0})^{2}] > 0$ (plus $\mathbb{E}[Y_{i}^{4}], \mathbb{E}\|X_{i}\|^{4}, \mathbb{E}\|Z_{i}\|^{4} < \infty$ for consistent plug-in weight estimation in parts (c)–(e)), symmetric $\boldsymbol{W} > 0$, and $\alpha \in (0, 1)$ (note that parts (a)–(d) do not require $\operatorname{rank}(\mathbb{E}[Z_{i}X_{i}^{\prime}]) = k$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1100-1115; manuscript p. 439.

---

### Exercise 13.15

**Depends on:** Theorem 13.1, Definition (13.8 efficient GMM estimator), Result (13.15 efficient linearly constrained GMM estimator), Theorem 13.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.15** Consider the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[Z e]=0$ and

$$
\boldsymbol{R}^{\prime} \beta=0 \tag{13.31}
$$

with $Y \in \mathbb{R}, X \in \mathbb{R}^{k}, Z \in \mathbb{R}^{\ell}, \ell>k$. The matrix $\boldsymbol{R}$ is $k \times q$ with $1 \leq q<k$. You have a random sample $\left(Y_{i}, X_{i}, Z_{i}: i=1, \ldots, n\right)$.

For simplicity, assume the efficient weight matrix $\boldsymbol{W}=\left(\mathbb{E}\left[Z Z^{\prime} e^{2}\right]\right)^{-1}$ is known.

(a) Write out the GMM estimator $\widehat{\beta}$ ignoring constraint (13.31).
(b) Write out the GMM estimator $\widetilde{\beta}$ adding the constraint (13.31).
(c) Find the asymptotic distribution of $\sqrt{n}(\widetilde{\beta}-\beta)$ as $n \rightarrow \infty$ under Assumption (13.31).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the random sample $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ satisfies $\mathbb{E}\|X_{i}\|^{2} < \infty$, $\mathbb{E}\|Z_{i}\|^{2} < \infty$, $\mathbb{E}[\|Z_{i}\|^{2}e_{i}^{2}] < \infty$, $\Omega := \mathbb{E}[Z_{i}Z_{i}^{\prime}e_{i}^{2}] > 0$, $\operatorname{rank}(\mathbb{E}[Z_{i}X_{i}^{\prime}]) = k$, and that the constraint matrix $\boldsymbol{R} \in \mathbb{R}^{k \times q}$ has full column rank $\operatorname{rank}(\boldsymbol{R}) = q$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1117-1129; manuscript p. 439.

---

### Exercise 13.16

**Depends on:** Theorem 13.1, Theorem 13.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.16** The observed data is $\left\{Y_{i}, X_{i}, Z_{i}\right\} \in \mathbb{R} \times \mathbb{R}^{k} \times \mathbb{R}^{\ell}, k>1$ and $\ell>k>1, i=1, \ldots, n$. The model is $Y=X^{\prime} \beta+e$ with $\mathbb{E}[Z e]=0$.

(a) Given a weight matrix $\boldsymbol{W}>0$ write down the GMM estimator $\widehat{\beta}$ for $\beta$.
(b) Suppose the model is misspecified. Specifically, assume that for some $\delta \neq 0$,
$$
\begin{aligned}
e & =\delta n^{-1 / 2}+u  \tag{13.32}\\
\mathbb{E}[u \mid Z] & =0
\end{aligned}
$$
with $\mu_{Z}=\mathbb{E}[Z] \neq 0$. Show that (13.32) implies that $\mathbb{E}[Z e] \neq 0$.
(c) Express $\sqrt{n}(\widehat{\beta}-\beta)$ as a function of $\boldsymbol{W}, n, \delta$, and the variables ( $X_{i}, Z_{i}, u_{i}$ ).
(d) Find the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ under Assumption (13.32).

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), note that $\delta \in \mathbb{R} \setminus \{0\}$ is a nonzero scalar (since $e \in \mathbb{R}$ is scalar while $\mu_{Z} \in \mathbb{R}^{\ell}$ is nonzero); for parts (b)–(d), interpret (13.32) as a triangular array $Y_{ni} = X_{i}^{\prime}\beta + \delta n^{-1/2} + u_{i}$ where $(X_{i}, Z_{i}, u_{i})_{i=1}^{n}$ are i.i.d. from a fixed law satisfying $\mathbb{E}\|X_{i}\|^{2} < \infty$, $\mathbb{E}\|Z_{i}\|^{2} < \infty$, $\mathbb{E}[\|Z_{i}\|^{2}u_{i}^{2}] < \infty$, $\operatorname{rank}(\mathbb{E}[Z_{i}X_{i}^{\prime}]) = k$, and symmetric $\boldsymbol{W} > 0$ (note also that under (13.32) the model equation $\mathbb{E}[Ze] = 0$ stated in the preamble is replaced by $e = \delta n^{-1/2} + u$ with $\mathbb{E}[u \mid Z] = 0$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1131-1143; manuscript p. 439.

---

### Exercise 13.17

**Depends on:** Definition 13.1, Definition (13.2 identification of moment equations), Theorem 13.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.17** The model is $Y=Z \beta+X \gamma+e$ with $\mathbb{E}[e \mid Z]=0, X \in \mathbb{R}$ and $Z \in \mathbb{R} . X$ is potentially endogenous and $Z$ is exogenous. Someone suggests estimating $(\beta, \gamma)$ by GMM using the pair $\left(Z, Z^{2}\right)$ as instruments. Is this feasible? Under what conditions is this a valid estimator?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ are i.i.d. observations from the no-intercept model $Y = Z\beta + X\gamma + e$ ($k = 2$, $\ell = 2$) with finite moments ($\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}[X^{4}] < \infty$, $\mathbb{E}[Z^{8}] < \infty$ for `Assumption 12.2` asymptotics with instrument vector $(Z, Z^{2})^{\prime}$) and $\mathbb{E}[e^{2}(Z^{2} + Z^{4})] < \infty$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1145-1145; manuscript p. 440.

---

### Exercise 13.18

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.18** The observations are i.i.d., $\left(Y_{i}, X_{i}, Q_{i}: i=1, \ldots, n\right)$, where $X$ is $k \times 1$ and $Q$ is $m \times 1$. The model is $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$ and $\mathbb{E}[Q e]=0$. Find the efficient GMM estimator for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): For a well-defined two-step or iterated efficient GMM estimator with stacked instrument vector $Z_{i} := (X_{i}^{\prime}, Q_{i}^{\prime})^{\prime} \in \mathbb{R}^{k + m}$ ($m \ge 1$), assume finite fourth moments $\mathbb{E}[Y_{i}^{4}] < \infty$, $\mathbb{E}\|X_{i}\|^{4} < \infty$, $\mathbb{E}\|Q_{i}\|^{4} < \infty$, full regressor rank $\mathbb{E}[X_{i}X_{i}^{\prime}] > 0$, and positive definite joint moment covariance $\Omega = \mathbb{E}[Z_{i}Z_{i}^{\prime}e_{i}^{2}] > 0$ (requiring $Q_{i}$ to have linearly independent variation not spanned by $X_{i}$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1147-1147; manuscript p. 440.

---

### Exercise 13.19

**Depends on:** Definition (13.2 moment equation model), Definition (13.8 efficient GMM estimator), Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.19** You want to estimate $\mu=\mathbb{E}[Y]$ under the assumption that $\mathbb{E}[X]=0$, where $Y$ and $X$ are scalar and observed from a random sample. Find an efficient GMM estimator for $\mu$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i})_{i=1}^{n}$ are i.i.d. bivariate observations with finite second moments $\mathbb{E}[Y_{i}^{2}] < \infty$, $\mathbb{E}[X_{i}^{2}] < \infty$ (or fourth moments if using uncentered two-step residual moments) and positive definite covariance matrix $\Omega = \operatorname{var}[(Y_{i}, X_{i})^{\prime}] > 0$ ($n \ge 3$ for sample covariance invertibility).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1149-1149; manuscript p. 440.

---

### Exercise 13.20

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Result (13.15 efficient linearly constrained GMM estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.20** Consider the model $Y=X^{\prime} \beta+e$ given $\mathbb{E}[Z e]=0$ and $\boldsymbol{R}^{\prime} \beta=0$. The dimensions are $X \in R^{k}$ and $Z \in R^{\ell}$ with $\ell>k$. The matrix $\boldsymbol{R}$ is $k \times q, 1 \leq q<k$. Derive an efficient GMM estimator for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ are i.i.d. satisfying `Assumption 12.2` (finite fourth moments, $\Omega = \mathbb{E}[Z_{i}Z_{i}^{\prime}e_{i}^{2}] > 0$, $\operatorname{rank}(\mathbb{E}[Z_{i}X_{i}^{\prime}]) = k$) and that $\boldsymbol{R} \in \mathbb{R}^{k \times q}$ has full column rank $\operatorname{rank}(\boldsymbol{R}) = q$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1151-1151; manuscript p. 440.

---

### Exercise 13.21

**Depends on:** Theorem 13.1, Theorem 13.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.21** Take the linear equation $Y=X^{\prime} \beta+e$ and consider the following estimators of $\beta$.

1. $\widehat{\beta}: 2 \mathrm{SLS}$ using the instruments $Z_{1}$.
2. $\widetilde{\beta}: 2 \mathrm{SLS}$ using the instruments $Z_{2}$.
3. $\bar{\beta}$ : GMM using the instruments $Z=\left(Z_{1}, Z_{2}\right)$ and the weight matrix
$$
\boldsymbol{W}=\left(\begin{array}{cc}
\left(\boldsymbol{Z}_{1}^{\prime} \boldsymbol{Z}_{1}\right)^{-1} \lambda & 0 \\
0 & \left(\boldsymbol{Z}_{2}^{\prime} \boldsymbol{Z}_{2}\right)^{-1}(1-\lambda)
\end{array}\right)
$$
for $\lambda \in(0,1)$.

Find an expression for $\bar{\beta}$ which shows that it is a specific weighted average of $\widehat{\beta}$ and $\widetilde{\beta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Z_{1i} \in \mathbb{R}^{\ell_{1}}$ and $Z_{2i} \in \mathbb{R}^{\ell_{2}}$ with $\ell_{1} \ge k$ and $\ell_{2} \ge k$, and assume finite-sample nonsingularity $\boldsymbol{Z}_{1}^{\prime}\boldsymbol{Z}_{1} > 0$, $\boldsymbol{Z}_{2}^{\prime}\boldsymbol{Z}_{2} > 0$, $\operatorname{rank}(\boldsymbol{Z}_{1}^{\prime}\boldsymbol{X}) = k$, and $\operatorname{rank}(\boldsymbol{Z}_{2}^{\prime}\boldsymbol{X}) = k$ so $\widehat{\beta}$, $\widetilde{\beta}$, and $\bar{\beta}$ are all uniquely defined.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1153-1166; manuscript p. 440.

---

### Exercise 13.22

**Depends on:** Definition (13.14 GMM Wald statistic), Definition (13.19 GMM distance statistic), Definition (13.21 GMM overidentification statistic), Theorem 13.8, Theorem 13.12, Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.22** Consider the just-identified model $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$ with $\mathbb{E}[Z e]=0$ where $X=\left(X_{1}^{\prime}\ X_{2}^{\prime}\right)^{\prime} \in \mathbb{R}^{k}$ and $Z \in \mathbb{R}^{k}$. We want to test $\mathbb{H}_{0}: \beta_{1}=0$. Three econometricians are called for advice.

- Econometrician 1 proposes testing $\mathbb{H}_{0}$ by a Wald statistic.
- Econometrician 2 suggests testing $\mathbb{H}_{0}$ by the GMM Distance Statistic.
- Econometrician 3 suggests testing $\mathbb{H}_{0}$ using the test of overidentifying restrictions.

You are asked to settle this dispute. Explain the advantages and/or disadvantages of the different procedures in this specific context.

**Note (addendum).** Mathematical completion (problem hypotheses): Partition $X_{i} = (X_{1i}^{\prime}, X_{2i}^{\prime})^{\prime}$ with $X_{1i} \in \mathbb{R}^{k_{1}}$, $X_{2i} \in \mathbb{R}^{k_{2}}$ ($k_{1} \ge 1$, $k_{2} \ge 1$, $k_{1} + k_{2} = k$), and assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ satisfy `Assumption 12.2` (i.i.d., finite fourth moments, $\Omega = \mathbb{E}[Z_{i}Z_{i}^{\prime}e_{i}^{2}] > 0$, and nonsingular $k \times k$ cross-moment $\det(\mathbb{E}[Z_{i}X_{i}^{\prime}]) \ne 0$, which automatically implies $\operatorname{rank}(\mathbb{E}[Z_{i}X_{2i}^{\prime}]) = k_{2}$ under $\mathbb{H}_{0} : \beta_{1} = 0$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1168-1174; manuscript p. 440.

---

### Exercise 13.23

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.23** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$ and $\beta=\boldsymbol{Q} \theta$, where $\beta$ is $k \times 1, \boldsymbol{Q}$ is $k \times m$ with $m<k, \boldsymbol{Q}$ is known, and $\theta$ is $m \times 1$. The observations ( $Y_{i}, X_{i}$ ) are i.i.d. across $i=1, \ldots, n$.

Under these assumptions what is the efficient estimator of $\theta$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $1 \le m < k$, $\operatorname{rank}(\boldsymbol{Q}) = m$, $\mathbb{E}[Y_{i}^{4}] < \infty$, $\mathbb{E}\|X_{i}\|^{4} < \infty$, $\mathbb{E}[X_{i}X_{i}^{\prime}] > 0$, and $\Omega = \mathbb{E}[X_{i}X_{i}^{\prime}e_{i}^{2}] > 0$, interpreting "efficient estimator" within the semiparametric GMM class defined by the $k$ unconditional projection moments $\mathbb{E}[X_{i}(Y_{i} - X_{i}^{\prime}\boldsymbol{Q}\theta)] = 0$ (since $\mathbb{E}[e_{i} \mid X_{i}] = 0$ is not assumed).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1176-1178; manuscript p. 440.

---

### Exercise 13.24

**Depends on:** Definition (13.2 identification of moment equations), Definition (13.8 efficient GMM estimator), Definition (13.21 GMM overidentification statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.24** Take the model $Y=\theta+e$ with $\mathbb{E}[X e]=0, Y \in \mathbb{R}, X \in \mathbb{R}^{k}$ and $\left(Y_{i}, X_{i}\right)$ a random sample.

(a) Find the efficient GMM estimator of $\theta$.
(b) Is this model over-identified or just-identified?
(c) Find the GMM test statistic for over-identification.

**Note (addendum).** Mathematical completion (problem hypotheses): Identification of the scalar intercept $\theta \in \mathbb{R}$ from $\mathbb{E}[X(Y - \theta)] = 0$ critically requires the omitted condition $\mathbb{E}[X] \ne 0$ (if $\mathbb{E}[X] = 0$, $\mathbb{E}[X(Y - \theta)] = \mathbb{E}[Xe] = 0$ holds for *every* $\theta \in \mathbb{R}$ and $\theta$ is completely unidentified!); assume also $k \ge 1$, $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}\|X\|^{4} < \infty$, and $\Omega = \mathbb{E}[XX^{\prime}(Y - \theta)^{2}] > 0$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1180-1184; manuscript p. 440.

---

### Exercise 13.25

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.25** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$ where $X$ contains an intercept so $\mathbb{E}[e]=0$. An enterprising econometrician notices that this implies the $n$ moment conditions

$$
\mathbb{E}\left[e_{i}\right]=0, i=1, \ldots, n .
$$

Given an $n \times n$ weight matrix $\boldsymbol{W}$, this implies a GMM criterion

$$
J(\beta)=(\boldsymbol{Y}-\boldsymbol{X} \beta)^{\prime} \boldsymbol{W}(\boldsymbol{Y}-\boldsymbol{X} \beta) .
$$

(a) Under i.i.d. sampling, show that the efficient weight matrix is $\boldsymbol{W}=\sigma^{-2} \boldsymbol{I}_{n}$ where $\sigma^{2}=\mathbb{E}\left[e^{2}\right]$.
(b) Using the weight matrix $\boldsymbol{W}=\sigma^{-2} \boldsymbol{I}_{n}$ find the GMM estimator $\widehat{\beta}$ that minimizes $J(\beta)$.
(c) Find a simple expression for the minimized criteria $J(\widehat{\beta})$.
(d) Theorem 13.14 says that criterion such as $J(\widehat{\beta})$ are asymptotically $\chi_{\ell-k}^{2}$ where $\ell$ is the number of moments. While the assumptions of Theorem 13.14 do not apply to this context, what is $\ell$ here? That is, which $\chi^{2}$ distribution is the asserted asymptotic distribution?
(e) Does the answer in (d) make sense? Explain your reasoning.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i})_{i=1}^{n}$ are i.i.d. with $n > k$, full sample design rank $\operatorname{rank}(\boldsymbol{X}) = k$, and $0 < \sigma^{2} = \mathbb{E}[e_{i}^{2}] < \infty$ (treating $\boldsymbol{X}$ as conditioned on when interpreting $\mathbb{E}[\boldsymbol{e}\boldsymbol{e}^{\prime} \mid \boldsymbol{X}] = \sigma^{2}\boldsymbol{I}_{n}$ in part (a), or unconditionally $\mathbb{E}[\boldsymbol{e}\boldsymbol{e}^{\prime}] = \sigma^{2}\boldsymbol{I}_{n}$ under i.i.d. zero-mean errors).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1186-1202; manuscript p. 441.

---

### Exercise 13.26

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.26** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid X]=0$ and $\mathbb{E}\left[e^{2} \mid X\right]=\sigma^{2}$. An econometrician more enterprising than the one in previous question notices that this implies the $n k$ moment conditions

$$
\mathbb{E}\left[X_{i} e_{i}\right]=0, i=1, \ldots, n .
$$

We can write the moments using matrix notation as $\mathbb{E}\left[\overline{\boldsymbol{X}}^{\prime}(\boldsymbol{Y}-\boldsymbol{X} \beta)\right]$ where

$$
\overline{\boldsymbol{X}}=\left(\begin{array}{cccc}
X_{1}^{\prime} & 0 & \cdots & 0 \\
0 & X_{2}^{\prime} & & 0 \\
\vdots & \vdots & & \vdots \\
0 & 0 & \cdots & X_{n}^{\prime}
\end{array}\right) .
$$

Given an $n k \times n k$ weight matrix $\boldsymbol{W}$ this implies a GMM criterion

$$
J(\beta)=(\boldsymbol{Y}-\boldsymbol{X} \beta)^{\prime} \overline{\boldsymbol{X}} \boldsymbol{W} \overline{\boldsymbol{X}}^{\prime}(\boldsymbol{Y}-\boldsymbol{X} \beta) .
$$

(a) Calculate $\Omega=\mathbb{E}\left[\overline{\boldsymbol{X}}^{\prime} \boldsymbol{e} \boldsymbol{e}^{\prime} \overline{\boldsymbol{X}}\right]$.
(b) The econometrician decides to set $\boldsymbol{W}=\Omega^{-}$, the Moore-Penrose generalized inverse of $\Omega$. (See Section A.6.) Note: A useful fact is that for a vector $\boldsymbol{a},\left(\boldsymbol{a} \boldsymbol{a}^{\prime}\right)^{-}=\boldsymbol{a} \boldsymbol{a}^{\prime}\left(\boldsymbol{a}^{\prime} \boldsymbol{a}\right)^{-2}$.
(c) Find the GMM estimator $\widehat{\beta}$ that minimizes $J(\beta)$.
(d) Find a simple expression for the minimized criterion $J(\widehat{\beta})$.
(e) Comment on whether the $\chi^{2}$ approximation from Theorem 13.14 is appropriate for $J(\widehat{\beta})$.

**Note (addendum).** Part (a) writes $\Omega = \mathbb{E}[\overline{\boldsymbol{X}}^{\prime}\boldsymbol{e}\boldsymbol{e}^{\prime}\overline{\boldsymbol{X}}]$ unconditionally, which under i.i.d. sampling with $\mathbb{E}[e^{2} \mid X] = \sigma^{2}$ equals the full-rank block-diagonal matrix $\sigma^{2}(\boldsymbol{I}_{n} \otimes \mathbb{E}[XX^{\prime}])$. Part (b)'s rank-one Moore-Penrose inverse identity $(\boldsymbol{a}\boldsymbol{a}^{\prime})^{-} = \boldsymbol{a}\boldsymbol{a}^{\prime}(\boldsymbol{a}^{\prime}\boldsymbol{a})^{-2}$ applies instead to the conditional variance $\mathbb{E}[\overline{\boldsymbol{X}}^{\prime}\boldsymbol{e}\boldsymbol{e}^{\prime}\overline{\boldsymbol{X}} \mid \boldsymbol{X}] = \sigma^{2}\overline{\boldsymbol{X}}^{\prime}\overline{\boldsymbol{X}} = \sigma^{2}\operatorname{diag}(X_{1}X_{1}^{\prime}, \ldots, X_{n}X_{n}^{\prime})$, treating $\boldsymbol{X}$ as conditioned on.

**Note (addendum).** Mathematical completion (problem hypotheses): Supplementing the addendum on conditional vs unconditional $\Omega$, assume $n > k$, $\operatorname{rank}(\boldsymbol{X}) = k$, $\sigma^{2} > 0$, and $X_{i} \ne 0$ for every $i = 1, \dots, n$ (guaranteed when $X_{i}$ includes an intercept, so $X_{i}^{\prime}X_{i} > 0$ and $(X_{i}X_{i}^{\prime})^{-} = X_{i}X_{i}^{\prime}(X_{i}^{\prime}X_{i})^{-2}$ is well-defined for every observation in part (b)).

**Note.** Section A.6 defines the Moore-Penrose generalized inverse. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1204-1231; manuscript p. 441.

---

### Exercise 13.27

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.12 GMM covariance matrix estimators and standard errors), Definition (13.21 GMM overidentification statistic), Exercise 12.22

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.27** Continuation of Exercise 12.22, based on the empirical work reported in Acemoglu, Johnson, and Robinson (2001).

(a) Re-estimate the model estimated in part (j) by efficient GMM. Use the 2SLS estimates as the first-step for the weight matrix and then calculate the GMM estimator using this weight matrix without further iteration. Report the estimates and standard errors.

(b) Calculate and report the $J$ statistic for overidentification.
(c) Compare the GMM and 2SLS estimates. Discuss your findings.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), "the model estimated in part (j)" refers to the overidentified structural specification of `Exercise 12.22` part (i) (instrumenting *risk* with both $\log(\mathit{mortality})$ and $[\log(\mathit{mortality})]^{2}$, evaluated for instrument strength in part (j)); specify whether the uncentered covariance estimator (13.8) (Stata's *ivregress gmm* default) or centered estimator (13.9) (*center* option) is used for the two-step weight matrix, covariance matrix (13.10)/(13.11), and $J$ statistic.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1233-1238; manuscript p. 441-442.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369)

---

### Exercise 13.28

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.21 GMM overidentification statistic), Exercise 12.24

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.28** Continuation of Exercise 12.24, which involved estimation of a wage equation by 2SLS.

(a) Re-estimate the model in part (a) by efficient GMM. Do the results change meaningfully?
(b) Re-estimate the model in part (d) by efficient GMM. Do the results change meaningfully?
(c) Report the $J$ statistic for overidentification.

**Note (addendum).** Mathematical completion (problem hypotheses): Both part (a) and part (d) of `Exercise 12.24` are overidentified ($2$ and $4$ excluded instruments, respectively, for endogenous schooling; note that if experience $\mathit{age} - \mathit{edu} - 6$ and its square are treated as endogenous in the Card (1995) dataset, instrument counts adjust accordingly as in Table 12.1), so specify whether two-step or iterated GMM and uncentered (13.8) or centered (13.9) weight/covariance matrices are used, and report the overidentification $J$ statistic in part (c) for each overidentified specification.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1240-1244; manuscript p. 442.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)
