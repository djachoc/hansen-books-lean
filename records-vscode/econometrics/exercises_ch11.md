<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch11.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 15 entries (15 Exercise); 15 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 11.1

**Depends on:** Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.5 projection condition and asymptotic score covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.1** Show (11.10) when the errors are conditionally homoskedastic (11.8).

**Referenced equations:**

$$
\mathbb{E}\left[e e^{\prime} \mid X\right]=\Sigma \tag{11.8}
$$

$$
\Omega=\mathbb{E}\left[\bar{X}_{i}^{\prime} \Sigma \bar{X}_{i}\right] \tag{11.10}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e_{i}, X_{1i}, \dots, X_{mi})$ are identically distributed with $\mathbb{E}\|e_{i}\|^{2} < \infty$ and $\max_{1 \le j \le m}\mathbb{E}\|X_{ji}\|^{2} < \infty$ (or fourth moments $\max_{j}\mathbb{E}[e_{ji}^{4}] < \infty$ and $\max_{j}\mathbb{E}\|X_{ji}\|^{4} < \infty$ so $\Omega = \mathbb{E}[\bar{X}_{i}^{\prime}e_{i}e_{i}^{\prime}\bar{X}_{i}]$ is finite prior to simplification), and take $X$ in (11.8) to be the joint union $(X_{1}, \dots, X_{m})$ of all regressors across the $m$ equations so $\bar{X}_{i}$ is $\sigma(X_{i})$-measurable.

**Note.** Asks for a derivation of (11.10) in Result (11.5 simplifications of asymptotic score covariance). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1164-1164; manuscript p. 330.

---

### Exercise 11.2

**Depends on:** Definition (11.2 multivariate regression with common regressors), Definition (11.5 projection condition and asymptotic score covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.2** Show (11.11) when the regressors are common across equations $X_{j}=X$.

**Referenced equations:**

$$
\Omega=\mathbb{E}\left[e e^{\prime} \otimes X X^{\prime}\right] \tag{11.11}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e_{i}, X_{i})$ are identically distributed with common regressor vector $X_{j} = X \in \mathbb{R}^{k}$ across $j = 1, \dots, m$ and $\mathbb{E}[\|X\|^{2}\|e\|^{2}] < \infty$ (for instance $\mathbb{E}\|X\|^{4} < \infty$ and $\mathbb{E}\|e\|^{4} < \infty$) so both $\Omega = \mathbb{E}[\bar{X}_{i}^{\prime}e_{i}e_{i}^{\prime}\bar{X}_{i}]$ and $\mathbb{E}[ee^{\prime} \otimes XX^{\prime}]$ are finite.

**Note.** Asks for a derivation of (11.11) in Result (11.5 simplifications of asymptotic score covariance). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1166-1166; manuscript p. 330.

---

### Exercise 11.3

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.5 projection condition and asymptotic score covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.3** Show (11.12) when the regressors are common across equations $X_{j}=X$ and the errors are conditionally homoskedastic (11.8).

**Referenced equations:**

$$
\mathbb{E}\left[e e^{\prime} \mid X\right]=\Sigma \tag{11.8}
$$

$$
\Omega=\Sigma \otimes \mathbb{E}\left[X X^{\prime}\right] \tag{11.12}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e_{i}, X_{i})$ are identically distributed with common regressor vector $X_{j} = X \in \mathbb{R}^{k}$ across $j = 1, \dots, m$, $\mathbb{E}\|X\|^{2} < \infty$, and $\mathbb{E}\|e\|^{2} < \infty$ (together with $\mathbb{E}[\|X\|^{2}\|e\|^{2}] < \infty$ if starting from unconditioned $\Omega = \mathbb{E}[\bar{X}_{i}^{\prime}e_{i}e_{i}^{\prime}\bar{X}_{i}]$) so $\Sigma$, $\mathbb{E}[XX^{\prime}]$, and $\Omega$ are finite.

**Note.** Asks for a derivation of (11.12) in Result (11.5 simplifications of asymptotic score covariance). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1168-1168; manuscript p. 330.

---

### Exercise 11.4

**Depends on:** Definition (11.2 multivariate regression system), Result (11.3 matrix representation of systems least squares), Definition (11.5 projection condition and asymptotic score covariance), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.4** Prove Theorem 11.1.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret `Assumption 7.2` in its $m$-equation multivariate form: $(Y_{i}, X_{1i}, \dots, X_{mi})_{i=1}^{n}$ are i.i.d. Borel-measurable tuples satisfying $\max_{1 \le j \le m}\mathbb{E}[Y_{ji}^{4}] < \infty$, $\max_{1 \le j \le m}\mathbb{E}\|X_{ji}\|^{4} < \infty$, $\mathbb{E}[X_{ji}X_{ji}^{\prime}] > 0$ for every $j = 1, \dots, m$, and the equation-by-equation projection condition $\mathbb{E}[X_{ji}e_{ji}] = 0$ (11.9).

**Note.** Asks for a proof of Theorem 11.1. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1170-1170; manuscript p. 330.

---

### Exercise 11.5

**Depends on:** Definition (11.2 multivariate regression with common regressors), Theorem 11.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.5** Show (11.13) when the regressors are common across equations $X_{j}=X$.

**Referenced equations:**

$$
\boldsymbol{Q}=\boldsymbol{I}_{m} \otimes \mathbb{E}\left[X X^{\prime}\right] \tag{11.13}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}\|X\|^{2} < \infty$ with common regressor vector $X_{j} = X \in \mathbb{R}^{k}$ across all $m$ equations so both $\mathbb{E}[XX^{\prime}]$ and $\boldsymbol{Q} = \mathbb{E}[\bar{X}^{\prime}\bar{X}]$ exist and are finite.

**Note.** Asks for a derivation of (11.13) in Result (11.5 asymptotic variance simplifications with common regressors). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1172-1172; manuscript p. 330.

---

### Exercise 11.6

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.4 finite-sample expectation and variance of systems least squares), Theorem 11.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.6** Show (11.14) when the regressors are common across equations $X_{j}=X$ and the errors are conditionally homoskedastic (11.8).

**Referenced equations:**

$$
\mathbb{E}\left[e e^{\prime} \mid X\right]=\Sigma \tag{11.8}
$$

$$
\boldsymbol{V}_{\beta}=\Sigma \otimes\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-1} \tag{11.14}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume common-regressor `Assumption 7.2` ($\mathbb{E}\|X\|^{4} < \infty$, $\max_{1 \le j \le m}\mathbb{E}[Y_{j}^{4}] < \infty$, and positive definiteness $\mathbb{E}[XX^{\prime}] > 0$ so $(\mathbb{E}[XX^{\prime}])^{-1}$ exists) together with conditional homoskedasticity (11.8).

**Note.** Asks for a derivation of (11.14) in Result (11.5 asymptotic variance simplifications with common regressors). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1174-1174; manuscript p. 330.

---

### Exercise 11.7

**Depends on:** Theorem 11.1, Definition (11.5 plug-in estimator of cross-equation parameter function), Assumption 7.2, Assumption 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.7** Prove Theorem 11.2.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret `Assumption 7.2` in its $m$-equation system form (as in `Exercise 11.4`) and `Assumption 7.3` on the stacked parameter space $\mathbb{R}^{\bar{k}}$ ($\bar{k} = \sum_{j=1}^{m}k_{j}$), with $r : U \to \mathbb{R}^{q}$ continuously differentiable on an open neighborhood $U \subseteq \mathbb{R}^{\bar{k}}$ of the true parameter $\beta$.

**Note.** Asks for a proof of Theorem 11.2. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1176-1176; manuscript p. 330.

---

### Exercise 11.8

**Depends on:** Theorem 11.1, Definition (11.6 covariance matrix estimators for systems least squares), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.8** Prove Theorem 11.3.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret `Assumption 7.2` in its $m$-equation system form (with equation-by-equation projection (11.9)) and define the target matrix $\boldsymbol{V}_{\beta}^{0} := \boldsymbol{Q}^{-1}\mathbb{E}[\bar{X}_{i}^{\prime}\Sigma\bar{X}_{i}]\boldsymbol{Q}^{-1}$ with $\Sigma := \mathbb{E}[e_{i}e_{i}^{\prime}]$ (conditional homoskedasticity (11.8) is not required for convergence of $n\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0}$ to $\boldsymbol{V}_{\beta}^{0}$).

**Note.** Asks for a proof of Theorem 11.3. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1178-1178; manuscript p. 330.

---

### Exercise 11.9

**Depends on:** Definition (11.7 systems GLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.9** Show that (11.16) follows from the steps described.

**Referenced equations:**

$$
\begin{aligned}
Y & =\bar{X} \beta+e  \tag{11.15}\\
\mathbb{E}[e \mid X] & =0 \\
\mathbb{E}\left[e e^{\prime} \mid X\right] & =\Sigma .
\end{aligned}
$$

$$
\widehat{\beta}_{\mathrm{gls}}=\left(\sum_{i=1}^{n} \bar{X}_{i}^{\prime} \Sigma^{-1} \bar{X}_{i}\right)^{-1}\left(\sum_{i=1}^{n} \bar{X}_{i}^{\prime} \Sigma^{-1} Y_{i}\right) . \tag{11.16}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Sigma \in \mathbb{R}^{m \times m}$ is symmetric positive definite ($\Sigma > 0$, so $\Sigma^{-1/2} > 0$ exists) and $\sum_{i=1}^{n}\bar{X}_{i}^{\prime}\Sigma^{-1}\bar{X}_{i}$ is nonsingular (equivalently $\operatorname{rank}(\overline{\boldsymbol{X}}) = \bar{k}$).

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1180-1180; manuscript p. 330.

---

### Exercise 11.10

**Depends on:** Definition (11.7 systems GLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.10** Show that (11.17) follows from the steps described.

**Referenced equations:**

$$
\widehat{\beta}_{\mathrm{gls}}=\left(\overline{\boldsymbol{X}}^{\prime}\left(\boldsymbol{I}_{n} \otimes \Sigma^{-1}\right) \overline{\boldsymbol{X}}\right)^{-1}\left(\overline{\boldsymbol{X}}^{\prime}\left(\boldsymbol{I}_{n} \otimes \Sigma^{-1}\right) \boldsymbol{Y}\right) \tag{11.17}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume mutually independent observations $(Y_{i}, X_{1i}, \dots, X_{mi})_{i=1}^{n}$ satisfying (11.15) (so $\operatorname{var}[\boldsymbol{e} \mid \boldsymbol{X}] = \boldsymbol{I}_{n} \otimes \Sigma$), $\Sigma > 0$, and $\operatorname{rank}(\overline{\boldsymbol{X}}) = \bar{k}$ so $\overline{\boldsymbol{X}}^{\prime}(\boldsymbol{I}_{n} \otimes \Sigma^{-1})\overline{\boldsymbol{X}}$ is nonsingular.

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1182-1182; manuscript p. 330.

---

### Exercise 11.11

**Depends on:** Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.7 SUR and iterated SUR estimators), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.11** Prove Theorem 11.4.

**Referenced equations:**

$$
\mathbb{E}\left[e e^{\prime} \mid X\right]=\Sigma \tag{11.8}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to $m$-equation `Assumption 7.2` and conditional homoskedasticity (11.8) given the union $X_{i} = (X_{1i}, \dots, X_{mi})$, assume $\Sigma > 0$ (so $\Sigma^{-1}$ and $\boldsymbol{V}_{\beta}^{*}$ exist) and system exogeneity $\mathbb{E}[e_{i} \mid X_{i}] = 0$ from (11.15)—or at minimum cross-equation orthogonality $\mathbb{E}[X_{ji}e_{\ell i}] = 0$ for all $j, \ell \in \{1, \dots, m\}$, since equation-by-equation projection (11.9) alone does not ensure consistency of $\widehat{\beta}_{\mathrm{sur}}$.

**Note.** Asks for a proof of Theorem 11.4. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1184-1184; manuscript p. 330.

---

### Exercise 11.12

**Depends on:** Theorem 11.1, Theorem 11.4, Assumption 7.2, Result (Matrix Cauchy-Schwarz Inequality B.33)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.12** Prove Theorem 11.5.

**Referenced equations:**

$$
\mathbb{E}\left[e e^{\prime} \mid X\right]=\Sigma \tag{11.8}
$$

$$
\mathbb{E}\left[Y X^{\prime}\right]\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-} \mathbb{E}\left[X Y^{\prime}\right] \leq \mathbb{E}\left[Y Y^{\prime}\right] . \tag{B.33}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: First, show that it is sufficient to show that

$$
\mathbb{E}\left[\bar{X}^{\prime} \bar{X}\right]\left(\mathbb{E}\left[\bar{X}^{\prime} \Sigma^{-1} \bar{X}\right]\right)^{-1} \mathbb{E}\left[\bar{X}^{\prime} \bar{X}\right] \leq \mathbb{E}\left[\bar{X}^{\prime} \Sigma \bar{X}\right] .
$$

Second, rewrite this equation using the transformations $U=\Sigma^{1 / 2} \bar{X}$ and $V=\Sigma^{1 / 2} \bar{X}$, and then apply the matrix Cauchy-Schwarz inequality (B.33).

**Note (printed slip).** In the hint, both transformations use a positive exponent $U=\Sigma^{1/2}\bar{X}$ and $V=\Sigma^{1/2}\bar{X}$; one exponent must be negative (read $U=\Sigma^{-1/2}\bar{X}$ and $V=\Sigma^{1/2}\bar{X}$) so that $\mathbb{E}[U^{\prime}V]=\mathbb{E}[\bar{X}^{\prime}\bar{X}]$ and $\mathbb{E}[U^{\prime}U]=\mathbb{E}[\bar{X}^{\prime}\Sigma^{-1}\bar{X}]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Sigma > 0$, $\mathbb{E}\|\bar{X}\|_{F}^{2} < \infty$, and $\boldsymbol{Q} = \mathbb{E}[\bar{X}^{\prime}\bar{X}] > 0$ (along with $m$-equation `Assumption 7.2`, $\mathbb{E}[e \mid X] = 0$, and (11.8) for the asymptotic efficiency conclusion), and use the printed-slip-corrected transformation $U = \Sigma^{-1/2}\bar{X}$ and $V = \Sigma^{1/2}\bar{X}$ in the hint.

**Note.** Asks for a proof of Theorem 11.5. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1186-1186; manuscript p. 331.

---

### Exercise 11.13

**Depends on:** Theorem 11.4, Definition (11.7 SUR covariance matrix estimator), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.13** Prove Theorem 11.6.

**Referenced equations:**

$$
\mathbb{E}\left[e e^{\prime} \mid X\right]=\Sigma \tag{11.8}
$$

**Note (addendum).** Theorem 11.6 prints the limit of $n\widehat{\boldsymbol{V}}_{\widehat{\beta}}$ as $\boldsymbol{V}_{\beta}$ rather than $\boldsymbol{V}_{\beta}^{*}=\left(\mathbb{E}\left[\bar{X}^{\prime}\Sigma^{-1}\bar{X}\right]\right)^{-1}$; under Assumption 7.2 and (11.8), the exercise establishes $n\widehat{\boldsymbol{V}}_{\widehat{\beta}}\underset{p}{\longrightarrow}\boldsymbol{V}_{\beta}^{*}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $m$-equation `Assumption 7.2` and $\Sigma = \mathbb{E}[e_{i}e_{i}^{\prime}] > 0$ (together with $\mathbb{E}[e_{i} \mid X_{i}] = 0$ and (11.8)), and read the probability limit in `Theorem 11.6` as $\boldsymbol{V}_{\beta}^{*} = (\mathbb{E}[\bar{X}^{\prime}\Sigma^{-1}\bar{X}])^{-1}$.

**Note.** Asks for a proof of Theorem 11.6. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1196-1196; manuscript p. 331.

---

### Exercise 11.14

**Depends on:** Definition (11.3 matrix least squares estimator with common regressors), Theorem 11.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.14** Take the model

$$
\begin{aligned}
Y & =\pi^{\prime} \beta+e \\
\pi & =\mathbb{E}[X \mid Z]=\Gamma^{\prime} Z \\
\mathbb{E}[e \mid Z] & =0
\end{aligned}
$$

where $Y$ is scalar, $X$ is a $k$ vector and $Z$ is an $\ell$ vector. $\beta$ and $\pi$ are $k \times 1$ and $\Gamma$ is $\ell \times k$. The sample is $\left(Y_{i}, X_{i}, Z_{i}: i=1, \ldots, n\right)$ with $\pi_{i}$ unobserved.

Consider the estimator $\widehat{\beta}$ for $\beta$ by OLS of $Y$ on $\widehat{\pi}=\widehat{\Gamma}^{\prime} Z$ where $\widehat{\Gamma}$ is the OLS coefficient from the multivariate regression of $X$ on $Z$.

(a) Show that $\widehat{\beta}$ is consistent for $\beta$.

(b) Find the asymptotic distribution $\sqrt{n}(\widehat{\beta}-\beta)$ as $n \rightarrow \infty$ assuming that $\beta=0$.

(c) Why is the assumption $\beta=0$ an important simplifying condition in part (b)?

(d) Using the result in (c) construct an appropriate asymptotic test for the hypothesis $\mathbb{H}_{0}: \beta=0$.

**Note (printed slip).** Part (d) prints 'Using the result in (c)'; read 'Using the result in (b)', which derives the null asymptotic distribution under $\beta=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ are i.i.d. Borel-measurable tuples satisfying $\mathbb{E}[Y_{i}^{4}] < \infty$, $\mathbb{E}\|X_{i}\|^{4} < \infty$, $\mathbb{E}\|Z_{i}\|^{4} < \infty$, $\mathbb{E}[Z_{i}Z_{i}^{\prime}] > 0$ ($\ell \times \ell$ positive definite), and $\operatorname{rank}(\Gamma) = k \le \ell$ (so $\mathbb{E}[\pi_{i}\pi_{i}^{\prime}] = \Gamma^{\prime}\mathbb{E}[Z_{i}Z_{i}^{\prime}]\Gamma > 0$ identifies $\beta$ in part (a)), together with positive definiteness of the null score covariance $\mathbb{E}[e_{i}^{2}\pi_{i}\pi_{i}^{\prime}] > 0$ (or conditional homoskedasticity $\mathbb{E}[e_{i}^{2} \mid Z_{i}] = \sigma_{e}^{2} > 0$) in part (d) so the asymptotic test statistic is nonsingular.

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1198-1218; manuscript p. 331.

---

### Exercise 11.15

**Depends on:** Definition (11.3 systems least squares estimator), Theorem 11.1, Theorem 11.2, Definition (11.6 covariance matrix estimators for systems least squares), Definition (11.6 delta-method covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.15** The observations are i.i.d., $\left(Y_{1 i}, Y_{2 i}, X_{i}: i=1, \ldots, n\right)$. The dependent variables $Y_{1}$ and $Y_{2}$ are real-valued. The regressor $X$ is a $k$-vector. The model is the two-equation system

$$
\begin{aligned}
Y_{1} & =X^{\prime} \beta_{1}+e_{1} \\
\mathbb{E}\left[X e_{1}\right] & =0 \\
Y_{2} & =X^{\prime} \beta_{2}+e_{2} \\
\mathbb{E}\left[X e_{2}\right] & =0 .
\end{aligned}
$$

(a) What are the appropriate estimators $\widehat{\beta}_{1}$ and $\widehat{\beta}_{2}$ for $\beta_{1}$ and $\beta_{2}$ ?

(b) Find the joint asymptotic distribution of $\widehat{\beta}_{1}$ and $\widehat{\beta}_{2}$.

(c) Describe a test for $\mathbb{H}_{0}: \beta_{1}=\beta_{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[Y_{1}^{4}] < \infty$, $\mathbb{E}[Y_{2}^{4}] < \infty$, $\mathbb{E}\|X\|^{4} < \infty$, $\mathbb{E}[XX^{\prime}] > 0$, and in part (c) positive definiteness $\mathbb{E}[(e_{1} - e_{2})^{2}XX^{\prime}] > 0$ (ruling out $e_{1} = e_{2}$ $\mathbb{P}$-a.s.) so the asymptotic variance of $\widehat{\beta}_{1} - \widehat{\beta}_{2}$ is invertible.

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1220-1235; manuscript p. 331.
