<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch04.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 26 entries (26 Exercise); 26 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 4.1

**Depends on:** Definition 4.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.1** For some integer $k$, set $\mu_{k}=\mathbb{E}\left[Y^{k}\right]$.

(a) Construct an estimator $\widehat{\mu}_{k}$ for $\mu_{k}$.

(b) Show that $\widehat{\mu}_{k}$ is unbiased for $\mu_{k}$.

(c) Calculate the variance of $\widehat{\mu}_{k}$, say $\operatorname{var}\left[\widehat{\mu}_{k}\right]$. What assumption is needed for $\operatorname{var}\left[\widehat{\mu}_{k}\right]$ to be finite?

(d) Propose an estimator of $\operatorname{var}\left[\widehat{\mu}_{k}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. random sample $Y_{1}, \dots, Y_{n}$ (`Assumption 4.1`) with $n \ge 1$ ($n \ge 2$ for an unbiased variance estimator in part (d)), positive integer $k \ge 1$, and $\mathbb{E}|Y|^{k} < \infty$ so that $\mu_{k} = \mathbb{E}[Y^{k}] \in \mathbb{R}$ is finite in parts (a)–(b).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1748-1756; manuscript p. 134.

---

### Exercise 4.2

**Depends on:** Assumption 4.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.2** Calculate $\mathbb{E}\left[(\bar{Y}-\mu)^{3}\right]$, the skewness of $\bar{Y}$. Under what condition is it zero?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge 1$ and $\mathbb{E}|Y|^{3} < \infty$ under `Assumption 4.1` so that $\mu = \mathbb{E}[Y]$ and the third central moment $\mathbb{E}[(\bar{Y} - \mu)^{3}]$ exist and are finite (note the exercise calls the unstandardized third central moment $\mathbb{E}[(\bar{Y} - \mu)^{3}]$ 'skewness', whereas standardized skewness divides by $(\operatorname{var}[\bar{Y}])^{3/2}$ and additionally requires $\operatorname{var}[Y] > 0$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1758-1758; manuscript p. 134.

---

### Exercise 4.3

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.3** Explain the difference between $\bar{Y}$ and $\mu$. Explain the difference between $n^{-1} \sum_{i=1}^{n} X_{i} X_{i}^{\prime}$ and $\mathbb{E}\left[X_{i} X_{i}^{\prime}\right]$.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1760-1760; manuscript p. 134.

---

### Exercise 4.4

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.4** True or False. If $Y=X^{\prime} \beta+e, X \in \mathbb{R}, \mathbb{E}[e \mid X]=0$, and $\widehat{e}_{i}$ is the OLS residual from the regression of $Y_{i}$ on $X_{i}$, then $\sum_{i=1}^{n} X_{i}^{2} \widehat{e}_{i}=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of the OLS residuals $\widehat{e}_{i}$ from regressing $Y_{i}$ on scalar $X_{i}$ ($i = 1, \dots, n$) requires $\sum_{i=1}^{n}X_{i}^{2} > 0$ ($n \ge 1$, or $\sum_{i=1}^{n}(X_{i} - \bar{X})^{2} > 0$ with $n \ge 2$ if an intercept is included).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1762-1762; manuscript p. 134.

---

### Exercise 4.5

**Depends on:** Definition (4.9 generalized linear regression covariance model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.5** Prove (4.20) and (4.21).

**Referenced equations:**

$$
\begin{gathered}
\mathbb{E}[\widehat{\beta} \mid \boldsymbol{X}]=\beta  \tag{4.20}
\end{gathered}
$$

$$
\begin{gathered}
\operatorname{var}[\widehat{\beta} \mid \boldsymbol{X}]=\sigma^{2}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{X}^{\prime} \Sigma \boldsymbol{X}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \tag{4.21}
\end{gathered}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$ and $\operatorname{rank}(\boldsymbol{X}) = k$ on the conditioning event (so $(\boldsymbol{X}'\boldsymbol{X})^{-1}$ exists), together with (4.17)–(4.19) for $0 \le \sigma^{2} < \infty$ and $\sigma(\boldsymbol{X})$-measurable symmetric $\Sigma \ge \mathbf{0}$ satisfying $\operatorname{tr}(\Sigma) < \infty$ a.s.

**Note.** Asks for a proof of the two OLS moment formulas (4.20) and (4.21). Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1764-1764; manuscript p. 134.

---

### Exercise 4.6

**Depends on:** Definition (4.8 linear estimator), Definition (4.9 generalized linear regression covariance model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.6** Prove Theorem 4.5 under the restriction to linear estimators.

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$ on the conditioning event, $0 \le \sigma^{2} < \infty$, and $\sigma(\boldsymbol{X})$-measurable symmetric positive definite $\Sigma > \mathbf{0}$ in (4.17)–(4.19), with linear estimators $\widetilde{\beta} = \boldsymbol{A}(\boldsymbol{X})'\boldsymbol{Y}$ ($\boldsymbol{A}(\boldsymbol{X}) \in \mathbb{R}^{n \times k}$ $\sigma(\boldsymbol{X})$-measurable) required to satisfy $\mathbb{E}[\widetilde{\beta} \mid \boldsymbol{X}] = \beta$ for all $\beta \in \mathbb{R}^{k}$.

**Note.** Asks for a proof of Theorem 4.5 for linear estimators. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1766-1766; manuscript p. 134.

---

### Exercise 4.7

**Depends on:** Definition (4.9 generalized least squares estimator), Definition (4.9 generalized linear regression covariance model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.7** Let $\widetilde{\beta}$ be the GLS estimator (4.22) under the assumptions (4.18) and (4.19). Assume that $\Sigma$ is known and $\sigma^{2}$ is fdunknown. Define the residual vector $\widetilde{\boldsymbol{e}}=\boldsymbol{Y}-\boldsymbol{X} \widetilde{\beta}$, and an estimator for $\sigma^{2}$

$$
\widetilde{\sigma}^{2}=\frac{1}{n-k} \widetilde{\boldsymbol{e}}^{\prime} \Sigma^{-1} \widetilde{\boldsymbol{e}} .
$$

(a) Show (4.23).

(b) Show (4.24).

(c) Prove that $\widetilde{\boldsymbol{e}}=\boldsymbol{M}_{1} \boldsymbol{e}$, where $\boldsymbol{M}_{1}=\boldsymbol{I}-\boldsymbol{X}\left(\boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \Sigma^{-1}$.

(d) Prove that $\boldsymbol{M}_{1}^{\prime} \Sigma^{-1} \boldsymbol{M}_{1}=\Sigma^{-1}-\Sigma^{-1} \boldsymbol{X}\left(\boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \Sigma^{-1}$.

(e) Find $\mathbb{E}\left[\widetilde{\sigma}^{2} \mid \boldsymbol{X}\right]$.

(f) Is $\widetilde{\sigma}^{2}$ a reasonable estimator for $\sigma^{2}$ ?

**Referenced equations:**

$$
\begin{aligned}
\widetilde{\beta}_{\text {gls }} & =\left(\widetilde{\boldsymbol{X}}^{\prime} \widetilde{\boldsymbol{X}}\right)^{-1} \widetilde{\boldsymbol{X}}^{\prime} \widetilde{\boldsymbol{Y}} \\
& =\left(\left(\Sigma^{-1 / 2} \boldsymbol{X}\right)^{\prime}\left(\Sigma^{-1 / 2} \boldsymbol{X}\right)\right)^{-1}\left(\Sigma^{-1 / 2} \boldsymbol{X}\right)^{\prime}\left(\Sigma^{-1 / 2} \boldsymbol{Y}\right) \\
& =\left(\boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{Y} . \tag{4.22}
\end{aligned}
$$

$$
\begin{gathered}
\mathbb{E}[\boldsymbol{e} \mid \boldsymbol{X}]=0  \tag{4.18}
\end{gathered}
$$

$$
\begin{gathered}
\operatorname{var}[\boldsymbol{e} \mid \boldsymbol{X}]=\Sigma \sigma^{2} \tag{4.19}
\end{gathered}
$$

$$
\begin{gathered}
\mathbb{E}\left[\widetilde{\beta}_{\text {gls }} \mid \boldsymbol{X}\right]=\beta  \tag{4.23}
\end{gathered}
$$

$$
\begin{gathered}
\operatorname{var}\left[\widetilde{\beta}_{\text {gls }} \mid \boldsymbol{X}\right]=\sigma^{2}\left(\boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{X}\right)^{-1} . \tag{4.24}
\end{gathered}
$$

**Note (printed slip).** The exercise prints “σ² is fdunknown”. Read “σ² is unknown”.

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $\widetilde{\beta}_{\mathrm{gls}}$ and $\widetilde{\sigma}^{2} = (n - k)^{-1}\widetilde{\boldsymbol{e}}'\Sigma^{-1}\widetilde{\boldsymbol{e}}$ requires **strict** degrees-of-freedom inequality $n > k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$ on the conditioning event, $\sigma^{2} \in (0, \infty)$, and known $\sigma(\boldsymbol{X})$-measurable symmetric positive definite $\Sigma > \mathbf{0}$.

**Note.** Parts (a) and (b) ask for a proof of the two GLS moment formulas. Parts (c)–(f) concern the residuals and the scale estimator. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1768-1784; manuscript p. 134-135.

---

### Exercise 4.8

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.8** Let $\left(Y_{i}, X_{i}\right)$ be a random sample with $\mathbb{E}[Y \mid X]=X^{\prime} \beta$. Consider the **Weighted Least Squares** (WLS) estimator $\widetilde{\beta}_{\text {wls }}=\left(\boldsymbol{X}^{\prime} \boldsymbol{W} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{X}^{\prime} \boldsymbol{W} \boldsymbol{Y}\right)$ where $\boldsymbol{W}=\operatorname{diag}\left(w_{1}, \ldots, w_{n}\right)$ and $w_{i}=X_{j i}^{-2}$, where $X_{j i}$ is one of the $X_{i}$.

(a) In which contexts would $\widetilde{\beta}_{\text {wls }}$ be a good estimator?

(b) Using your intuition, in which situations do you expect $\widetilde{\beta}_{\text {wls }}$ to perform better than OLS?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $w_{i} = X_{ji}^{-2}$ and $\widetilde{\beta}_{\mathrm{wls}} = (\boldsymbol{X}'\boldsymbol{W}\boldsymbol{X})^{-1}(\boldsymbol{X}'\boldsymbol{W}\boldsymbol{Y})$ requires $n \ge k \ge 1$, $\mathbb{P}(X_{ji} \ne 0) = 1$ (preventing division by zero in $w_{i}$), $\operatorname{rank}(\boldsymbol{X}) = k$ on the conditioning event (which ensures $\boldsymbol{X}'\boldsymbol{W}\boldsymbol{X} > \mathbf{0}$ since $w_{i} > 0$), and $\mathbb{E}[Y^{2} \mid X] < \infty$ a.s.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1786-1790; manuscript p. 135.

---

### Exercise 4.9

**Depends on:** Assumption 4.3, Definition (4.10 standardized residuals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.9** Show (4.32) in the homoskedastic regression model.

**Referenced equations:**

$$
\mathbb{E}\left[\bar{\sigma}^{2} \mid \boldsymbol{X}\right]=\sigma^{2} \tag{4.32}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n > k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3`, $\operatorname{rank}(\boldsymbol{X}) = k$, and $\max_{1 \le i \le n} h_{ii} < 1$ on the conditioning event so that $\bar{e}_{i} = (1 - h_{ii})^{-1/2}\widehat{e}_{i}$ and $\bar{\sigma}^{2}$ are well-defined.

**Note.** Asks for a proof of (4.32), the statement of Result (4.11 unbiasedness of standardized residual variance estimator), in the homoskedastic regression model. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1792-1792; manuscript p. 135.

---

### Exercise 4.10

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.10** Prove (4.40).

**Referenced equations:**

$$
\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 0}<\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 2}<\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 3} . \tag{4.40}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $\mathrm{HC0}$, $\mathrm{HC2}$, and $\mathrm{HC3}$ requires $n > k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$, and $\max_{1 \le i \le n} h_{ii} < 1$; furthermore, while weak positive semidefiniteness ($\le$) holds for all outcome vectors $\boldsymbol{Y} \in \mathbb{R}^{n}$, strict positive definiteness ($<$ as printed in (4.40)) additionally requires $\operatorname{span}\{X_{i} : h_{ii} > 0 \text{ and } \widehat{e}_{i} \ne 0\} = \mathbb{R}^{k}$ (for instance $\widehat{e}_{i} \ne 0$ for all $i = 1, \dots, n$).

**Note.** Asks for a proof of (4.40). Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1794-1794; manuscript p. 135.

---

### Exercise 4.11

**Depends on:** Assumption 4.3, Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.11** Show (4.41) in the homoskedastic regression model.

**Referenced equations:**

$$
\mathbb{E}\left[\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 2} \mid \boldsymbol{X}\right]=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \sigma^{2} . \tag{4.41}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n > k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3`, $\operatorname{rank}(\boldsymbol{X}) = k$, and $\max_{1 \le i \le n} h_{ii} < 1$ on the conditioning event so that $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC2}}$ exists.

**Note.** Asks for a proof of (4.41), the statement of Result (4.14 unbiasedness of HC2), in the homoskedastic regression model. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1796-1796; manuscript p. 135.

---

### Exercise 4.12

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.12** Let $\mu=\mathbb{E}[Y], \sigma^{2}=\mathbb{E}\left[(Y-\mu)^{2}\right]$ and $\mu_{3}=\mathbb{E}\left[(Y-\mu)^{3}\right]$ and consider the sample mean $\bar{Y}=$ $\frac{1}{n} \sum_{i=1}^{n} Y_{i}$. Find $\mathbb{E}\left[(\bar{Y}-\mu)^{3}\right]$ as a function of $\mu, \sigma^{2}, \mu_{3}$ and $n$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y_{1}, \dots, Y_{n}$ is an i.i.d. random sample (`Assumption 4.1`, omitted from the printed statement) with $n \ge 1$ and $\mathbb{E}|Y|^{3} < \infty$ so that $\mu, \sigma^{2}, \mu_{3}$, and $\mathbb{E}[(\bar{Y} - \mu)^{3}]$ are finite.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1798-1798; manuscript p. 135.

---

### Exercise 4.13

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.13** Take the simple regression model $Y=X \beta+e, X \in \mathbb{R}, \mathbb{E}[e \mid X]=0$. Define $\sigma_{i}^{2}=\mathbb{E}\left[e_{i}^{2} \mid X_{i}\right]$ and $\mu_{3 i}=\mathbb{E}\left[e_{i}^{3} \mid X_{i}\right]$ and consider the OLS coefficient $\widehat{\beta}$. Find $\mathbb{E}\left[(\widehat{\beta}-\beta)^{3} \mid \boldsymbol{X}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{1}, X_{1}), \dots, (Y_{n}, X_{n})$ are i.i.d. (`Assumption 4.1`, omitted from the printed statement) with $n \ge 1$, $\sum_{i=1}^{n}X_{i}^{2} > 0$ on the conditioning event, and $\mathbb{E}[|e_{i}|^{3} \mid X_{i}] < \infty$ a.s. so $\sigma_{i}^{2}, \mu_{3i}$, and $\mathbb{E}[(\widehat{\beta} - \beta)^{3} \mid \boldsymbol{X}]$ exist and are finite.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1800-1800; manuscript p. 135.

---

### Exercise 4.14

**Depends on:** Theorem 4.1, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.14** Take a regression model $Y=X \beta+e$ with $\mathbb{E}[e \mid X]=0$ and i.i.d. observations ( $Y_{i}, X_{i}$ ) and scalar $X$. The parameter of interest is $\theta=\beta^{2}$. Consider the OLS estimators $\widehat{\beta}$ and $\widehat{\theta}=\widehat{\beta}^{2}$.

(a) Find $\mathbb{E}[\widehat{\theta} \mid \boldsymbol{X}]$ using our knowledge of $\mathbb{E}[\widehat{\beta} \mid \boldsymbol{X}]$ and $V_{\widehat{\beta}}=\operatorname{var}[\widehat{\beta} \mid \boldsymbol{X}]$. Is $\widehat{\theta}$ biased for $\theta$ ?

(b) Suggest an (approximate) biased-corrected estimator $\widehat{\theta}^{*}$ using an estimator $\widehat{V}_{\widehat{\beta}}$ for $V_{\widehat{\beta}}$.

(c) For $\widehat{\theta}^{*}$ to be potentially unbiased, which estimator of $V_{\widehat{\beta}}$ is most appropriate?

Under which conditions is $\widehat{\theta}^{*}$ unbiased?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n > 1$, $\sum_{i=1}^{n}X_{i}^{2} > 0$ on the conditioning event (plus $\max_{1 \le i \le n} h_{ii} < 1$ when considering leverage-rescaled variance estimators in part (c)), and $\mathbb{E}[e_{i}^{2} \mid X_{i}] < \infty$ a.s.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1802-1810; manuscript p. 135.

---

### Exercise 4.15

**Depends on:** Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.15** Consider an i.i.d. sample $\left\{Y_{i}, X_{i}\right\} i=1, \ldots, n$ where $X$ is $k \times 1$. Assume the linear conditional expectation model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid X]=0$. Assume that $n^{-1} \boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{k}$ (orthonormal regressors). Consider the OLS estimator $\widehat{\beta}$.

(a) Find $\boldsymbol{V}_{\widehat{\beta}}=\operatorname{var}[\widehat{\beta}]$

(b) In general, are $\widehat{\beta}_{j}$ and $\widehat{\beta}_{\ell}$ for $j \neq \ell$ correlated or uncorrelated?

(c) Find a sufficient condition so that $\widehat{\beta}_{j}$ and $\widehat{\beta}_{\ell}$ for $j \neq \ell$ are uncorrelated.

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$ and $\mathbb{E}[e_{i}^{2} \mid X_{i}] = \sigma^{2}(X_{i}) \in (0, \infty)$ a.s.; note also that because $n^{-1}\boldsymbol{X}'\boldsymbol{X} = \boldsymbol{I}_{k}$ is a sample realization constraint (which cannot hold unconditionally for i.i.d. draws $X_{i}$ when $k \ge 2$), $\boldsymbol{V}_{\widehat{\beta}} = \operatorname{var}[\widehat{\beta}]$ in part (a) and correlations in parts (b)–(c) are evaluated **conditionally on $\boldsymbol{X}$** (`Theorem 4.2`).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1812-1818; manuscript p. 135.

---

### Exercise 4.16

**Depends on:** Assumption 4.3, Definition 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.16** Take the linear homoskedastic CEF

$$
\begin{aligned}
Y^{*} & =X^{\prime} \beta+e  \tag{4.63}\\
\mathbb{E}[e \mid X] & =0 \\
\mathbb{E}\left[e^{2} \mid X\right] & =\sigma^{2}
\end{aligned}
$$

and suppose that $Y^{*}$ is measured with error. Instead of $Y^{*}$, we observe $Y=Y^{*}+u$ where $u$ is measurement error. Suppose that $e$ and $u$ are independent and

$$
\begin{aligned}
\mathbb{E}[u \mid X] & =0 \\
\mathbb{E}\left[u^{2} \mid X\right] & =\sigma_{u}^{2}(X)
\end{aligned}
$$

(a) Derive an equation for $Y$ as a function of $X$. Be explicit to write the error term as a function of the structural errors $e$ and $u$. What is the effect of this measurement error on the model (4.63)?

(b) Describe the effect of this measurement error on OLS estimation of $\beta$ in the feasible regression of the observed $Y$ on $X$.

(c) Describe the effect (if any) of this measurement error on standard error calculation for $\widehat{\beta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y_{i}, X_{i})_{i=1}^{n}$ (`Assumption 4.1`) with $n > k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$ on the conditioning event, $\mathbb{E}\|X\|^{2} < \infty$, $\mathbb{E}[\sigma_{u}^{2}(X)] < \infty$, and **conditional** independence $e \perp u \mid X$ (or $\mathbb{E}[eu \mid X] = 0$ a.s., since unconditional independence $e \perp u$ alone does not guarantee $\mathbb{E}[eu \mid X] = 0$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1820-1843; manuscript p. 135-136.

---

### Exercise 4.17

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.17** Suppose that for the random variables $(Y, X)$ with $X>0$ an economic model implies

$$
\mathbb{E}[Y \mid X]=(\gamma+\theta X)^{1 / 2} . \tag{4.64}
$$

A friend suggests that you estimate $\gamma$ and $\theta$ by the linear regression of $Y^{2}$ on $X$, that is, to estimate the equation

$$
Y^{2}=\alpha+\beta X+e . \tag{4.65}
$$

(a) Investigate your friend's suggestion. Define $u=Y-(\gamma+\theta X)^{1 / 2}$. Show that $\mathbb{E}[u \mid X]=0$ is implied by (4.64).

(b) Use $Y=(\gamma+\theta X)^{1 / 2}+u$ to calculate $\mathbb{E}\left[Y^{2} \mid X\right]$. What does this tell you about the implied equation (4.65)?

(c) Can you recover either $\gamma$ and/or $\theta$ from estimation of (4.65)? Are additional assumptions required?

(d) Is this a reasonable suggestion?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $(\gamma + \theta X)^{1/2} \in \mathbb{R}$ in (4.64) requires $\mathbb{P}(\gamma + \theta X \ge 0) = 1$ on the support of $X > 0$, together with $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}[X^{2}] < \infty$, and $\operatorname{var}[X] > 0$ so that $\mathbb{E}[Y^{2} \mid X]$ exists and the linear regression (4.65) is identified.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1845-1863; manuscript p. 136.

---

### Exercise 4.18

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.18** Take the model

$$
\begin{aligned}
Y & =X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e \\
\mathbb{E}[e \mid X] & =0 \\
\mathbb{E}\left[e^{2} \mid X\right] & =\sigma^{2}
\end{aligned}
$$

where $X=\left(X_{1}, X_{2}\right)$, with $X_{1} k_{1} \times 1$ and $X_{2} k_{2} \times 1$. Consider the short regression $Y_{i}=X_{1 i}^{\prime} \widehat{\beta}_{1}+\widehat{e}_{i}$ and define the error variance estimator $s^{2}=\left(n-k_{1}\right)^{-1} \sum_{i=1}^{n} \widehat{e}_{i}^{2}$. Find $\mathbb{E}\left[s^{2} \mid \boldsymbol{X}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{1i}, X_{2i})_{i=1}^{n}$ (`Assumption 4.1`, omitted from the printed statement) with $n > k_{1} \ge 1$ and $\operatorname{rank}(\boldsymbol{X}_{1}) = k_{1}$ on the conditioning event so that $\widehat{\beta}_{1} = (\boldsymbol{X}_{1}'\boldsymbol{X}_{1})^{-1}\boldsymbol{X}_{1}'\boldsymbol{Y}$ and $s^{2} = (n - k_{1})^{-1}\sum_{i=1}^{n}\widehat{e}_{i}^{2}$ are well-defined.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1865-1875; manuscript p. 136.

---

### Exercise 4.19

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.19** Let $\boldsymbol{Y}$ be $n \times 1, \boldsymbol{X}$ be $n \times k$, and $\boldsymbol{X}^{*}=\boldsymbol{X} \boldsymbol{C}$ where $\boldsymbol{C}$ is $k \times k$ and full-rank. Let $\widehat{\beta}$ be the least squares estimator from the regression of $\boldsymbol{Y}$ on $\boldsymbol{X}$, and let $\widehat{\boldsymbol{V}}$ be the estimate of its asymptotic covariance matrix. Let $\widehat{\beta}^{*}$ and $\widehat{\boldsymbol{V}}^{*}$ be those from the regression of $\boldsymbol{Y}$ on $\boldsymbol{X}^{*}$. Derive an expression for $\widehat{\boldsymbol{V}}^{*}$ as a function of $\widehat{\boldsymbol{V}}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n > k \ge 1$ ($n \ge k$ suffices for $\mathrm{HC0}$), $\operatorname{rank}(\boldsymbol{X}) = k$ (which together with $\operatorname{rank}(\boldsymbol{C}) = k$ implies $\operatorname{rank}(\boldsymbol{X}^{*}) = k$), $\max_{1 \le i \le n} h_{ii} < 1$ if $\mathrm{HC2}$ or $\mathrm{HC3}$ is used, and that $\widehat{\boldsymbol{V}}$ denotes any of the Chapter 4 covariance matrix estimators ($\widehat{\boldsymbol{V}}^{0}$, $\mathrm{HC0}$–$\mathrm{HC3}$, or cluster-robust $\widehat{\boldsymbol{V}}_{\mathrm{CR}}$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1877-1877; manuscript p. 136.

---

### Exercise 4.20

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.20** Take the model in vector notation

$$
\begin{aligned}
\boldsymbol{Y} & =\boldsymbol{X} \beta+\boldsymbol{e} \\
\mathbb{E}[\boldsymbol{e} \mid \boldsymbol{X}] & =0 \\
\mathbb{E}\left[\boldsymbol{e} \boldsymbol{e}^{\prime} \mid \boldsymbol{X}\right] & =\Sigma .
\end{aligned}
$$

Assume for simplicity that $\Sigma$ is known. Consider the OLS and GLS estimators $\widehat{\beta}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{X}^{\prime} \boldsymbol{Y}\right)$ and $\widetilde{\beta}=\left(\boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{Y}\right)$. Compute the (conditional) covariance between $\widehat{\beta}$ and $\widetilde{\beta}$ :

$$
\mathbb{E}\left[(\widehat{\beta}-\beta)(\widetilde{\beta}-\beta)^{\prime} \mid \boldsymbol{X}\right]
$$

Find the (conditional) covariance matrix for $\widehat{\beta}-\widetilde{\beta}$ :

$$
\mathbb{E}\left[(\widehat{\beta}-\widetilde{\beta})(\widehat{\beta}-\beta)^{\prime} \mid \boldsymbol{X}\right] .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$, and symmetric positive definite $\Sigma > \mathbf{0}$ so both $(\boldsymbol{X}'\boldsymbol{X})^{-1}$ and $(\boldsymbol{X}'\Sigma^{-1}\boldsymbol{X})^{-1}$ exist. Note also a printed discrepancy in the second display: the prose asks for the conditional covariance matrix of $\widehat{\beta} - \widetilde{\beta}$, which by `Definition (4.6 conditional covariance matrix)` (since $\mathbb{E}[\widehat{\beta} - \widetilde{\beta} \mid \boldsymbol{X}] = \mathbf{0}$) is $\mathbb{E}[(\widehat{\beta} - \widetilde{\beta})(\widehat{\beta} - \widetilde{\beta})' \mid \boldsymbol{X}]$, whereas the display prints $\mathbb{E}[(\widehat{\beta} - \widetilde{\beta})(\widehat{\beta} - \beta)' \mid \boldsymbol{X}]$ (the two expressions turn out to be equal, which is part of what the calculation reveals!).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1879-1899; manuscript p. 136-137.

---

### Exercise 4.21

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.21** The model is

$$
\begin{aligned}
Y_{i} & =X_{i}^{\prime} \beta+e_{i} \\
\mathbb{E}\left[e_{i} \mid X_{i}\right] & =0 \\
\mathbb{E}\left[e_{i}^{2} \mid X_{i}\right] & =\sigma_{i}^{2} \\
\Sigma & =\operatorname{diag}\left\{\sigma_{1}^{2}, \ldots, \sigma_{n}^{2}\right\} .
\end{aligned}
$$

The parameter $\beta$ is estimated by OLS $\widehat{\beta}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \boldsymbol{Y}$ and GLS $\widetilde{\beta}=\left(\boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \Sigma^{-1} \boldsymbol{Y}$. Let $\widehat{\boldsymbol{e}}=\boldsymbol{Y}-\boldsymbol{X} \widehat{\beta}$ and $\widetilde{\boldsymbol{e}}=\boldsymbol{Y}-\boldsymbol{X} \widetilde{\beta}$ denote the residuals. Let $\widehat{R}^{2}=1-\widehat{\boldsymbol{e}}^{\prime} \widehat{\boldsymbol{e}} /\left(\boldsymbol{Y}^{* \prime} \boldsymbol{Y}^{*}\right)$ and $\widetilde{R}^{2}=1-\widetilde{\boldsymbol{e}}^{\prime} \widetilde{\boldsymbol{e}} /\left(\boldsymbol{Y}^{* \prime} \boldsymbol{Y}^{*}\right)$ denote the equation $R^{2}$ where $\boldsymbol{Y}^{*}=\boldsymbol{Y}-\bar{Y}$. If the error $e_{i}$ is truly heteroskedastic will $\widehat{R}^{2}$ or $\widetilde{R}^{2}$ be smaller?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$, $\sigma_{i}^{2} > 0$ for all $i = 1, \dots, n$ (so $\Sigma = \operatorname{diag}(\sigma_{1}^{2}, \dots, \sigma_{n}^{2}) > \mathbf{0}$ is invertible), and $\boldsymbol{Y}^{*\prime}\boldsymbol{Y}^{*} = \sum_{i=1}^{n}(Y_{i} - \bar{Y})^{2} > 0$; note also that strict inequality versus weak inequality between $\widehat{R}^{2}$ and $\widetilde{R}^{2}$ depends on whether $\widehat{\beta} \ne \widetilde{\beta}$ on the realized sample.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1901-1912; manuscript p. 137.

---

### Exercise 4.22

**Depends on:** Assumption 4.1, Assumption 4.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.22** An economist friend tells you that the assumption that the observations $\left(Y_{i}, X_{i}\right)$ are i.i.d. implies that the regression $Y=X^{\prime} \beta+e$ is homoskedastic. Do you agree with your friend? How would you explain your position?

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1914-1914; manuscript p. 137.

---

### Exercise 4.23

**Depends on:** Definition 4.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.23** Take the linear regression model with $\mathbb{E}[\boldsymbol{Y} \mid \boldsymbol{X}]=\boldsymbol{X} \beta$. Define the **ridge regression** estimator

$$
\widehat{\beta}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}+\boldsymbol{I}_{k} \lambda\right)^{-1} \boldsymbol{X}^{\prime} \boldsymbol{Y}
$$

where $\lambda>0$ is a fixed constant. Find $E[\widehat{\beta} \mid \boldsymbol{X}]$. Is $\widehat{\beta}$ biased for $\beta$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge 1$, $k \ge 1$, and $\mathbb{E}[\|\boldsymbol{Y}\| \mid \boldsymbol{X}] < \infty$ a.s.; note that because $\boldsymbol{X}'\boldsymbol{X} \ge \mathbf{0}$ and $\lambda > 0$, $\boldsymbol{X}'\boldsymbol{X} + \lambda\boldsymbol{I}_{k} > \mathbf{0}$ is strictly positive definite and invertible even when $\operatorname{rank}(\boldsymbol{X}) < k$ (for unbiasedness across $\beta \in \mathbb{R}^{k}$, consider $\beta \ne \mathbf{0}$ and $\boldsymbol{X} \ne \mathbf{0}$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1916-1922; manuscript p. 137.

---

### Exercise 4.24

**Depends on:** Definition 4.2, Definition (4.13 homoskedastic covariance matrix estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Exercise 3.24

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.24** Continue the empirical analysis in Exercise 3.24.

(a) Calculate standard errors using the homoskedasticity formula and using the four covariance matrices from Section 4.14.

(b) Repeat in a second programming language. Are they identical?

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1924-1928; manuscript p. 137.

---

### Exercise 4.25

**Depends on:** Definition 4.2, Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Exercise 3.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.25** Continue the empirical analysis in Exercise 3.26. Calculate standard errors using the HC3 method. Repeat in your second programming language. Are they identical?

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1930-1930; manuscript p. 137.

---

### Exercise 4.26

**Depends on:** Definition (4.21 cluster-robust covariance estimator), Example (4.21 clustered school standard errors), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.26** Extend the empirical analysis reported in Section 4.21 using the `DDK2011` dataset on the textbook website.. Do a regression of standardized test score (*totalscore* normalized to have zero mean and variance 1) on tracking, age, gender, being assigned to the contract teacher, and student's percentile in the initial distribution. (The sample size will be smaller as some observations have missing variables.) Calculate standard errors using both the conventional robust formula, and clustering based on the school.

(a) Compare the two sets of standard errors. Which standard error changes the most by clustering? Which changes the least?

(b) How does the coefficient on *tracking* change by inclusion of the individual controls (in comparison to the results from (4.60))?

**Referenced equations:**

$$
\begin{array}{rcccl}\mathit{TestScore}_{i g}=- & 0.071 & + & 0.138 & \mathit{Tracking}_{g}+e_{i g}. \\ & (0.019) & & (0.026) & \\ & [0.054] & & [0.078] & \end{array} \tag{4.60}
$$

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1932-1936; manuscript p. 137.
