<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch09.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 29 entries (29 Exercise); 29 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 9.1

**Depends on:** Definition (4.18 adjusted R-squared)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.1** Prove that if an additional regressor $\boldsymbol{X}_{k+1}$ is added to $\boldsymbol{X}$, Theil's adjusted $\bar{R}^{2}$ increases if and only if $\left|T_{k+1}\right|>1$, where $T_{k+1}=\widehat{\beta}_{k+1} / s\left(\widehat{\beta}_{k+1}\right)$ is the t-ratio for $\widehat{\beta}_{k+1}$ and

$$
s\left(\widehat{\beta}_{k+1}\right)=\left(s^{2}\left[\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\right]_{k+1, k+1}\right)^{1 / 2}
$$

is the homoskedasticity-formula standard error.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the regressor matrix $\boldsymbol{X} \in \mathbb{R}^{n \times k}$ includes an intercept column (`Definition (4.18 adjusted R-squared)`), $n > k + 1$, full column rank $\operatorname{rank}([\boldsymbol{X}, \boldsymbol{X}_{k+1}]) = k + 1$, positive sample outcome variance $\sum_{i=1}^{n}(Y_{i} - \bar{Y})^{2} > 0$, and positive long-regression residual variance $s^{2} > 0$ so both $\bar{R}^{2}$ values and $s(\widehat{\beta}_{k+1}) > 0$ are finite and well-defined.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1077-1083; manuscript p. 250.

---

### Exercise 9.2

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.2** You have two independent samples $\left(Y_{1 i}, X_{1 i}\right)$ and $\left(Y_{2 i}, X_{2 i}\right)$ both with sample sizes $n$ which satisfy $Y_{1}=X_{1}^{\prime} \beta_{1}+e_{1}$ and $Y_{2}=X_{2}^{\prime} \beta_{2}+e_{2}$, where $\mathbb{E}\left[X_{1} e_{1}\right]=0$ and $\mathbb{E}\left[X_{2} e_{2}\right]=0$. Let $\widehat{\beta}_{1}$ and $\widehat{\beta}_{2}$ be the OLS estimators of $\beta_{1} \in \mathbb{R}^{k}$ and $\beta_{2} \in \mathbb{R}^{k}$.

(a) Find the asymptotic distribution of $\sqrt{n}\left(\left(\widehat{\beta}_{2}-\widehat{\beta}_{1}\right)-\left(\beta_{2}-\beta_{1}\right)\right)$ as $n \rightarrow \infty$.

(b) Find an appropriate test statistic for $\mathbb{H}_{0}: \beta_{2}=\beta_{1}$.

(c) Find the asymptotic distribution of this statistic under $\mathbb{H}_{0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\{(Y_{1i}, X_{1i})\}_{i=1}^{n}$ and $\{(Y_{2i}, X_{2i})\}_{i=1}^{n}$ are mutually independent i.i.d. random samples, each satisfying `Assumption 7.2` ($\mathbb{E}[Y_{m}^{4}] < \infty$, $\mathbb{E}\|X_{m}\|^{4} < \infty$, and $\boldsymbol{Q}_{XX,m} = \mathbb{E}[X_{m}X_{m}^{\prime}] > 0$ for $m \in \{1, 2\}$), and for parts (b)–(c) assume $\boldsymbol{V}_{\beta_{1}} + \boldsymbol{V}_{\beta_{2}} > 0$ together with consistent covariance estimators $\widehat{\boldsymbol{V}}_{\beta_{m}} \xrightarrow{p} \boldsymbol{V}_{\beta_{m}}$ ($m = 1, 2$).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1085-1091; manuscript p. 250.

---

### Exercise 9.3

**Depends on:** Theorem 9.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.3** Let $T$ be a t-statistic for $\mathbb{H}_{0}: \theta=0$ versus $\mathbb{H}_{1}: \theta \neq 0$. Since $|T| \rightarrow_{d}|Z|$ under $\mathbb{H}_{0}$, someone suggests the test "Reject $\mathbb{H}_{0}$ if $|T|<c_{1}$ or $|T|>c_{2}$, where $c_{1}$ is the $\alpha / 2$ quantile of $|Z|$ and $c_{2}$ is the $1-\alpha / 2$ quantile of $|Z|$.

(a) Show that the asymptotic size of the test is $\alpha$.

(b) Is this a good test of $\mathbb{H}_{0}$ versus $\mathbb{H}_{1}$ ? Why or why not?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\alpha \in (0, 1)$ (so $0 < \alpha/2 < 1 - \alpha/2 < 1$ and $0 < c_{1} < c_{2} < \infty$ are unique quantiles of $|Z|$) and that the regression model and scalar parameter $\theta = r(\beta)$ satisfy `Assumption 7.2`, `Assumption 7.3` (with $\nabla r$ continuous near $\beta$), and `Assumption 7.4` ($V_{\theta} > 0$) with $\widehat{V}_{\theta} \xrightarrow{p} V_{\theta}$.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1093-1097; manuscript p. 250-251.

---

### Exercise 9.4

**Depends on:** Theorem 9.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.4** Let $W$ be a Wald statistic for $\mathbb{H}_{0}: \theta=0$ versus $\mathbb{H}_{1}: \theta \neq 0$, where $\theta$ is $q \times 1$. Since $W \xrightarrow[d]{ } \chi_{q}^{2}$ under $H_{0}$, someone suggests the test "Reject $\mathbb{H}_{0}$ if $W<c_{1}$ or $W>c_{2}$, where $c_{1}$ is the $\alpha / 2$ quantile of $\chi_{q}^{2}$ and $c_{2}$ is the $1-\alpha / 2$ quantile of $\chi_{q}^{2}$.

(a) Show that the asymptotic size of the test is $\alpha$.

(b) Is this a good test of $\mathbb{H}_{0}$ versus $\mathbb{H}_{1}$ ? Why or why not?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\alpha \in (0, 1)$, $1 \le q \le k$ (so $0 < c_{1} < c_{2} < \infty$ are unique quantiles of $\chi_{q}^{2}$), and that the model and $\theta = r(\beta)$ satisfy `Assumption 7.2`, `Assumption 7.3` (with $\frac{\partial}{\partial\beta}r(\beta)^{\prime}$ continuous near $\beta$), and `Assumption 7.4` ($\boldsymbol{V}_{\theta} > 0$) with $\widehat{\boldsymbol{V}}_{\beta} \xrightarrow{p} \boldsymbol{V}_{\beta}$.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1099-1103; manuscript p. 251.

---

### Exercise 9.5

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.5** Take the linear model $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$ with $\mathbb{E}[X e]=0$ where both $X_{1}$ and $X_{2}$ are $q \times 1$. Show how to test the hypotheses $\mathbb{H}_{0}: \beta_{1}=\beta_{2}$ against $\mathbb{H}_{1}: \beta_{1} \neq \beta_{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\{(Y_{i}, X_{1i}, X_{2i})\}_{i=1}^{n}$ ($q \ge 1$) satisfying `Assumption 7.2` for the stacked regressor $X = (X_{1}^{\prime}, X_{2}^{\prime})^{\prime} \in \mathbb{R}^{2q}$ ($\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}\|X\|^{4} < \infty$, $\mathbb{E}[XX^{\prime}] > 0$), a consistent estimator $\widehat{\boldsymbol{V}}_{\beta} \xrightarrow{p} \boldsymbol{V}_{\beta}$, and `Assumption 7.4` on the $q \times q$ asymptotic covariance of $\widehat{\beta}_{1} - \widehat{\beta}_{2}$.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1105-1105; manuscript p. 251.

---

### Exercise 9.6

**Depends on:** Result (9.20 Bonferroni correction)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.6** Suppose a researcher wants to know which of a set of 20 regressors has an effect on a variable *testscore*. He regresses *testscore* on the 20 regressors and reports the results. One of the 20 regressors (*studytime*) has a large t-ratio (about 2.5), while the other t-ratios are insignificant (smaller than 2 in absolute value). He argues that the data show that *studytime* is the key predictor for *testscore*. Do you agree with this conclusion? Is there a deficiency in his reasoning?

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1107-1107; manuscript p. 251.

---

### Exercise 9.7

**Depends on:** Definition (9.2 absolute t-statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.7** Take the model $Y=X \beta_{1}+X^{2} \beta_{2}+e$ with $\mathbb{E}[e \mid X]=0$ where $Y$ is wages (dollars per hour) and $X$ is age. Describe how you would test the hypothesis that the expected wage for a 40-year-old worker is \$20 an hour.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\{(Y_{i}, X_{i})\}_{i=1}^{n}$ with $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}[X^{8}] < \infty$ (so the regressor vector $Z := (X, X^{2})^{\prime} \in \mathbb{R}^{2}$ satisfies $\mathbb{E}\|Z\|^{4} < \infty$ in `Assumption 7.2`), $\mathbb{E}[ZZ^{\prime}] > 0$, and positive asymptotic variance of the linear combination at $X = 40$ (`Assumption 7.4`).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1109-1109; manuscript p. 251.

---

### Exercise 9.8

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.8** You want to test $\mathbb{H}_{0}: \beta_{2}=0$ against $\mathbb{H}_{1}: \beta_{2} \neq 0$ in the model $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$ with $\mathbb{E}[X e]=0$. You read a paper which estimates the model

$$
Y=X_{1}^{\prime} \widehat{\gamma}_{1}+\left(X_{2}-X_{1}\right)^{\prime} \widehat{\gamma}_{2}+u
$$

and reports a test of $\mathbb{H}_{0}: \gamma_{2}=0$ against $\mathbb{H}_{1}: \gamma_{2} \neq 0$. Is this related to the test you wanted to conduct?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X_{1}$ and $X_{2}$ have the same dimension $q \ge 1$ so $X_{2} - X_{1} \in \mathbb{R}^{q}$ is conformable, and assume an i.i.d. sample $\{(Y_{i}, X_{1i}, X_{2i})\}_{i=1}^{n}$ satisfying `Assumption 7.2` for $X = (X_{1}^{\prime}, X_{2}^{\prime})^{\prime} \in \mathbb{R}^{2q}$ ($\mathbb{E}[XX^{\prime}] > 0$) and `Assumption 7.4`.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1111-1117; manuscript p. 251.

---

### Exercise 9.9

**Depends on:** Definition (9.6 statistical significance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.9** Suppose a researcher uses one dataset to test a specific hypothesis $\mathbb{H}_{0}$ against $\mathbb{H}_{1}$ and finds that he can reject $\mathbb{H}_{0}$. A second researcher gathers a similar but independent dataset, uses similar methods and finds that she cannot reject $\mathbb{H}_{0}$. How should we (as interested professionals) interpret these mixed results?

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1119-1119; manuscript p. 251.

---

### Exercise 9.10

**Depends on:** Definition (9.2 absolute t-statistic), Exercise 7.8, Theorem 6.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.10** In Exercise 7.8 you showed that $\sqrt{n}\left(\widehat{\sigma}^{2}-\sigma^{2}\right) \xrightarrow[d]{ } \mathrm{N}(0, V)$ as $n \rightarrow \infty$ for some $V$. Let $\widehat{V}$ be an estimator of $V$.

(a) Using this result construct a t-statistic for $\mathbb{H}_{0}: \sigma^{2}=1$ against $\mathbb{H}_{1}: \sigma^{2} \neq 1$.

(b) Using the Delta Method find the asymptotic distribution of $\sqrt{n}(\widehat{\sigma}-\sigma)$.

(c) Use the previous result to construct a t-statistic for $\mathbb{H}_{0}: \sigma=1$ against $\mathbb{H}_{1}: \sigma \neq 1$.

(d) Are the null hypotheses in (a) and (c) the same or are they different? Are the tests in (a) and (c) the same or are they different? If they are different, describe a context in which the two tests would give contradictory results.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\{(Y_{i}, X_{i})\}_{i=1}^{n}$ satisfying `Assumption 7.2` (as in `Exercise 7.8`), strictly positive error variance $\sigma^{2} = \mathbb{E}[e^{2}] > 0$ (so $u \mapsto \sqrt{u}$ is continuously differentiable at $\sigma^{2}$), non-degenerate fourth-moment variance $V = \operatorname{var}[e^{2}] > 0$, and consistency $\widehat{V} \xrightarrow{p} V$ with $\widehat{V} > 0$ w.p.a. 1.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1121-1129; manuscript p. 251.

---

### Exercise 9.11

**Depends on:** Definition (9.9 Wald statistic), Example (Section 4.19 Empirical Example)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.11** Consider a regression such as Table 4.1 where both *experience* and its square are included. A researcher wants to test the hypothesis that *experience* does not affect mean wages and does this by computing the t-statistic for *experience*. Is this the correct approach? If not, what is the appropriate testing method?

**Note (printed slip).** The exercise refers to “a regression such as Table 4.1”; the regression that includes experience and its square is Table 4.2 (Section 4.19), while Table 4.1 lists standard errors for a regression on education alone.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1131-1131; manuscript p. 251.

---

### Exercise 9.12

**Depends on:** Definition (9.7 asymptotic p-value), Definition (9.5 Type II error and power)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.12** A researcher estimates a regression and computes a test of $\mathbb{H}_{0}$ against $\mathbb{H}_{1}$ and finds a p-value of $p=0.08$, or "not significant". She says "I need more data. If I had a larger sample the test will have more power and then the test will reject." Is this interpretation correct?

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1133-1133; manuscript p. 252.

---

### Exercise 9.13

**Depends on:** Definition 9.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.13** A common view is that "If the sample size is large enough, any hypothesis will be rejected." What does this mean? Interpret and comment.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1135-1135; manuscript p. 252.

---

### Exercise 9.14

**Depends on:** Theorem 9.1, Definition (9.19 test statistic inversion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.14** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$ and parameter of interest $\theta=\boldsymbol{R}^{\prime} \beta$ with $\boldsymbol{R} k \times 1$. Let $\widehat{\beta}$ be the least squares estimator and $\widehat{\boldsymbol{V}}_{\widehat{\beta}}$ its variance estimator.

(a) Write down $\widehat{C}$, the 95\% asymptotic confidence interval for $\theta$, in terms of $\widehat{\beta}, \widehat{\boldsymbol{V}}_{\widehat{\beta}}, \boldsymbol{R}$, and $z=1.96$ (the 97.5\% quantile of N(0, 1)).

(b) Show that the decision "Reject $\mathbb{H}_{0}$ if $\theta_{0} \notin \widehat{C}$ " is an asymptotic 5\% test of $\mathbb{H}_{0}: \theta=\theta_{0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\{(Y_{i}, X_{i})\}_{i=1}^{n}$ satisfying `Assumption 7.2`, a nonzero vector $\boldsymbol{R} \in \mathbb{R}^{k} \setminus \{\mathbf{0}\}$, $\boldsymbol{R}^{\prime}\boldsymbol{V}_{\beta}\boldsymbol{R} > 0$ (`Assumption 7.4`), and $n\widehat{\boldsymbol{V}}_{\widehat{\beta}} \xrightarrow{p} \boldsymbol{V}_{\beta}$.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1137-1141; manuscript p. 252.

---

### Exercise 9.15

**Depends on:** Procedure (9.18 Monte Carlo simulation), Result (9.18 precision of simulated rejection probabilities)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.15** You are at a seminar where a colleague presents a simulation study of a test of a hypothesis $\mathbb{H}_{0}$ with nominal size 5\%. Based on $B=100$ simulation replications under $\mathbb{H}_{0}$ the estimated size is 7\%. Your colleague says: "Unfortunately the test over-rejects."

(a) Do you agree or disagree with your colleague? Explain.

(b) Suppose the number of simulation replications were $B=1000$ yet the estimated size is still 7\%. Does your answer change?

**Hint (unverified, from source exercise, not a proof):**
Hint: Use an asymptotic (large $B$ ) approximation.

**Note.** The printed hint follows part (a) and applies to that part. Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1143-1145, 1148-1148; manuscript p. 252.

---

### Exercise 9.16

**Depends on:** Definition (9.2 absolute t-statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.16** Consider two alternative regression models

$$
\begin{aligned}[t]
Y & =X_{1}^{\prime} \beta_{1}+e_{1} \\
\mathbb{E}\left[X_{1} e_{1}\right] & =0
\end{aligned} \tag{9.21}
$$

$$
\begin{aligned}[t]
Y & =X_{2}^{\prime} \beta_{2}+e_{2} \\
\mathbb{E}\left[X_{2} e_{2}\right] & =0
\end{aligned} \tag{9.22}
$$

where $X_{1}$ and $X_{2}$ have at least some different regressors. (For example, (9.21) is a wage regression on geographic variables and (2) is a wage regression on personal appearance measurements.) You want to know if model (9.21) or model (9.22) fits the data better. Define $\sigma_{1}^{2}=\mathbb{E}\left[e_{1}^{2}\right]$ and $\sigma_{2}^{2}=\mathbb{E}\left[e_{2}^{2}\right]$. You decide that the model with the smaller variance fit (e.g., model (9.21) fits better if $\sigma_{1}^{2}<\sigma_{2}^{2}$.) You decide to test for this by testing the hypothesis of equal fit $\mathbb{H}_{0}: \sigma_{1}^{2}=\sigma_{2}^{2}$ against the alternative of unequal fit $\mathbb{H}_{1}: \sigma_{1}^{2} \neq \sigma_{2}^{2}$. For simplicity, suppose that $e_{1 i}$ and $e_{2 i}$ are observed.

(a) Construct an estimator $\widehat{\theta}$ of $\theta=\sigma_{1}^{2}-\sigma_{2}^{2}$.

(b) Find the asymptotic distribution of $\sqrt{n}(\widehat{\theta}-\theta)$ as $n \rightarrow \infty$.

(c) Find an estimator of the asymptotic variance of $\widehat{\theta}$.

(d) Propose a test of asymptotic size $\alpha$ of $\mathbb{H}_{0}$ against $\mathbb{H}_{1}$.

(e) Suppose the test accepts $\mathbb{H}_{0}$. Briefly, what is your interpretation?

**Note (printed slip).** The parenthetical example calls the second model “(2)”; read (9.22), the label of the second displayed regression.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\{(e_{1i}, e_{2i})\}_{i=1}^{n}$ is an i.i.d. sample with finite fourth moments $\mathbb{E}[e_{1}^{4}] < \infty$ and $\mathbb{E}[e_{2}^{4}] < \infty$, and for parts (b)–(d) assume non-degeneracy $\operatorname{var}[e_{1}^{2} - e_{2}^{2}] > 0$ (ruling out $e_{1}^{2} - e_{2}^{2} = \sigma_{1}^{2} - \sigma_{2}^{2}$ almost surely, as occurs when the two population regressions coincide on nested models under Vuong (1989)).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1150-1176; manuscript p. 252.

**Note (references).** (1) Vuong, Quang H. (1989): “Likelihood ratio tests for model selection and non-nested hypotheses,” *Econometrica*, 57, 307-333. · [DOI 10.2307/1912557](https://doi.org/10.2307/1912557)

---

### Exercise 9.17

**Depends on:** Theorem 9.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.17** You have two regressors $X_{1}$ and $X_{2}$ and estimate a regression with all quadratic terms included

$$
Y=\alpha+\beta_{1} X_{1}+\beta_{2} X_{2}+\beta_{3} X_{1}^{2}+\beta_{4} X_{2}^{2}+\beta_{5} X_{1} X_{2}+e .
$$

One of your advisors asks: Can we exclude the variable $X_{2}$ from this regression?

How do you translate this question into a statistical test? When answering these questions, be specific, not general.

(a) What is the relevant null and alternative hypotheses?

(b) What is an appropriate test statistic?

(c) What is the appropriate asymptotic distribution for the statistic?

(d) What is the rule for acceptance/rejection of the null hypothesis?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\{(Y_{i}, X_{1i}, X_{2i})\}_{i=1}^{n}$ with $\mathbb{E}[e \mid X_{1}, X_{2}] = 0$ (so "excluding $X_{2}$" means $\mathbb{E}[Y \mid X_{1}, X_{2}]$ does not depend on $X_{2}$), $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}[X_{1}^{8}] < \infty$, $\mathbb{E}[X_{2}^{8}] < \infty$, nonsingular second-moment matrix $\mathbb{E}[WW^{\prime}] > 0$ for $W = (1, X_{1}, X_{2}, X_{1}^{2}, X_{2}^{2}, X_{1}X_{2})^{\prime} \in \mathbb{R}^{6}$, and `Assumption 7.4` on the tested subvector.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1178-1194; manuscript p. 253.

---

### Exercise 9.18

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.18** The observed data is $\left\{Y_{i}, X_{i}, Z_{i}\right\} \in \mathbb{R} \times \mathbb{R}^{k} \times \mathbb{R}^{\ell}, k>1$ and $\ell>1, i=1, \ldots, n$. An econometrician first estimates $Y_{i}=X_{i}^{\prime} \widehat{\beta}+\widehat{e}_{i}$ by least squares. The econometrician next regresses the residual $\widehat{e}_{i}$ on $Z_{i}$, which can be written as $\widehat{e}_{i}=Z_{i}^{\prime} \widetilde{\gamma}+\widetilde{u}_{i}$.

(a) Define the population parameter $\gamma$ being estimated in this second regression.

(b) Find the probability limit for $\widetilde{\gamma}$.

(c) Suppose the econometrician constructs a Wald statistic $W$ for $\mathbb{H}_{0}: \gamma=0$ from the second regression, ignoring the two-stage estimation process. Write down the formula for $W$.

(d) Assume $\mathbb{E}\left[Z X^{\prime}\right]=0$. Find the asymptotic distribution for $W$ under $\mathbb{H}_{0}: \gamma=0$.

(e) If $\mathbb{E}\left[Z X^{\prime}\right] \neq 0$ will your answer to (d) change?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\{(Y_{i}, X_{i}, Z_{i})\}_{i=1}^{n}$ is i.i.d. from $Y = X^{\prime}\beta + e$ with $\mathbb{E}[Xe] = \mathbf{0}$, $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}\|X\|^{4} < \infty$, $\mathbb{E}\|Z\|^{4} < \infty$, $\mathbb{E}[XX^{\prime}] > 0$, $\mathbb{E}[ZZ^{\prime}] > 0$, and for parts (d)–(e) assume positive definiteness of the asymptotic covariance of $n^{-1/2}\sum_{i=1}^{n}(Z_{i} - \mathbb{E}[ZX^{\prime}](\mathbb{E}[XX^{\prime}])^{-1}X_{i})e_{i}$ under $\mathbb{H}_{0} : \gamma = \mathbf{0}$.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1196-1206; manuscript p. 253.

---

### Exercise 9.19

**Depends on:** Theorem 9.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.19** An economist estimates $Y=X_{1}^{\prime} \beta_{1}+X_{2} \beta_{2}+e$ by least squares and tests the hypothesis $\mathbb{H}_{0}: \beta_{2}=0$ against $\mathbb{H}_{1}: \beta_{2} \neq 0$. Assume $\beta_{1} \in \mathbb{R}^{k}$ and $\beta_{2} \in \mathbb{R}$. She obtains a Wald statistic $W=0.34$. The sample size is $n=500$.

(a) What is the correct degrees of freedom for the $\chi^{2}$ distribution to evaluate the significance of the Wald statistic?

(b) The Wald statistic $W$ is very small. Indeed, is it less than the 1\% quantile of the appropriate $\chi^{2}$ distribution? If so, should you reject $\mathbb{H}_{0}$ ? Explain your reasoning.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\{(Y_{i}, X_{1i}, X_{2i})\}_{i=1}^{n}$ with $\mathbb{E}[Xe] = \mathbf{0}$ for $X = (X_{1}^{\prime}, X_{2})^{\prime} \in \mathbb{R}^{k+1}$ satisfying `Assumption 7.2` and `Assumption 7.4` (with consistent covariance estimator $\widehat{\boldsymbol{V}}_{\beta} \xrightarrow{p} \boldsymbol{V}_{\beta}$).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1208-1212; manuscript p. 253.

---

### Exercise 9.20

**Depends on:** Theorem 9.6, Definition (9.14 F statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.20** You are reading a paper, and it reports the results from two nested OLS regressions:

$$
\begin{aligned}
& Y_{i}=X_{1 i}^{\prime} \widetilde{\beta}_{1}+\widetilde{e}_{i} \\
& Y_{i}=X_{1 i}^{\prime} \widehat{\beta}_{1}+X_{2 i}^{\prime} \widehat{\beta}_{2}+\widehat{e}_{i} .
\end{aligned}
$$

Some summary statistics are reported:

| Short Regression | Long Regression |
| :--- | :--- |
| $R^{2}=.20$ | $R^{2}=.26$ |
| $\sum_{i=1}^{n} \widetilde{e}_{i}^{2}=106$ | $\sum_{i=1}^{n} \widehat{e}_{i}^{2}=100$ |
| \# of coefficients=5 | \# of coefficients=8 |
| $n=50$ | $n=50$ |

You are curious if the estimate $\widehat{\beta}_{2}$ is statistically different from the zero vector. Is there a way to determine an answer from this information? Do you have to make any assumptions (beyond the standard regularity conditions) to justify your answer?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the $50 \times 8$ design matrix $[\boldsymbol{X}_{1}, \boldsymbol{X}_{2}]$ has full column rank $8$ ($\boldsymbol{X}_{1} \in \mathbb{R}^{50 \times 5}$, $\boldsymbol{X}_{2} \in \mathbb{R}^{50 \times 3}$).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1214-1232; manuscript p. 253.

---

### Exercise 9.21

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.21** Take the model $Y=X_{1} \beta_{1}+X_{2} \beta_{2}+X_{3} \beta_{3}+X_{4} \beta_{4}+e$ with $\mathbb{E}[X e]=0$. Describe how to test

$$
\mathbb{H}_{0}: \frac{\beta_{1}}{\beta_{2}}=\frac{\beta_{3}}{\beta_{4}}
$$

against

$$
\mathbb{H}_{1}: \frac{\beta_{1}}{\beta_{2}} \neq \frac{\beta_{3}}{\beta_{4}} .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For $\beta_{1}/\beta_{2}$ and $\beta_{3}/\beta_{4}$ to be well-defined and for $\mathbb{H}_{0}$ to be equivalent to $\beta_{1}\beta_{4} - \beta_{2}\beta_{3} = 0$, restrict the parameter space to $\beta_{2} \neq 0$ and $\beta_{4} \neq 0$, and assume an i.i.d. sample $\{(Y_{i}, X_{i})\}_{i=1}^{n}$ ($X_{i} \in \mathbb{R}^{4}$) satisfying `Assumption 7.2` and `Assumption 7.4` with $\widehat{\boldsymbol{V}}_{\beta} \xrightarrow{p} \boldsymbol{V}_{\beta}$.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1234-1244; manuscript p. 254.

---

### Exercise 9.22

**Depends on:** Definition (9.2 absolute t-statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.22** You have a random sample from the model $Y=X \beta_{1}+X^{2} \beta_{2}+e$ with $\mathbb{E}[e \mid X]=0$ where $Y$ is wages (dollars per hour) and $X$ is age. Describe how you would test the hypothesis that the expected wage for a 40-year-old worker is \$20 an hour.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}[X^{8}] < \infty$ (so $Z := (X, X^{2})^{\prime}$ has finite fourth moments under `Assumption 7.2`), $\mathbb{E}[ZZ^{\prime}] > 0$, and positive asymptotic variance at $X = 40$ (`Assumption 7.4`); note that this problem repeats `Exercise 9.7` with random sampling stated explicitly.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1246-1246; manuscript p. 254.

---

### Exercise 9.23

**Depends on:** Procedure (9.18 Monte Carlo simulation), Result (9.18 precision of simulated rejection probabilities), Definition (9.3 Type I error and size)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.23** Let $T$ be a test statistic such that under $\mathbb{H}_{0}, T \underset{d}{\longrightarrow} \chi_{3}^{2}$. Since $\mathbb{P}\left[\chi_{3}^{2}>7.815\right]=0.05$, an asymptotic 5\% test of $\mathbb{H}_{0}$ rejects when $T>7.815$. An econometrician is interested in the Type I error of this test when $n=100$ and the data structure is well specified. She performs the following Monte Carlo experiment.

- $B=200$ samples of size $n=100$ are generated from a distribution satisfying $\mathbb{H}_{0}$.
- On each sample, the test statistic $T_{b}$ is calculated.
- She calculates $\widehat{p}=B^{-1} \sum_{b=1}^{B} \mathbb{1}\left\{T_{b}>7.815\right\}=0.070$.
- The econometrician concludes that the test $T$ is oversized in this context – it rejects too frequently under $\mathbb{H}_{0}$.

Is her conclusion correct, incorrect, or incomplete? Be specific in your answer.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1248-1255; manuscript p. 254.

---

### Exercise 9.24

**Depends on:** Definition (9.2 absolute t-statistic), Procedure (9.18 Monte Carlo simulation)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.24** Do a Monte Carlo simulation. Take the model $Y=\alpha+X \beta+e$ with $\mathbb{E}[X e]=0$ where the parameter of interest is $\theta=\exp (\beta)$. Your data generating process (DGP) for the simulation is: $X$ is $U[0,1]$, $e \sim \mathrm{~N}(0,1)$ is independent of $X$, and $n=50$. Set $\alpha=0$ and $\beta=1$. Generate $B=1000$ independent samples with $\alpha$. On each, estimate the regression by least squares, calculate the covariance matrix using a standard (heteroskedasticity-robust) formula, and similarly estimate $\theta$ and its standard error. For each replication, store $\widehat{\beta}, \widehat{\theta}, T_{\beta}=(\widehat{\beta}-\beta) / s(\widehat{\beta})$, and $T_{\theta}=(\widehat{\theta}-\theta) / s(\widehat{\theta})$.

(a) Does the value of $\alpha$ matter? Explain why the described statistics are **invariant** to $\alpha$ and thus setting $\alpha=0$ is irrelevant.

(b) From the 1000 replications estimate $\mathbb{E}[\widehat{\beta}]$ and $\mathbb{E}[\widehat{\theta}]$. Discuss if you see evidence if either estimator is biased or unbiased.

(c) From the 1000 replications estimate $\mathbb{P}\left[T_{\beta}>1.645\right]$ and $\mathbb{P}\left[T_{\theta}>1.645\right]$. What does asymptotic theory predict these probabilities should be in large samples? What do your simulation results indicate?

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1257-1263; manuscript p. 254.

---

### Exercise 9.25

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.25** The data set `Invest1993` on the textbook website contains data on 1962 U.S. firms extracted from Compustat, assembled by Bronwyn Hall, and used in Hall and Hall (1993).

The variables we use in this exercise are in the table below. The flow variables are annual sums. The stock variables are beginning of year.

|  | year | year of the observation |
| :--- | :--- | :--- |
| $I$ | inva | Investment to Capital Ratio |
| $Q$ | vala | Total Market Value to Asset Ratio (Tobin's Q) |
| $C$ | cfa | Cash Flow to Asset Ratio |
| $D$ | debta | Long Term Debt to Asset Ratio |

(a) Extract the sub-sample of observations for 1987. There should be 1028 observations. Estimate a linear regression of $I$ (investment to capital ratio) on the other variables. Calculate appropriate standard errors.

(b) Calculate asymptotic confidence intervals for the coefficients.

(c) This regression is related to Tobin's $q$ theory of investment, which suggests that investment should be predicted solely by $Q$ (Tobin's Q). This theory predicts that the coefficient on $Q$ should be positive and the others should be zero. Test the joint hypothesis that the coefficients on cash flow $(C)$ and debt $(D)$ are zero. Test the hypothesis that the coefficient on $Q$ is zero. Are the results consistent with the predictions of the theory?

(d) Now try a nonlinear (quadratic) specification. Regress $I$ on $Q, C, D, Q^{2}, C^{2}, D^{2}, Q \times C, Q \times D, C \times D$. Test the joint hypothesis that the six interaction and quadratic coefficients are zero.

**Note (addendum).** Mathematical completion (problem hypotheses): Include an intercept in both specifications and assume the cross-sectional firm sample satisfies `Assumption 7.2` and `Assumption 7.4` for both the $4$-regressor linear model in parts (a)–(c) and the $10$-regressor quadratic model in part (d) (the latter requiring finite eighth moments of $(Q, C, D)$ and nonsingular $10 \times 10$ second-moment matrix).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1265-1282; manuscript p. 254-255.

**Note (references).** (1) Hall, Bronwyn H. and Robert E. Hall (1993): “The Value and Performance of U.S. Corporations,” *Brookings Papers on Economic Activity*, 1-49. · [DOI 10.2307/2534602](https://doi.org/10.2307/2534602)

---

### Exercise 9.26

**Depends on:** Definition (9.9 Wald statistic), Definition (9.12 minimum distance statistic), Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.26** In a paper in 1963, Marc Nerlove analyzed a cost function for 145 American electric companies. Nerlov was interested in estimating a *cost function*: $C=f(Q, P L, P F, P K)$ where the variables are listed in the table below. His data set `Nerlove1963` is on the textbook website.

| C | Total Cost |
| :--- | :--- |
| Q | Output |
| PL | Unit price of labor |
| PK | Unit price of capital |
| PF | Unit price of fuel |

(a) First, estimate an unrestricted Cobb-Douglass specification
$$
\log C=\beta_{1}+\beta_{2} \log Q+\beta_{3} \log P L+\beta_{4} \log P K+\beta_{5} \log P F+e . \tag{9.23}
$$
Report parameter estimates and standard errors.

(b) What is the economic meaning of the restriction $\mathbb{H}_{0}: \beta_{3}+\beta_{4}+\beta_{5}=1$ ?

(c) Estimate (9.23) by constrained least squares imposing $\beta_{3}+\beta_{4}+\beta_{5}=1$. Report your parameter estimates and standard errors.

(d) Estimate (9.23) by efficient minimum distance imposing $\beta_{3}+\beta_{4}+\beta_{5}=1$. Report your parameter estimates and standard errors.

(e) Test $\mathbb{H}_{0}: \beta_{3}+\beta_{4}+\beta_{5}=1$ using a Wald statistic.

(f) Test $\mathbb{H}_{0}: \beta_{3}+\beta_{4}+\beta_{5}=1$ using a minimum distance statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of (9.23) requires strictly positive values $C, Q, PL, PK, PF > 0$, full column rank $5$ of the logged design matrix, and `Assumption 7.2` together with full $5 \times 5$ positive definiteness $\Omega > 0$ ($\widehat{\boldsymbol{V}}_{\beta} > 0$) so the efficient minimum distance estimator in part (d) and $J^{*}$ in part (f) (`Definition (9.12 minimum distance statistic)`) are well-defined.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1284-1307; manuscript p. 255.

---

### Exercise 9.27

**Depends on:** Definition (9.9 Wald statistic), Theorem 9.2, Example (Section 8.12 Mankiw Romer and Weil 1992)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.27** In Section 8.12 we reported estimates from Mankiw, Romer and Weil (1992). We reported estimation both by unrestricted least squares and by constrained estimation, imposing the constraint that three coefficients ( $2^{nd}, 3^{rd}$ and $4^{th}$ coefficients) sum to zero as implied by the Solow growth theory. Using the same dataset `MRW1992` estimate the unrestricted model and test the hypothesis that the three coefficients sum to zero.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1309-1309; manuscript p. 256.

**Note (references).** (1) Mankiw, N. Gregory, David Romer, and David N. Weil (1992): “A contribution to the empirics of economic growth,” *The Quarterly Journal of Economics*, 107, 407-437. · [DOI 10.2307/2118477](https://doi.org/10.2307/2118477)

---

### Exercise 9.28

**Depends on:** Definition (9.9 Wald statistic), Definition (9.14 F statistic), Definition (9.7 asymptotic p-value), Example (Section 4.19 Empirical Example)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.28** Using the `cps09mar` dataset and the subsample of non-Hispanic Black individuals (race code = 2) test the hypothesis that marriage status does not affect mean wages.

(a) Take the regression reported in Table 4.1. Which variables will need to be omitted to estimate a regression for this subsample?

(b) Express the hypothesis "marriage status does not affect mean wages" as a restriction on the coefficients. How many restrictions is this?

(c) Find the Wald (or F) statistic for this hypothesis. What is the appropriate distribution for the test statistic? Calculate the p-value of the test.

(d) What do you conclude?

**Note (printed slip).** Part (a) refers to “the regression reported in Table 4.1”; the wage regression with the marriage indicators is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume that on the $\mathit{race} = 2$ subsample, after dropping regressors invariant or collinear within that single race category, the remaining design matrix has full column rank and satisfies `Assumption 7.2` and `Assumption 7.4` conditional on the subpopulation.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1311-1319; manuscript p. 256.

---

### Exercise 9.29

**Depends on:** Definition (9.9 Wald statistic), Definition (9.14 F statistic), Definition (9.7 asymptotic p-value), Example (Section 4.19 Empirical Example)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.29** Using the `cps09mar` dataset and the subsample of non-Hispanic Black individuals (race code = 2) and white individuals (race code = 1) test the hypothesis that the returns to education is common across groups.

(a) Allow the return to education to vary across the four groups (white male, white female, Black male, Black female) by interacting dummy variables with education. Estimate an appropriate version of the regression reported in Table 4.1.

(b) Find the Wald (or F) statistic for this hypothessis. What is the appropriate distribution for the test statistic? Calculate the p-value of the test.

(c) What do you conclude?

**Note (printed slip).** Part (a) refers to “the regression reported in Table 4.1”; the wage regression is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion (problem hypotheses): Parameterize the four group-specific education slopes (either four mutually exclusive group $\times$ $\mathit{education}$ terms omitting main $\mathit{education}$, or main $\mathit{education}$ plus three group $\times$ $\mathit{education}$ interactions) to avoid strict multicollinearity (`Definition (4.20 strict multicollinearity)`), and assume `Assumption 7.2` and `Assumption 7.4` hold on the combined $\mathit{race} \in \{1, 2\}$ subsample.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1321-1327; manuscript p. 256.
