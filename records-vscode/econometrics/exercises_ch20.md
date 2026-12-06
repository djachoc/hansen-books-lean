<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch20.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 18 entries (18 Exercise); 18 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 20.1

**Depends on:** Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.1** Take the estimated model

$$
Y=-1+2 X+5(X-1) \mathbb{1}\{X \geq 1\}-3(X-2) \mathbb{1}\{X \geq 2\}+e .
$$

What is the estimated marginal effect of $X$ on $Y$ for $X=3$ ?

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1397-1403; manuscript p. 743.

---

### Exercise 20.2

**Depends on:** Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.2** Take the linear spline with three knots

$$
m_{K}(x)=\beta_{0}+\beta_{1} x+\beta_{2}\left(x-\tau_{1}\right) \mathbb{1}\left\{x \geq \tau_{1}\right\}+\beta_{3}\left(x-\tau_{2}\right) \mathbb{1}\left\{x \geq \tau_{2}\right\}+\beta_{4}\left(x-\tau_{3}\right) \mathbb{1}\left\{x \geq \tau_{3}\right\} .
$$

Find the inequality restrictions on the coefficients $\beta_{j}$ so that $m_{K}(x)$ is non-decreasing.

**Note (addendum).** Mathematical completion (problem hypotheses): For the coefficient inequalities characterizing global monotonicity of $m_{K}(x)$ to be uniquely determined by $(\beta_{0}, \beta_{1}, \beta_{2}, \beta_{3}, \beta_{4})$, assume the domain of $x$ is $\mathbb{R}$ (or an interval $[a, b]$ containing all three knots in its interior) and the knots are strictly ordered: $a < \tau_{1} < \tau_{2} < \tau_{3} < b$ (if two knots coincide or a knot lies outside the domain, individual knot coefficients are not separately constrained).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1405-1411; manuscript p. 743.

---

### Exercise 20.3

**Depends on:** Definition (20.5 spline regression model and sieve basis), Exercise 20.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.3** Take the linear spline from the previous question. Find the inequality restrictions on the coefficients $\beta_{j}$ so that $m_{K}(x)$ is concave.

**Note (addendum).** Mathematical completion (problem hypotheses): Retain from `Exercise 20.2` that $m_{K}$ is evaluated on $\mathbb{R}$ (or on an interval $[a, b]$ with strictly ordered interior knots $a < \tau_{1} < \tau_{2} < \tau_{3} < b$), and use the standard convex-analysis definition that $m_{K}$ is concave on $[a, b]$ if $m_{K}((1 - \lambda)x + \lambda y) \ge (1 - \lambda)m_{K}(x) + \lambda m_{K}(y)$ for all $x, y \in [a, b]$ and $\lambda \in [0, 1]$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1413-1413; manuscript p. 743.

---

### Exercise 20.4

**Depends on:** Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.4** Take the quadratic spline with three knots

$$
m_{K}(x)=\beta_{0}+\beta_{1} x+\beta_{2} x^{3}+\beta_{3}\left(x-\tau_{1}\right)^{2} \mathbb{1}\left\{x \geq \tau_{1}\right\}+\beta_{4}\left(x-\tau_{2}\right)^{2} \mathbb{1}\left\{x \geq \tau_{2}\right\}+\beta_{5}\left(x-\tau_{3}\right)^{2} \mathbb{1}\left\{x \geq \tau_{3}\right\} .
$$

Find the inequality restrictions on the coefficients $\beta_{j}$ so that $m_{K}(x)$ is concave.

**Note (printed slip).** The displayed "quadratic spline with three knots" prints $\beta_2 x^3$ instead of $\beta_2 x^2$ in its baseline polynomial part.

**Note (addendum).** Mathematical completion (problem hypotheses): Read the baseline quadratic term as $\beta_{2}x^{2}$ in place of the printed $\beta_{2}x^{3}$ (`Note (printed slip)`), and assume $m_{K}$ is evaluated across the full real line $\mathbb{R}$ (so each outer segment $(-\infty, \tau_{1})$ and $(\tau_{3}, \infty)$ is unbounded; on a bounded interval $[a, b]$ with $a < \tau_{1} < \tau_{2} < \tau_{3} < b$, obtain the conditions for concavity on $[a, b]$ by requiring $m_{K}^{\prime\prime}(x) \le 0$ on every open knot subinterval since $m_{K} \in C^{1}$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1415-1421; manuscript p. 743.

---

### Exercise 20.5

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.5** Consider spline estimation with one knot $\tau$. Explain why the knot $\tau$ must be within the sample support of $X$. [Explain what happens if you estimate the regression with the knot placed outside the support of $X$ ].

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a truncated-power spline of integer degree $p \ge 0$ (`Definition (20.5 spline regression model and sieve basis)`) with regressor vector $X_{K}(x) = (1, x, \dots, x^{p}, (x - \tau)^{p}\mathbb{1}\{x \ge \tau\})^{\prime}$ ($K = p + 2$), at least $p + 2$ distinct sample observations, and compact sample range $[X_{\min}, X_{\max}]$ where $X_{\min} := \min_{1 \le i \le n}X_{i} < X_{\max} := \max_{1 \le i \le n}X_{i}$; examine both $\tau \ge X_{\max}$ (or $\tau > X_{\max}$ when $p = 0$) and $\tau \le X_{\min}$ so that every sample observation lies on one side of $\tau$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1423-1423; manuscript p. 743.

---

### Exercise 20.6

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model), Definition (20.13 linear functional estimator and variance), Theorem 20.8, Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.6** You estimate the polynomial regression model:

$$
\widehat{m}_{K}(x)=\widehat{\beta}_{0}+\widehat{\beta}_{1} x+\widehat{\beta}_{2} x^{2}+\cdots+\widehat{\beta}_{p} x^{p} .
$$

You are interested in the regression derivative $m^{\prime}(x)$ at $x$.

(a) Write out the estimator $\widehat{m}_{K}^{\prime}(x)$ of $m^{\prime}(x)$.
(b) Is $\widehat{m}_{K}^{\prime}(x)$ is a linear function of the coefficient estimates?
(c) Use Theorem 20.8 to obtain the asymptotic distribution of $\widehat{m}_{K}^{\prime}(x)$.
(d) Show how to construct standard errors and confidence intervals for $\widehat{m}_{K}^{\prime}(x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume polynomial order $p \ge 1$ (for $p = 0$, the derivative functional vector vanishes identically so $V_{K} = 0$), evaluation at a fixed interior point $x \in \operatorname{int}(S)$ where $m$ is differentiable, and i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$ satisfying `Assumption 20.1` and `Assumption 20.2`. Note also the centering distinction in part (c): `Theorem 20.8` directly centers $\widehat{m}_{K}^{\prime}(x)$ at the projection derivative $m_{K}^{\prime}(x)$ under $\delta_{K}^{*} \to 0$, whereas centering at the true derivative $m^{\prime}(x)$ additionally requires derivative undersmoothing $\sqrt{n}|m_{K}^{\prime}(x) - m^{\prime}(x)|/V_{K}^{1/2}(x) \to 0$ (Newey (1997, Theorem 2)).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1425-1436; manuscript p. 743.

**Note (references).** (1) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

---

### Exercise 20.7

**Depends on:** Definition (20.17 cross-validation criterion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.7** Does rescaling $Y$ or $X$ (multiplying by a constant) affect the $\operatorname{CV}(K)$ function? The $K$ which minimizes it?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the rescaling constants are **nonzero** ($Y_{i}^{*} = c_{Y}Y_{i}$ with $c_{Y} \ne 0$ and $X_{i}^{*} = c_{X}X_{i}$ with $c_{X} \ne 0$), every leave-one-out design matrix has full column rank $\operatorname{rank}(\boldsymbol{X}_{K,(-i)}) = K$ ($h_{Kii} < 1$ for all $i$ and candidate $K \in \mathcal{K}_{n}$), and specify the basis family when rescaling $X$: for power polynomials $X_{K}(x) = (1, x, \dots, x^{K-1})^{\prime}$ the span is automatically scale-equivariant, whereas for splines one must distinguish scaling the knots proportionally ($\tau_{m}^{*} = c_{X}\tau_{m}$, preserving the subspace) from holding knots fixed in raw units.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1438-1438; manuscript p. 743.

---

### Exercise 20.8

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.8** Take the NPIV approximating equation (20.35) and error $e_{K}$.

(a) Does it satisfy $\mathbb{E}\left[e_{K} \mid Z\right]=0$ ?
(b) If $L=K$ can you define $\beta_{K}$ so that $\mathbb{E}\left[Z_{K} e_{K}\right]=0$ ?
(c) If $L>K$ does $\mathbb{E}\left[Z_{K} e_{K}\right]=0$ ?

**Referenced equations:**

$$
Y=X_{K}^{\prime} \beta_{K}+e_{K} \tag{20.35}
$$

**Note (printed slip).** Part (c) prints "If $L > K$ does $\mathbb{E}[Z_K e_K] = 0$?" where $Z_K$ does not depend on $L$; the overidentified $L$-instrument moment condition under $L > K$ is $\mathbb{E}[Z_L e_K] = 0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}\|X_{K}\|_{2}^{2} < \infty$, $\mathbb{E}\|Z_{L}\|_{2}^{2} < \infty$, $\mathbb{E}[Z_{L}Z_{L}^{\prime}] > 0$, and full column rank $\operatorname{rank}(\mathbb{E}[Z_{L}X_{K}^{\prime}]) = K$ (`Definition (20.26 NPIV model and series 2SLS estimator)`), with $m \notin \operatorname{span}(X_{K})$ allowed dynamically in general nonparametric regression. In part (c), read $\mathbb{E}[Z_{L}e_{K}] = 0$ as noted in `Note (printed slip)` and treat $\beta_{K}$ as the population 2SLS pseudo-true parameter $\beta_{K}^{\text{2SLS}} = \operatorname{argmin}_{b \in \mathbb{R}^{K}}\mathbb{E}[Z_{L}(Y - X_{K}^{\prime}b)]^{\prime}(\mathbb{E}[Z_{L}Z_{L}^{\prime}])^{-1}\mathbb{E}[Z_{L}(Y - X_{K}^{\prime}b)]$ (or check whether *any* $\beta_{K} \in \mathbb{R}^{K}$ can satisfy all $L$ moment conditions simultaneously for generic $m$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1440-1444; manuscript p. 743.

---

### Exercise 20.9

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.9** Take the cps09mar dataset (full sample).

(a) Estimate a $6^{\text {th }}$ order polynomial regression of $\log$ (wage) on experience. To reduce the ill-conditioned problem first rescale experience to lie in the interval [0, 1] before estimating the regression.
(b) Plot the estimated regression function along with $95 \%$ pointwise confidence intervals.
(c) Interpret the findings. How do you interpret the estimated function for experience levels above 65?

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1446-1450; manuscript p. 743.

---

### Exercise 20.10

**Depends on:** Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Exercise 20.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.10** Continuing the previous exercise, compute the cross-validation function (or alternatively the AIC) for polynomial orders 1 through 8.

(a) Which order minimizes the function?
(b) Plot the estimated regression function along with $95 \%$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): Because AIC is not defined inside Chapter 20, if using AIC rather than $\operatorname{CV}(K)$ in (20.32), follow `Definition (28.2 linear regression BIC AIC and CV)`: $\operatorname{AIC}(K) = n + n\log(2\pi\widehat{\sigma}_{K}^{2}) + 2(K + 1)$ where $\widehat{\sigma}_{K}^{2} = n^{-1}\sum_{i=1}^{n}\widehat{e}_{Ki}^{2}$ and $K = p + 1$ for polynomial order $p \in \{1, \dots, 8\}$ (dropping additive constants independent of $K$ gives the equivalent ranking criterion $n\log\widehat{\sigma}_{K}^{2} + 2K$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1452-1455; manuscript p. 744.

---

### Exercise 20.11

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.11** Take the cps09mar dataset (full sample).

(a) Estimate a $6{ }^{\text {th }}$ order polynomial regression of $\log$ (wage) on education. To reduce the ill-conditioned problem first rescale education to lie in the interval [0, 1].
(b) Plot the estimated regression function along with $95 \%$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): In `cps09mar`, `education` is recorded on a finite discrete set of attainment categories; full column rank of the $6^{\text{th}}$-order polynomial design matrix ($K = 7$) requires at least $7$ distinct observed values of `education` in the sample (`Definition (20.2 polynomial regression model)`), and plotting $\widehat{m}_{7}(x)$ with HC3 pointwise intervals (20.33) in original education years requires mapping grid points $x$ through the same min-max affine transformation $u = (x - \text{educ}_{\min})/(\text{educ}_{\max} - \text{educ}_{\min})$ used in estimation.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1457-1460; manuscript p. 744.

---

### Exercise 20.12

**Depends on:** Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Exercise 20.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.12** Continuing the previous exercise, compute the cross-validation function (or alternatively the AIC) for polynomial orders 1 through 8.

(a) Which order minimizes the function?
(b) Plot the estimated regression function along with $95 \%$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): Ensure `education` takes at least $p + 1 = 9$ distinct values in `cps09mar` so $\operatorname{rank}(\boldsymbol{X}_{K,(-i)}) = K$ holds up to order $p = 8$ ($K = 9$), and if using AIC rather than $\operatorname{CV}(K)$ in (20.32), apply `Definition (28.2 linear regression BIC AIC and CV)`: $\operatorname{AIC}(K) = n + n\log(2\pi\widehat{\sigma}_{K}^{2}) + 2(K + 1)$ with $\widehat{\sigma}_{K}^{2} = n^{-1}\sum_{i=1}^{n}\widehat{e}_{Ki}^{2}$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1462-1465; manuscript p. 744.

---

### Exercise 20.13

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.5 spline regression model and sieve basis), Definition (20.17 cross-validation criterion), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.13** Take the cps09mar dataset (full sample).

(a) Estimate quadratic spline regressions of $\log$ (wage) on experience. Estimate four models: (1) no knots (a quadratic); (2) one knot at 20 years; (3) two knots at 20 and 40; (4) four knots at 10, 20, 30, \& 40. Plot the four estimates. Intrepret your findings.
(b) Compare the four splines models using either cross-validation or AIC. Which is the preferred specification?
(c) For your selected specification plot the estimated regression function along with 95\% pointwise confidence intervals. Intrepret your findings.
(d) If you also estimated a polynomial specification do you prefer the polynomial or the quadratic spline estimates?

**Note (addendum).** Mathematical completion (problem hypotheses): Under `Definition (20.5 spline regression model and sieve basis)`, the four quadratic spline specifications ($p = 2$, $N \in \{0, 1, 2, 4\}$) have dimensions $K = 3 + N \in \{3, 4, 5, 7\}$; if comparing via AIC rather than $\operatorname{CV}(K)$ in (20.32), use `Definition (28.2 linear regression BIC AIC and CV)` with each model's respective parameter count $K \in \{3, 4, 5, 7\}$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1467-1472; manuscript p. 744.

---

### Exercise 20.14

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.5 spline regression model and sieve basis), Definition (20.17 cross-validation criterion), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.14** Take the cps09mar dataset (full sample).

(a) Estimate quadratic spline regressions of $\log$ (wage) on education. Estimate four models: (1) no knots (a quadratic); (2) one knot at 10 years; (3) three knots at 5, 10, and 15; (4) four knots at 4, 8, 12, \& 16. Plot the four estimates. Intrepret your findings.
(b) Compare the four splines models using either cross-validation or AIC. Which is the preferred specification?
(c) For your selected specification plot the estimated regression function along with 95\% pointwise confidence intervals. Intrepret your findings.

(d) If you also estimated a polynomial specification do you prefer the polynomial or the quadratic spline estimates?

**Note (addendum).** Mathematical completion (problem hypotheses): Because `education` in `cps09mar` is discrete, verify for each knot set—especially specification (4) with knots $\{4, 8, 12, 16\}$ ($K = 7$)—that the observed discrete support values of `education` render the truncated-power columns $(1, x, x^{2}, (x - \tau_{1})_{+}^{2}, \dots, (x - \tau_{N})_{+}^{2})$ linearly independent on every leave-one-out subsample ($h_{Kii} < 1$; e.g., if `education` has at most one distinct observed value strictly above $16$, $(x - 16)_{+}^{2}$ can become collinear or unit-leverage if a single observation lies at the top category); for AIC use `Definition (28.2 linear regression BIC AIC and CV)`.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1474-1480; manuscript p. 744.

---

### Exercise 20.15

**Depends on:** Definition (20.5 spline regression model and sieve basis), Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Definition (20.22 partially linear series model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.15** The RR2010 dataset is from Reinhart and Rogoff (2010). It contains observations on annual U.S. GDP growth rates, inflation rates, and the debt/gdp ratio for the long time span 1791-2009. The paper made the strong claim that GDP growth slows as debt/gdp increases, and in particular that this relationship is nonlinear with debt negatively affecting growth for debt ratios exceeding 90\%. Their full dataset includes 44 countries, our extract only includes the United States. Let $Y_{t}$ denote GDP growth and let $D_{t}$ denote debt/gdp. We will estimate the partially linear specification

$$
Y_{t}=\alpha Y_{t-1}+m\left(D_{t-1}\right)+e_{t}
$$

using a linear spline for $m(D)$.

(a) Estimate (1) linear model; (2) linear spline with one knot at $D_{t-1}=60$; (3) linear spline with two knots at 40 and 80 . Plot the three estimates.
(b) For the model with one knot plot with 95\% confidence intervals.
(c) Compare the three splines models using either cross-validation or AIC. Which is the preferred specification?
(d) Interpret the findings.

**Note (addendum).** Mathematical completion (problem hypotheses): Include an intercept inside the linear spline basis for $m(D_{t-1})$ (so $X_{2K}(D_{t-1}) = (1, D_{t-1}, (D_{t-1} - \tau_{1})_{+}, \dots)^{\prime}$ while $X_{1t} = Y_{t-1}$ has no separate constant, giving total regression dimensions $K_{\text{tot}} \in \{3, 4, 5\}$ across specifications (1)–(3) on the effective lagged sample $t = 2, \dots, T$ with missing-observation rows dropped consistently across all three models so CV/AIC are computed on identical sample sizes). Because $(Y_{t}, D_{t})$ is a persistence-exhibiting annual time series with lagged dependent variable $Y_{t-1}$, asymptotic validity requires stationarity/mixing and predeterminedness $\mathbb{E}[e_{t} \mid Y_{t-1}, D_{t-1}] = 0$ (for leave-one-out CV and HC3 intervals, martingale-difference / serially uncorrelated $e_{t}$, or Newey-West HAC standard errors if $e_{t}$ is serially correlated); when plotting $d \mapsto \widehat{m}(d)$ in parts (a)–(b), fix a common anchoring value for $Y_{t-1}$ (such as $\bar{Y}_{-1}$ or $0$) since $\alpha Y_{t-1}$ shifts the level, and use `Definition (28.2 linear regression BIC AIC and CV)` if computing AIC.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1482-1493; manuscript p. 745.

**Note (references).** (1) Reinhart, Carmen M. and Kenneth S. Rogoff (2010): “Growth in a time of debt,” *American Economic Review: Papers and Proceedings*, 100, 573-578. · [DOI 10.1257/aer.100.2.573](https://doi.org/10.1257/aer.100.2.573)

---

### Exercise 20.16

**Depends on:** Definition (20.5 spline regression model and sieve basis), Definition (20.19 clustered series regression and CR1 CR3 variance estimators), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.16** Take the DDK2011 dataset (full sample). Use a quadratic spline to estimate the regression of testscore on percentile.

(a) Estimate five models: (1) no knots (a quadratic); (2) one knot at 50; (3) two knots at 33 and 66; (4) three knots at 25, 50 \& 75; (5) knots at 20, 40, 60, \& 80. Plot the five estimates. Intrepret your findings.
(b) Select a model. Consider using leave-cluster-one CV.
(c) For your selected specification plot the estimated regression function along with 95\% pointwise confidence intervals. [Use cluster-robust standard errors.] Intrepret your findings.

**Note (addendum).** Mathematical completion (problem hypotheses): Cluster at the school level (`schoolid`, $g = 1, \dots, G$); well-posedness of leave-one-cluster-out cross-validation $\operatorname{CV}_{\text{cl}}(K) = \sum_{g=1}^{G}\tilde{\boldsymbol{e}}_{Kg}^{\prime}\tilde{\boldsymbol{e}}_{Kg}$ and CR3 variance estimation (`Definition (20.19 clustered series regression and CR1 CR3 variance estimators)`) requires $\det(\boldsymbol{I}_{n_{g}} - \boldsymbol{H}_{Kgg}) \ne 0$—equivalently $\operatorname{rank}(\boldsymbol{X}_{K}^{\prime}\boldsymbol{X}_{K} - \boldsymbol{X}_{Kg}^{\prime}\boldsymbol{X}_{Kg}) = K$—for every school $g$ across all five models ($K \in \{3, 4, 5, 6, 7\}$), and specify whether CR1 or CR3 from Section 20.19 is used for the $95\%$ pointwise intervals in part (c).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1495-1499; manuscript p. 745.

---

### Exercise 20.17

**Depends on:** Definition (20.2 polynomial regression model), Example (Section 20.6 Illustrating Spline Regression), Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Definition (20.22 partially linear series model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.17** The CHJ2004 dataset is from Cox, Hansen and Jimenez (2004). As described in Section 20.6 it contains a sample of 8684 urban Phillipino households. This paper studied the crowding-out impact of a family's income on non-governmental transfers. Estimate an analog of Figure 20.2(b) using polynomial regression. Regress transfers on a high-order polynomial in income, and possibly a set of regression controls. Ideally, select the polynomial order by cross-validation. You will need to rescale the variable income before taking polynomial powers. Plot the estimated function along with 95\% pointwise confidence intervals. Comment on the similarities and differences with Figure 20.2(b). For the regression controls consider the following options: (a) Include no additional controls; (b) Follow the original paper and Figure 20.2(b) by including the variables 12-26 listed in the data description file; (c) Make a different selection, possibly based on cross-validation.

**Note (addendum).** Mathematical completion (problem hypotheses): In the partially linear specifications (b) and (c) (`Definition (20.22 partially linear series model)`), $Y_{i} = X_{2K}(\text{income}_{i})^{\prime}\beta_{2K} + Z_{i}^{\prime}\beta_{1} + e_{K,i}$ (with intercept included in $X_{2K}$ and excluded from the non-collinear control vector $Z_{i}$, and $\operatorname{rank}([\boldsymbol{X}_{2K}, \boldsymbol{Z}]_{(-i)}) = K + \dim(Z)$ for all $i$), plotting the 1D regression function of `income` and its $95\%$ HC3 pointwise confidence intervals requires fixing a reference conditioning value $z_{0}$ for the controls (such as the sample mean $z_{0} = \bar{Z}$, matching Figure 20.2(b)), because both the plotted level $\widehat{m}_{K}(x; z_{0}) = X_{2K}(x)^{\prime}\widehat{\beta}_{2K} + z_{0}^{\prime}\widehat{\beta}_{1}$ and its standard error $\bigl((X_{2K}(x)^{\prime}, z_{0}^{\prime})\widehat{\boldsymbol{V}}_{\text{HC3}}(X_{2K}(x)^{\prime}, z_{0}^{\prime})^{\prime}\bigr)^{1/2}$ depend on $z_{0}$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1501-1501; manuscript p. 745.

**Note (references).** (1) Cox, Donald, Bruce E. Hansen, and Emmanuel Jimenez (2004): “How responsive are private transfers to income? Evidence from a laissez-faire economy,” *Journal of Public Economics*, 88, 2193-2219. · [DOI 10.1016/s0047-2727(03)00069-0](https://doi.org/10.1016/s0047-2727%2803%2900069-0)

---

### Exercise 20.18

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator), Example (Section 20.30 Angrist and Lavy 1999)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.18** The AL1999 dataset is from Angrist and Lavy (1999). It contains 4067 observations on classroom test scores and explanatory variables including those described in Section 20.30. In Section 20.30 we report a nonparametric instrumental variables regression of reading test scores (avgverb) on classize, disadvantaged, enrollment, and a dummy for grade=4, using the Angrist-Levy variable (20.42) as an instrument. Repeat the analysis but instead of reading test scores use math test scores (avgmath) as the dependent variable. Comment on the similarities and differences with the results for reading test scores.

**Referenced equations:**

$$
p=\frac{\text { enrollment }}{1+\lfloor 1-\text { enrollment/40 }\rfloor} \tag{20.42}
$$

**Note (printed slip).** The referenced Maimonides-rule instrument (20.42) prints $p = \frac{\text{enrollment}}{1 + \lfloor 1 - \text{enrollment}/40 \rfloor}$, which divides by zero for $\text{enrollment} \in (40, 80]$ (integer enrollments $41, \ldots, 80$); read $p = \frac{\text{enrollment}}{1 + \lfloor (\text{enrollment} - 1)/40 \rfloor}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Use the corrected Maimonides-rule instrument $p = \frac{\text{enrollment}}{1 + \lfloor(\text{enrollment} - 1)/40\rfloor}$ in place of (20.42) (`Note (printed slip)`), cluster standard errors and Wald tests at the school level as in `Example (Section 20.30 Angrist and Lavy 1999)` (verifying full rank of $\boldsymbol{Z}_{10}^{\prime}\boldsymbol{X}_{10}$ on the `avgmath` sample), and if computing the predicted 20-to-40 class-size impact $\theta$ at the sample mean of `disadvantaged/14`, use the interaction coefficient $\beta_{7}$ rather than $\beta_{4}$ ($\theta = \frac{1}{2}\beta_{1} + \frac{3}{4}\beta_{2} + \frac{7}{8}\beta_{3} + \frac{1}{2}\overline{(\text{disadvantaged}/14)}\,\beta_{7}$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1503-1503; manuscript p. 745.

**Note (references).** (1) Angrist, Joshua D. and Victor Lavy (1999): “Using Maimonides’ rule to estimate the effect of class size on scholastic achievement,” *Quarterly Journal of Economics*, 114, 533-575. · [DOI 10.1162/003355399556061](https://doi.org/10.1162/003355399556061)
