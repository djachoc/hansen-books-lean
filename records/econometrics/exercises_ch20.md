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
    Y=-1+2 X+5(X-1) \mathbb{1}\lbrace X \geq 1\rbrace-3(X-2) \mathbb{1}\lbrace X \geq 2\rbrace+e .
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
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2}\left(x-\tau _ {1}\right) \mathbb{1}\left\lbrace x \geq \tau _ {1}\right\rbrace+\beta _ {3}\left(x-\tau _ {2}\right) \mathbb{1}\left\lbrace x \geq \tau _ {2}\right\rbrace+\beta _ {4}\left(x-\tau _ {3}\right) \mathbb{1}\left\lbrace x \geq \tau _ {3}\right\rbrace .
$$

Find the inequality restrictions on the coefficients $\beta _ {j}$ so that $m _ {K}(x)$ is non-decreasing.

**Note (addendum).** Mathematical completion (problem hypotheses): For the coefficient inequalities characterizing global monotonicity of $m _ {K}(x)$ to be uniquely determined by $(\beta _ {0}, \beta _ {1}, \beta _ {2}, \beta _ {3}, \beta _ {4})$, assume the domain of $x$ is $ℝ$ (or an interval $[a, b]$ containing all three knots in its interior) and the knots are strictly ordered: $a \lt \tau _ {1} \lt \tau _ {2} \lt \tau _ {3} \lt b$ (if two knots coincide or a knot lies outside the domain, individual knot coefficients are not separately constrained).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1405-1411; manuscript p. 743.

---

### Exercise 20.3

**Depends on:** Definition (20.5 spline regression model and sieve basis), Exercise 20.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.3** Take the linear spline from the previous question. Find the inequality restrictions on the coefficients $\beta _ {j}$ so that $m _ {K}(x)$ is concave.

**Note (addendum).** Mathematical completion (problem hypotheses): Retain from `Exercise 20.2` that $m _ {K}$ is evaluated on $ℝ$ (or on an interval $[a, b]$ with strictly ordered interior knots $a \lt \tau _ {1} \lt \tau _ {2} \lt \tau _ {3} \lt b$), and use the standard convex-analysis definition that $m _ {K}$ is concave on $[a, b]$ if $m _ {K}((1 - \lambda)x + \lambda y) \ge (1 - \lambda)m _ {K}(x) + \lambda m _ {K}(y)$ for all $x, y \in [a, b]$ and $\lambda \in [0, 1]$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1413-1413; manuscript p. 743.

---

### Exercise 20.4

**Depends on:** Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.4** Take the quadratic spline with three knots

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{3}+\beta _ {3}\left(x-\tau _ {1}\right)^{2} \mathbb{1}\left\lbrace x \geq \tau _ {1}\right\rbrace+\beta _ {4}\left(x-\tau _ {2}\right)^{2} \mathbb{1}\left\lbrace x \geq \tau _ {2}\right\rbrace+\beta _ {5}\left(x-\tau _ {3}\right)^{2} \mathbb{1}\left\lbrace x \geq \tau _ {3}\right\rbrace .
$$

Find the inequality restrictions on the coefficients $\beta _ {j}$ so that $m _ {K}(x)$ is concave.

**Note (printed slip).** The displayed "quadratic spline with three knots" prints $\beta _ 2 x^3$ instead of $\beta _ 2 x^2$ in its baseline polynomial part.

**Note (addendum).** Mathematical completion (problem hypotheses): Read the baseline quadratic term as $\beta _ {2}x^{2}$ in place of the printed $\beta _ {2}x^{3}$ (`Note (printed slip)`), and assume $m _ {K}$ is evaluated across the full real line $ℝ$ (so each outer segment $(-\infty, \tau _ {1})$ and $(\tau _ {3}, \infty)$ is unbounded; on a bounded interval $[a, b]$ with $a \lt \tau _ {1} \lt \tau _ {2} \lt \tau _ {3} \lt b$, obtain the conditions for concavity on $[a, b]$ by requiring $m _ {K}^{\prime\prime}(x) \le 0$ on every open knot subinterval since $m _ {K} \in C^{1}$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1415-1421; manuscript p. 743.

---

### Exercise 20.5

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.5** Consider spline estimation with one knot $\tau$. Explain why the knot $\tau$ must be within the sample support of $X$. [Explain what happens if you estimate the regression with the knot placed outside the support of $X$ ].

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a truncated-power spline of integer degree $p \ge 0$ (`Definition (20.5 spline regression model and sieve basis)`) with regressor vector $X _ {K}(x) = (1, x, \dots, x^{p}, (x - \tau)^{p}\mathbb{1}\lbrace x \ge \tau\rbrace)^{\prime}$ ($K = p + 2$), at least $p + 2$ distinct sample observations, and compact sample range $[X _ {\min}, X _ {\max}]$ where $X _ {\min} := \min _ {1 \le i \le n}X _ {i} \lt X _ {\max} := \max _ {1 \le i \le n}X _ {i}$; examine both $\tau \ge X _ {\max}$ (or $\tau \gt X _ {\max}$ when $p = 0$) and $\tau \le X _ {\min}$ so that every sample observation lies on one side of $\tau$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1423-1423; manuscript p. 743.

---

### Exercise 20.6

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model), Definition (20.13 linear functional estimator and variance), Theorem 20.8, Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.6** You estimate the polynomial regression model:

$$
    \widehat{m} _ {K}(x)=\widehat{\beta} _ {0}+\widehat{\beta} _ {1} x+\widehat{\beta} _ {2} x^{2}+\cdots+\widehat{\beta} _ {p} x^{p} .
$$

You are interested in the regression derivative $m^{\prime}(x)$ at $x$.

(a) Write out the estimator $\widehat{m} _ {K}^{\prime}(x)$ of $m^{\prime}(x)$.
(b) Is $\widehat{m} _ {K}^{\prime}(x)$ is a linear function of the coefficient estimates?
(c) Use Theorem 20.8 to obtain the asymptotic distribution of $\widehat{m} _ {K}^{\prime}(x)$.
(d) Show how to construct standard errors and confidence intervals for $\widehat{m} _ {K}^{\prime}(x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume polynomial order $p \ge 1$ (for $p = 0$, the derivative functional vector vanishes identically so $V _ {K} = 0$), evaluation at a fixed interior point $x \in \mathop{\mathrm{int}}\nolimits(S)$ where $m$ is differentiable, and i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ satisfying `Assumption 20.1` and `Assumption 20.2`. Note also the centering distinction in part (c): `Theorem 20.8` directly centers $\widehat{m} _ {K}^{\prime}(x)$ at the projection derivative $m _ {K}^{\prime}(x)$ under $\delta _ {K}^{\ast} \to 0$, whereas centering at the true derivative $m^{\prime}(x)$ additionally requires derivative undersmoothing $\sqrt{n}\vert m _ {K}^{\prime}(x) - m^{\prime}(x)\vert/V _ {K}^{1/2}(x) \to 0$ (Newey (1997, Theorem 2)).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1425-1436; manuscript p. 743.

**Note (references).** (1) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

---

### Exercise 20.7

**Depends on:** Definition (20.17 cross-validation criterion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.7** Does rescaling $Y$ or $X$ (multiplying by a constant) affect the $\mathop{\mathrm{CV}}\nolimits(K)$ function? The $K$ which minimizes it?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the rescaling constants are **nonzero** ($Y _ {i}^{\ast} = c _ {Y}Y _ {i}$ with $c _ {Y} \ne 0$ and $X _ {i}^{\ast} = c _ {X}X _ {i}$ with $c _ {X} \ne 0$), every leave-one-out design matrix has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K,(-i)}) = K$ ($h _ {Kii} \lt 1$ for all $i$ and candidate $K \in 𝒦 _ {n}$), and specify the basis family when rescaling $X$: for power polynomials $X _ {K}(x) = (1, x, \dots, x^{K-1})^{\prime}$ the span is automatically scale-equivariant, whereas for splines one must distinguish scaling the knots proportionally ($\tau _ {m}^{\ast} = c _ {X}\tau _ {m}$, preserving the subspace) from holding knots fixed in raw units.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1438-1438; manuscript p. 743.

---

### Exercise 20.8

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.8** Take the NPIV approximating equation (20.35) and error $e _ {K}$.

(a) Does it satisfy $𝔼\left[e _ {K} \mid Z\right]=0$ ?
(b) If $L=K$ can you define $\beta _ {K}$ so that $𝔼\left[Z _ {K} e _ {K}\right]=0$ ?
(c) If $L\gt K$ does $𝔼\left[Z _ {K} e _ {K}\right]=0$ ?

**Referenced equations:**

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.35)
$$

**Note (printed slip).** Part (c) prints "If $L \gt K$ does $𝔼[Z _ K e _ K] = 0$?" where $Z _ K$ does not depend on $L$; the overidentified $L$-instrument moment condition under $L \gt K$ is $𝔼[Z _ L e _ K] = 0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X _ {K}\Vert _ {2}^{2} \lt \infty$, $𝔼\Vert Z _ {L}\Vert _ {2}^{2} \lt \infty$, $𝔼[Z _ {L}Z _ {L}^{\prime}] \gt 0$, and full column rank $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {L}X _ {K}^{\prime}]) = K$ (`Definition (20.26 NPIV model and series 2SLS estimator)`), with $m \notin \mathop{\mathrm{span}}\nolimits(X _ {K})$ allowed dynamically in general nonparametric regression. In part (c), read $𝔼[Z _ {L}e _ {K}] = 0$ as noted in `Note (printed slip)` and treat $\beta _ {K}$ as the population 2SLS pseudo-true parameter $\beta _ {K}^{\text{2SLS}} = \mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{K}}𝔼[Z _ {L}(Y - X _ {K}^{\prime}b)]^{\prime}(𝔼[Z _ {L}Z _ {L}^{\prime}])^{-1}𝔼[Z _ {L}(Y - X _ {K}^{\prime}b)]$ (or check whether *any* $\beta _ {K} \in ℝ^{K}$ can satisfy all $L$ moment conditions simultaneously for generic $m$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1440-1444; manuscript p. 743.

---

### Exercise 20.9

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.9** Take the cps09mar dataset (full sample).

(a) Estimate a $6^{\text {th }}$ order polynomial regression of $\log$ (wage) on experience. To reduce the ill-conditioned problem first rescale experience to lie in the interval [0, 1] before estimating the regression.
(b) Plot the estimated regression function along with $95 {\char"25}$ pointwise confidence intervals.
(c) Interpret the findings. How do you interpret the estimated function for experience levels above 65?

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1446-1450; manuscript p. 743.

---

### Exercise 20.10

**Depends on:** Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Exercise 20.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.10** Continuing the previous exercise, compute the cross-validation function (or alternatively the AIC) for polynomial orders 1 through 8.

(a) Which order minimizes the function?
(b) Plot the estimated regression function along with $95 {\char"25}$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): Because AIC is not defined inside Chapter 20, if using AIC rather than $\mathop{\mathrm{CV}}\nolimits(K)$ in (20.32), follow `Definition (28.2 linear regression BIC AIC and CV)`: $\mathop{\mathrm{AIC}}\nolimits(K) = n + n\log(2\pi\widehat{\sigma} _ {K}^{2}) + 2(K + 1)$ where $\widehat{\sigma} _ {K}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {Ki}^{2}$ and $K = p + 1$ for polynomial order $p \in \lbrace1, \dots, 8\rbrace$ (dropping additive constants independent of $K$ gives the equivalent ranking criterion $n\log\widehat{\sigma} _ {K}^{2} + 2K$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1452-1455; manuscript p. 744.

---

### Exercise 20.11

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.11** Take the cps09mar dataset (full sample).

(a) Estimate a $6{ }^{\text {th }}$ order polynomial regression of $\log$ (wage) on education. To reduce the ill-conditioned problem first rescale education to lie in the interval [0, 1].
(b) Plot the estimated regression function along with $95 {\char"25}$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): In `cps09mar`, `education` is recorded on a finite discrete set of attainment categories; full column rank of the $6^{\text{th}}$-order polynomial design matrix ($K = 7$) requires at least ${7}$ distinct observed values of `education` in the sample (`Definition (20.2 polynomial regression model)`), and plotting $\widehat{m} _ {7}(x)$ with HC3 pointwise intervals (20.33) in original education years requires mapping grid points $x$ through the same min-max affine transformation $u = (x - \text{educ} _ {\min})/(\text{educ} _ {\max} - \text{educ} _ {\min})$ used in estimation.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1457-1460; manuscript p. 744.

---

### Exercise 20.12

**Depends on:** Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Exercise 20.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.12** Continuing the previous exercise, compute the cross-validation function (or alternatively the AIC) for polynomial orders 1 through 8.

(a) Which order minimizes the function?
(b) Plot the estimated regression function along with $95 {\char"25}$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): Ensure `education` takes at least $p + 1 = 9$ distinct values in `cps09mar` so $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K,(-i)}) = K$ holds up to order $p = 8$ ($K = 9$), and if using AIC rather than $\mathop{\mathrm{CV}}\nolimits(K)$ in (20.32), apply `Definition (28.2 linear regression BIC AIC and CV)`: $\mathop{\mathrm{AIC}}\nolimits(K) = n + n\log(2\pi\widehat{\sigma} _ {K}^{2}) + 2(K + 1)$ with $\widehat{\sigma} _ {K}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {Ki}^{2}$.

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

**Note (addendum).** Mathematical completion (problem hypotheses): Under `Definition (20.5 spline regression model and sieve basis)`, the four quadratic spline specifications ($p = 2$, $N \in \lbrace0, 1, 2, 4\rbrace$) have dimensions $K = 3 + N \in \lbrace3, 4, 5, 7\rbrace$; if comparing via AIC rather than $\mathop{\mathrm{CV}}\nolimits(K)$ in (20.32), use `Definition (28.2 linear regression BIC AIC and CV)` with each model's respective parameter count $K \in \lbrace3, 4, 5, 7\rbrace$.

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

**Note (addendum).** Mathematical completion (problem hypotheses): Because `education` in `cps09mar` is discrete, verify for each knot set—especially specification (4) with knots ${\lbrace4, 8, 12, 16\rbrace}$ ($K = 7$)—that the observed discrete support values of `education` render the truncated-power columns $(1, x, x^{2}, (x - \tau _ {1}) _ {+}^{2}, \dots, (x - \tau _ {N}) _ {+}^{2})$ linearly independent on every leave-one-out subsample ($h _ {Kii} \lt 1$; e.g., if `education` has at most one distinct observed value strictly above ${16}$, $(x - 16) _ {+}^{2}$ can become collinear or unit-leverage if a single observation lies at the top category); for AIC use `Definition (28.2 linear regression BIC AIC and CV)`.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1474-1480; manuscript p. 744.

---

### Exercise 20.15

**Depends on:** Definition (20.5 spline regression model and sieve basis), Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Definition (20.22 partially linear series model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.15** The RR2010 dataset is from Reinhart and Rogoff (2010). It contains observations on annual U.S. GDP growth rates, inflation rates, and the debt/gdp ratio for the long time span 1791-2009. The paper made the strong claim that GDP growth slows as debt/gdp increases, and in particular that this relationship is nonlinear with debt negatively affecting growth for debt ratios exceeding 90\%. Their full dataset includes 44 countries, our extract only includes the United States. Let $Y _ {t}$ denote GDP growth and let $D _ {t}$ denote debt/gdp. We will estimate the partially linear specification

$$
    Y _ {t}=\alpha Y _ {t-1}+m\left(D _ {t-1}\right)+e _ {t}
$$

using a linear spline for $m(D)$.

(a) Estimate (1) linear model; (2) linear spline with one knot at $D _ {t-1}=60$; (3) linear spline with two knots at 40 and 80 . Plot the three estimates.
(b) For the model with one knot plot with 95\% confidence intervals.
(c) Compare the three splines models using either cross-validation or AIC. Which is the preferred specification?
(d) Interpret the findings.

**Note (addendum).** Mathematical completion (problem hypotheses): Include an intercept inside the linear spline basis for $m(D _ {t-1})$ (so $X _ {2K}(D _ {t-1}) = (1, D _ {t-1}, (D _ {t-1} - \tau _ {1}) _ {+}, \dots)^{\prime}$ while $X _ {1t} = Y _ {t-1}$ has no separate constant, giving total regression dimensions $K _ {\text{tot}} \in \lbrace3, 4, 5\rbrace$ across specifications (1)–(3) on the effective lagged sample $t = 2, \dots, T$ with missing-observation rows dropped consistently across all three models so CV/AIC are computed on identical sample sizes). Because $(Y _ {t}, D _ {t})$ is a persistence-exhibiting annual time series with lagged dependent variable $Y _ {t-1}$, asymptotic validity requires stationarity/mixing and predeterminedness $𝔼[e _ {t} \mid Y _ {t-1}, D _ {t-1}] = 0$ (for leave-one-out CV and HC3 intervals, martingale-difference / serially uncorrelated $e _ {t}$, or Newey-West HAC standard errors if $e _ {t}$ is serially correlated); when plotting $d \mapsto \widehat{m}(d)$ in parts (a)–(b), fix a common anchoring value for $Y _ {t-1}$ (such as $\bar{Y} _ {-1}$ or ${0}$) since $\alpha Y _ {t-1}$ shifts the level, and use `Definition (28.2 linear regression BIC AIC and CV)` if computing AIC.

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

**Note (addendum).** Mathematical completion (problem hypotheses): Cluster at the school level (`schoolid`, $g = 1, \dots, G$); well-posedness of leave-one-cluster-out cross-validation $\mathop{\mathrm{CV}}\nolimits _ {\text{cl}}(K) = \sum _ {g=1}^{G}\tilde{𝒆} _ {Kg}^{\prime}\tilde{𝒆} _ {Kg}$ and CR3 variance estimation (`Definition (20.19 clustered series regression and CR1 CR3 variance estimators)`) requires $\det(𝑰 _ {n _ {g}} - 𝑯 _ {Kgg}) \ne 0$—equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}^{\prime}𝑿 _ {K} - 𝑿 _ {Kg}^{\prime}𝑿 _ {Kg}) = K$—for every school $g$ across all five models ($K \in \lbrace3, 4, 5, 6, 7\rbrace$), and specify whether CR1 or CR3 from Section 20.19 is used for the $95{\char"25}$ pointwise intervals in part (c).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1495-1499; manuscript p. 745.

---

### Exercise 20.17

**Depends on:** Definition (20.2 polynomial regression model), Example (Section 20.6 Illustrating Spline Regression), Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Definition (20.22 partially linear series model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.17** The CHJ2004 dataset is from Cox, Hansen and Jimenez (2004). As described in Section 20.6 it contains a sample of 8684 urban Phillipino households. This paper studied the crowding-out impact of a family's income on non-governmental transfers. Estimate an analog of Figure 20.2(b) using polynomial regression. Regress transfers on a high-order polynomial in income, and possibly a set of regression controls. Ideally, select the polynomial order by cross-validation. You will need to rescale the variable income before taking polynomial powers. Plot the estimated function along with 95\% pointwise confidence intervals. Comment on the similarities and differences with Figure 20.2(b). For the regression controls consider the following options: (a) Include no additional controls; (b) Follow the original paper and Figure 20.2(b) by including the variables 12-26 listed in the data description file; (c) Make a different selection, possibly based on cross-validation.

**Note (addendum).** Mathematical completion (problem hypotheses): In the partially linear specifications (b) and (c) (`Definition (20.22 partially linear series model)`), $Y _ {i} = X _ {2K}(\text{income} _ {i})^{\prime}\beta _ {2K} + Z _ {i}^{\prime}\beta _ {1} + e _ {K,i}$ (with intercept included in $X _ {2K}$ and excluded from the non-collinear control vector $Z _ {i}$, and $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {2K}, 𝒁] _ {(-i)}) = K + \dim(Z)$ for all $i$), plotting the 1D regression function of `income` and its $95{\char"25}$ HC3 pointwise confidence intervals requires fixing a reference conditioning value $z _ {0}$ for the controls (such as the sample mean $z _ {0} = \bar{Z}$, matching Figure 20.2(b)), because both the plotted level $\widehat{m} _ {K}(x; z _ {0}) = X _ {2K}(x)^{\prime}\widehat{\beta} _ {2K} + z _ {0}^{\prime}\widehat{\beta} _ {1}$ and its standard error $\bigl((X _ {2K}(x)^{\prime}, z _ {0}^{\prime})\widehat{𝑽} _ {\text{HC3}}(X _ {2K}(x)^{\prime}, z _ {0}^{\prime})^{\prime}\bigr)^{1/2}$ depend on $z _ {0}$.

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
    p=\frac{\text { enrollment }}{1+\lfloor 1-\text { enrollment/40 }\rfloor} \qquad (20.42)
$$

**Note (printed slip).** The referenced Maimonides-rule instrument (20.42) prints $p = \frac{\text{enrollment}}{1 + \lfloor 1 - \text{enrollment}/40 \rfloor}$, which divides by zero for $\text{enrollment} \in (40, 80]$ (integer enrollments ${41, \ldots, 80}$); read $p = \frac{\text{enrollment}}{1 + \lfloor (\text{enrollment} - 1)/40 \rfloor}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Use the corrected Maimonides-rule instrument $p = \frac{\text{enrollment}}{1 + \lfloor(\text{enrollment} - 1)/40\rfloor}$ in place of (20.42) (`Note (printed slip)`), cluster standard errors and Wald tests at the school level as in `Example (Section 20.30 Angrist and Lavy 1999)` (verifying full rank of $𝒁 _ {10}^{\prime}𝑿 _ {10}$ on the `avgmath` sample), and if computing the predicted 20-to-40 class-size impact $\theta$ at the sample mean of `disadvantaged/14`, use the interaction coefficient $\beta _ {7}$ rather than $\beta _ {4}$ ($\theta = \frac{1}{2}\beta _ {1} + \frac{3}{4}\beta _ {2} + \frac{7}{8}\beta _ {3} + \frac{1}{2}\overline{(\text{disadvantaged}/14)}\thinspace\beta _ {7}$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1503-1503; manuscript p. 745.

**Note (references).** (1) Angrist, Joshua D. and Victor Lavy (1999): “Using Maimonides’ rule to estimate the effect of class size on scholastic achievement,” *Quarterly Journal of Economics*, 114, 533-575. · [DOI 10.1162/003355399556061](https://doi.org/10.1162/003355399556061)
