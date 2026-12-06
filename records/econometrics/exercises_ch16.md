<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch16.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 14 entries (14 Exercise); 14 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 16.1

**Depends on:** Definition (16.2 partial sum process), Theorem 16.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.1** Take $S _ {t}=S _ {t-1}+e _ {t}$ with $S _ {0}=0$ and $e _ {t}$ i.i.d. $\left(0, \sigma^{2}\right)$.

(a) Calculate $𝔼\left[S _ {t}\right]$ and $\mathop{\mathrm{var}}\nolimits\left[S _ {t}\right]$.
(b) Set $Y _ {t}=\left(S _ {t}-𝔼\left[S _ {t}\right]\right) / \sqrt{\mathop{\mathrm{var}}\nolimits\left[S _ {t}\right]}$. By construction $𝔼\left[Y _ {t}\right]=0$ and $\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=1$. Is $Y _ {t}$ stationary?
(c) Find the asymptotic distribution of $Y _ {\lfloor n r\rfloor}$ for $r \in[\delta, 1]$.

**Note (addendum).** Mathematical completion (problem hypotheses): For $Y _ {t} = (S _ {t} - 𝔼[S _ {t}])/\sqrt{\mathop{\mathrm{var}}\nolimits[S _ {t}]}$ in part (b) to be well-defined without division by zero, assume $\sigma^{2} \gt 0$ and restrict the index to integers $t \ge 1$ (since $S _ {0} = 0$ has zero variance); in part (c), assume $\delta \in (0, 1]$ with $n \ge \lceil 1/\delta \rceil$ so $\lfloor nr \rfloor \ge 1$ for all $r \in [\delta, 1]$, and interpret the asymptotic distribution on $r \in [\delta, 1]$ as functional weak convergence in $\ell^{\infty}([\delta, 1])$ equipped with the uniform metric $\sup _ {\delta \le r \le 1}\vert\cdot\vert$.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1790-1794; manuscript p. 599.

---

### Exercise 16.2

**Depends on:** Theorem 16.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.2** Find the Beveridge-Nelson decomposition of $\Delta Y _ {t}=e _ {t}+\Theta _ {1} e _ {t-1}+\Theta _ {2} e _ {t-2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ {t}) _ {t \in ℤ}$ is an $ℝ^{m}$-valued mean-zero white-noise process with finite covariance matrix $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \lt \infty$, $\Theta _ {1}, \Theta _ {2} \in ℝ^{m \times m}$ are conformable constant coefficient matrices, and (if expressing $Y _ {t}$ in levels as well as $\Delta Y _ {t}$) $Y _ {0}$ is a given $ℝ^{m}$-valued initial condition.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1796-1796; manuscript p. 599.

---

### Exercise 16.3

**Depends on:** Definition 16.2, Theorem 16.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.3** Suppose $Y _ {t}=X _ {t}+u _ {t}$ where $X _ {t}=X _ {t-1}+e _ {t}$ with $\left(e _ {t}, u _ {t}\right) \sim I(0)$.

(a) Is $Y _ {t} I(0)$ or $I(1)$ ?.
(b) Find the asymptotic functional distribution of $\mathrm{n}^{-1 / 2} Y _ {\lfloor n r\rfloor}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret $(e _ {t}, u _ {t}) \sim I(0)$ as joint weak stationarity of $(e _ {t}, u _ {t})^{\prime} \in ℝ^{2}$ with $𝔼[e _ {t}] = 𝔼[u _ {t}] = 0$, absolutely summable autocovariances, and strictly positive scalar long-run variance $\omega _ {e}^{2} = \sum _ {\ell=-\infty}^{\infty}𝔼[e _ {t}e _ {t-\ell}] \gt 0$ of $e _ {t}$ (with finite initial condition $X _ {0} = O _ {p}(1){}$); for the functional limit in part (b), additionally assume $e _ {t}$ satisfies the FCLT conditions of `Theorem 16.3` or `Theorem 16.4` and $u _ {t}$ is strictly stationary with $𝔼[u _ {t}^{2}] \lt \infty$ (so `Theorem 6.15` applies on $r \in [0, 1]$).

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1798-1801; manuscript p. 599.

---

### Exercise 16.4

**Depends on:** Definition (16.5 over-differenced process), Definition 16.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.4** Let $Y _ {t}=e _ {t}$ be i.i.d. and $X _ {t}=\Delta Y _ {t}$.

(a) Show that $Y _ {t}$ is stationary and $I(0)$.
(b) Show that $X _ {t}$ is stationary but not $I(0)$.

**Note (addendum).** Mathematical completion (problem hypotheses): For weak stationarity and `Definition 16.2` to apply, assume $e _ {t} \in ℝ$ has finite, strictly positive variance $0 \lt \sigma^{2} = \mathop{\mathrm{var}}\nolimits[e _ {t}] \lt \infty$ (if $𝔼[e _ {t}^{2}] = \infty$, weak stationarity fails; if $\sigma^{2} = 0$, $Y _ {t}$ is constant a.s. with zero long-run variance).

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1803-1806; manuscript p. 599.

---

### Exercise 16.5

**Depends on:** Definition 16.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.5** Let $U _ {t}=U _ {t-1}+e _ {t}, Y _ {t}=U _ {t}+v _ {t}$ and $X _ {t}=2 U _ {t}+w _ {t}$, where $\left(e _ {t}, v _ {t}, w _ {t}\right)$ is an i.i.d. sequence. Find the cointegrating vector for $\left(Y _ {t}, X _ {t}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): For `Definition 16.5` to apply cleanly, assume $(e _ {t}, v _ {t}, w _ {t})^{\prime} \in ℝ^{3}$ has finite second moments with $𝔼[e _ {t}] = 0$ (ruling out a deterministic linear drift in $U _ {t}$, and taking $U _ {0}$ non-deterministic/finite), $\mathop{\mathrm{var}}\nolimits[e _ {t}] \gt 0$ (so $U _ {t}$ is genuinely $I(1){}$), and $\mathop{\mathrm{var}}\nolimits[2v _ {t} - w _ {t}] \gt 0$ (so the stationary linear combination has strictly positive variance rather than vanishing identically), and fix a scale normalization (such as setting the first component to ${1}$) since cointegrating vectors are identified only up to nonzero scalar multiples.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1808-1808; manuscript p. 599.

---

### Exercise 16.6

**Depends on:** Theorem 16.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.6** Take the AR(1) model $Y _ {t}=\alpha Y _ {t-1}+e _ {t}$ with i.i.d. $e _ {t}$ and the least squares estimator $\widehat{\alpha}$. In Chaper 14 we learned that the asymptotic distribution when ${\vert\alpha\vert\lt1}$ is $\sqrt{n}(\widehat{\alpha}-\alpha) \xrightarrow[d]{ } \mathrm{N}\left(0,1-\alpha^{2}\right)$. How do you reconcile this with Theorem 16.9, especially for $\alpha$ close to one?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $e _ {t}$ has mean $𝔼[e _ {t}] = 0$ and finite, strictly positive variance $0 \lt \sigma^{2} = 𝔼[e _ {t}^{2}] \lt \infty$ (with $Y _ {0} = O _ {p}(1)$, and no intercept included in the OLS regression so the setup matches `Theorem 16.9`).

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1810-1810; manuscript p. 599.

---

### Exercise 16.7

**Depends on:** Definition 16.5, Theorem 16.17

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.7** Take the VECM(1) model $\Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+e _ {t}$. Show that $Z _ {t}=\beta^{\prime} Y _ {t}$ follows an AR(1) process.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {t}, e _ {t} \in ℝ^{m}$, $(e _ {t})$ is mean-zero white noise with covariance $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \gt 0$, and $\alpha, \beta \in ℝ^{m \times r}$ have full column rank $r$ with $r = 1$ so $Z _ {t} = \beta^{\prime}Y _ {t} \in ℝ$ is scalar (for $1 \lt r \lt m$, $Z _ {t} \in ℝ^{r}$ follows a first-order vector autoregression $\mathop{\mathrm{VAR}}\nolimits(1){}$); note that causal stationarity of the resulting autoregression additionally requires ${\vert\lambda\vert \lt 1}$ for every eigenvalue $\lambda$ of $𝑰 _ {r} + \beta^{\prime}\alpha$.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1812-1812; manuscript p. 599.

---

### Exercise 16.8

**Depends on:** Theorem 16.10, Theorem 16.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.8** An economist estimates the model $Y _ {t}=\alpha Y _ {t-1}+e _ {t}$ and finds $\widehat{\alpha}=0.9$ with $s(\widehat{\alpha})=0.05$. They assert: "The t-statistic for testing $\alpha=1$ is 2, so $\alpha=1$ is rejected." Is there an error in their reasoning?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {t} = \alpha Y _ {t-1} + e _ {t}$ is estimated by ordinary least squares without an intercept on a large sample of size $n$ with classical homoskedastic standard error $s(\widehat{\alpha}) = 0.05$, where $(e _ {t}, ℱ _ {t})$ is a strictly stationary, ergodic martingale difference sequence satisfying $0 \lt \sigma^{2} = 𝔼[e _ {t}^{2}] \lt \infty$, and the hypothesis of a unit root $ℍ _ {0} : \alpha = 1$ is tested against the stationary alternative $ℍ _ {1} : \alpha \lt 1$ at a conventional significance level (such as $5{\char"25}$).

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1814-1814; manuscript p. 599.

---

### Exercise 16.9

**Depends on:** Theorem 16.9, Theorem 16.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.9** An economist estimates the model $Y _ {t}=\alpha Y _ {t-1}+e _ {t}$ and finds $\widehat{\alpha}=0.9$ with $s(\widehat{\alpha})=0.04$. They assert: "The 95\% confidence interval for $\alpha$ is [0.82, 0.98] which does not contain 1. So $\alpha=1$ is not consistent with the data." Is there an error in their reasoning?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {t} = \alpha Y _ {t-1} + e _ {t}$ is estimated by ordinary least squares without an intercept on a sample of size $n$ with classical homoskedastic standard error $s(\widehat{\alpha}) = 0.04$, where $(e _ {t}, ℱ _ {t})$ is a strictly stationary, ergodic martingale difference sequence satisfying $0 \lt \sigma^{2} = 𝔼[e _ {t}^{2}] \lt \infty$, and $[0.82, 0.98]$ is formed as the symmetric normal-theory interval $\widehat{\alpha} \pm 2\thinspace s(\widehat{\alpha})$.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1816-1816; manuscript p. 599.

---

### Exercise 16.10

**Depends on:** Theorem 16.11, Theorem 16.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.10** An economist takes $Y _ {t}$, detrends to obtain the detrended series $Z _ {t}$, applies a ADF test to $Z _ {t}$ and finds $\mathrm{ADF}=-2.5$. They assert: "Stata provides the $5 {\char"25}$ critical value -1.9 with p-value less than $1 {\char"25}$. Thus we reject the null hypothesis of a unit root." Is there an error in their reasoning?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Z _ {t}$ denotes the ordinary least squares residual from linearly detrending $Y _ {t}$ on $(1, t)^{\prime}$ over $t = 1, \dots, n$, and that the innovations driving $Y _ {t}$ satisfy the martingale-difference and finite positive-variance conditions ($0 \lt \sigma^{2} \lt \infty$) of `Theorem 16.14`.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1818-1818; manuscript p. 599.

---

### Exercise 16.11

**Depends on:** Definition (16.13 Augmented Dickey-Fuller statistic), Theorem 16.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.11** An economist wants to build an autoregressive model for the number of daily tweets by a prominant politician. For a model with an intercept they obtain $\mathrm{ADF}=-2.0$. They assert "The number of tweets is a unit root process." Is there an error in their reasoning?

**Note (addendum).** Mathematical completion (problem hypotheses): Note that the daily count series takes values in the non-negative integers $Y _ {t} \in \lbrace0, 1, 2, \dots\rbrace$, and assume the reported $\mathrm{ADF} = -2.0$ is computed from the fitted-intercept specification of (16.7) at a conventional significance level (such as $5{\char"25}$).

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1820-1820; manuscript p. 600.

---

### Exercise 16.12

**Depends on:** Definition (16.13 Augmented Dickey-Fuller statistic), Theorem 16.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.12** For each of the following monthly series from `FRED-MD` implement the Dickey-Fuller unit root test. For each, you need to consider the AR order $p$ and the trend specification.

(a) log real personal income: log(*rpi*)
(b) industrial production index: *indpro*
(c) housing starts: *houst*
(d) help-wanted index: *hwi*
(e) civilian labor force: *clf16ov*
(f) initial claims: *claims*
(g) industrial production index (fuels): *ipfuels*

**Note (addendum).** Mathematical completion (problem hypotheses): When comparing candidate autoregressive orders $p \in \lbrace1, \dots, p _ {\max}\rbrace$ via information criteria such as AIC or BIC, restrict all candidate regressions (16.7) to the common effective sample $t = p _ {\max} + 1, \dots, n$ (dropping any missing boundary observations consistently and verifying strict positivity before taking natural logarithms in part (a)), and assume the innovations satisfy the martingale-difference and positive-variance conditions of `Theorem 16.14` under $ℍ _ {0}$.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1822-1830; manuscript p. 600.

---

### Exercise 16.13

**Depends on:** Definition (16.14 local level model and KPSS statistics), Theorem 16.15, Exercise 16.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.13** For each of the series in the previous exercise implement the KPSS test of stationarity. For each, you need consider the lag truncation $M$ and the trend specification.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume each series is evaluated on a contiguous non-missing sample $t = 1, \dots, n$ and that under the null hypothesis of level or trend stationarity its stochastic component satisfies the short-memory and strictly positive long-run variance ($\omega^{2} \gt 0$) conditions required for `Theorem 16.15` with bandwidth $M \to \infty$ and $M/n^{1/2} \to 0$.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1832-1832; manuscript p. 600.

---

### Exercise 16.14

**Depends on:** Definition (16.21 VECM rank likelihood ratio trace statistic), Theorem 16.22, Procedure (16.21 sequential cointegration rank test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.14** For each of the following monthly pairs from `FRED-MD` test the hypothesis of no cointegration using the Johansen trace test. For each, you need to consider the VAR order $p$ and the trend specification.

(a) 3-month treasury interest rate (*tb3ms*) and 10-year treasury interest rate (*gs10*). Note: In the text we implemented the test on the quarterly series, not monthly.
(b) interest rate on AAA bonds (*aaa*) and interest rate on BAA bonds (*baa*).
(c) log(industrial production durable consumer goods) and log(industrial production nondurable consumer goods) (log of *ipdcongd* and *ipncongd*).

**Note (addendum).** Mathematical completion (problem hypotheses): Verify strict positivity of *ipdcongd* and *ipncongd* prior to log transformation in part (c), align candidate levels $\mathop{\mathrm{VAR}}\nolimits(p)$ models ($p \in \lbrace1, \dots, p _ {\max}\rbrace$) on the common effective sample $t = p _ {\max} + 1, \dots, n$ when selecting lag length (noting that a levels $\mathop{\mathrm{VAR}}\nolimits(p)$ corresponds to $p - 1$ lagged differences in the VECM (16.24)), and assume the system innovations form a strictly stationary, ergodic MDS with ${\Sigma \gt 0}$ satisfying `Theorem 16.18` and `Theorem 16.22` (with nonzero level drift $\alpha _ {\perp}^{\prime}a \ne 0$ whenever Trend Model 3 critical values in Table 16.7 are used).

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1834-1838; manuscript p. 600.
