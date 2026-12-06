<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch14.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 22 entries (22 Exercise); 22 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 14.1

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition 14.2, Definition (14.7 ergodicity), Theorem 14.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.1** For a scalar time series $Y_{t}$ define the sample autocovariance and autocorrelation

$$
\begin{aligned}
& \widehat{\gamma}(k)=n^{-1} \sum_{t=k+1}^{n}\left(Y_{t}-\bar{Y}\right)\left(Y_{t-k}-\bar{Y}\right) \\
& \widehat{\rho}(k)=\frac{\widehat{\gamma}(k)}{\widehat{\gamma}(0)}=\frac{\sum_{t=k+1}^{n}\left(Y_{t}-\bar{Y}\right)\left(Y_{t-k}-\bar{Y}\right)}{\sum_{t=1}^{n}\left(Y_{t}-\bar{Y}\right)^{2}} .
\end{aligned}
$$

Assume the series is strictly stationary, ergodic, strictly stationary, and $\mathbb{E}\left[Y_{t}^{2}\right]<\infty$.

Show that $\widehat{\gamma}(k) \underset{p}{\longrightarrow} \gamma(k)$ and $\widehat{\rho}(k) \underset{p}{\longrightarrow} \gamma(k)$ as $n \rightarrow \infty$. (Use the Ergodic Theorem.)

**Note (printed slip).** The exercise asks to show $\widehat{\rho}(k) \xrightarrow{p} \gamma(k)$ as $n \rightarrow \infty$; read $\widehat{\rho}(k) \xrightarrow{p} \rho(k) = \gamma(k)/\gamma(0)$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to strict stationarity (printed twice in the source line), ergodicity, and $\mathbb{E}[Y_t^2] < \infty$, well-posedness of the population autocorrelation $\rho(k) = \gamma(k)/\gamma(0)$ (`Definition (14.4 autocorrelations)`) and division by $\widehat{\gamma}(0)$ w.p.a. 1 requires non-degeneracy $\gamma(0) = \operatorname{var}[Y_t] > 0$ (and, as noted in the slip note, the second target limit is $\rho(k)$ rather than $\gamma(k)$, with sample size $n > k \ge 0$).

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2646-2657; manuscript p. 508.

---

### Exercise 14.2

**Depends on:** Definition (14.9 information set and conditional expectation), Definition 14.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.2** Show that if $\left(e_{t}, \mathscr{F}_{t}\right)$ is a MDS and $X_{t}$ is $\mathscr{F}_{t}$-measurable then $u_{t}=X_{t-1} e_{t}$ is a MDS.

**Note (addendum).** Mathematical completion (problem hypotheses): By `Definition 14.4`, showing $(u_t, \mathscr{F}_t)$ is a martingale difference sequence additionally requires $(\mathscr{F}_t)$ to be a nested filtration ($\mathscr{F}_{t-1} \subseteq \mathscr{F}_t$) and $u_t = X_{t-1}e_t$ to be integrable ($\mathbb{E}|X_{t-1}e_t| < \infty$ for all $t$, satisfied e.g. if $\mathbb{E}[X_{t-1}^2] < \infty$ and $\mathbb{E}[e_t^2] < \infty$, or if $X_{t-1}$ is bounded), since conditional expectation $\mathbb{E}[u_t \mid \mathscr{F}_{t-1}]$ (`Theorem 2.13`) requires $u_t \in L^1(\Omega, \mathcal{F}, \mathbb{P})$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2659-2659; manuscript p. 508.

---

### Exercise 14.3

**Depends on:** Definition (14.9 information set and conditional expectation), Definition 14.4, Definition (14.10 conditional heteroskedasticity and conditional variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.3** Let $\sigma_{t}^{2}=\mathbb{E}\left[e_{t}^{2} \mid \mathscr{F}_{t-1}\right]$. Show that $u_{t}=e_{t}^{2}-\sigma_{t}^{2}$ is a MDS.

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $\sigma_t^2 = \mathbb{E}[e_t^2 \mid \mathscr{F}_{t-1}]$ and integrability $\mathbb{E}|u_t| < \infty$ in `Definition 14.4` require $(\mathscr{F}_t)$ to be a filtration ($\mathscr{F}_{t-1} \subseteq \mathscr{F}_t$) to which $e_t$ is adapted ($e_t$ is $\mathscr{F}_t$-measurable) and finite second moments $\mathbb{E}[e_t^2] < \infty$ for all $t$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2661-2661; manuscript p. 508.

---

### Exercise 14.4

**Depends on:** Definition 14.4, Definition (14.10 conditional heteroskedasticity and conditional variance), Theorem 14.11, Exercise 14.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.4** Continuing the previous exercise, show that if $\mathbb{E}\left[e_{t}^{4}\right]<\infty$ then

$$
n^{-1 / 2} \sum_{t=1}^{n}\left(e_{t}^{2}-\sigma_{t}^{2}\right) \underset{d}{\longrightarrow} \mathrm{~N}\left(0, v^{2}\right) .
$$

Express $v^{2}$ in terms of the moments of $e_{t}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to adaptedness of $e_t$ to $(\mathscr{F}_t)$ and $\mathbb{E}[e_t^4] < \infty$, applying the MDS Central Limit Theorem (`Theorem 14.11`) requires $(e_t)_{t \in \mathbb{Z}}$ to be strictly stationary and ergodic with $\mathscr{F}_t = \sigma(e_s : s \le t)$ (or $(u_t, \mathscr{F}_t)$ jointly strictly stationary and ergodic), since without ergodicity a random scale mixture $e_t = Z\varepsilon_t$ ($\mathbb{E}[Z^4] < \infty$) yields a non-Gaussian limit.

**Note.** Continues Exercise 14.3 (which is UNVERIFIED as an unsolved source exercise); stationarity and ergodicity are needed to apply Theorem 14.11. Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2663-2669; manuscript p. 508.

---

### Exercise 14.5

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.9 information set and conditional expectation), Definition 14.4, Definition (14.22 AR(1) process and autoregressive polynomial), Theorem 14.5, Theorem 14.21

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.5** A stochastic volatility model is

$$
\begin{aligned}
Y_{t} & =\sigma_{t} e_{t} \\
\log \sigma_{t}^{2} & =\omega+\beta \log \sigma_{t-1}^{2}+u_{t}
\end{aligned}
$$

where $e_{t}$ and $u_{t}$ are independent i.i.d. $\mathrm{N}(0,1)$ shocks.

(a) Write down an information set for which $Y_{t}$ is a MDS.
(b) Show that if $|\beta|<1$ then $Y_{t}$ is strictly stationary and ergodic.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret $(e_t)_{t \in \mathbb{Z}}$ and $(u_t)_{t \in \mathbb{Z}}$ as mutually independent doubly-infinite i.i.d. $\mathrm{N}(0, 1)$ sequences indexed by $t \in \mathbb{Z}$, $\sigma_t := \exp(\frac{1}{2}\log \sigma_t^2) > 0$ as the positive square root, and in part (b) take $\log \sigma_t^2$ under $|\beta| < 1$ to denote the unique strictly stationary solution (`Theorem 14.21`) of the log-volatility autoregression on $t \in \mathbb{Z}$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2671-2683; manuscript p. 508.

---

### Exercise 14.6

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition 14.6, Definition (14.20 MA(1) and MA(q) processes)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.6** Verify the formula $\rho(1)=\theta /\left(1+\theta^{2}\right)$ for a MA(1) process.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the $\operatorname{MA}(1)$ innovation $e_t$ is non-degenerate weak white noise (`Definition 14.6`) with $0 < \sigma^2 = \operatorname{var}[e_t] < \infty$ so that $\gamma(0) > 0$ and $\rho(1) = \gamma(1)/\gamma(0)$ is well-defined.

**Note.** Asks for a verification of the MA(1) autocorrelation formula stated in Result (14.20 moments of MA(1) and MA(q) processes). Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2685-2685; manuscript p. 508.

---

### Exercise 14.7

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition 14.6, Definition (14.21 infinite-order moving average process)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.7** Verify the formula $\rho(k)=\left(\sum_{j=0}^{\infty} \theta_{j+k} \theta_{j}\right) /\left(\sum_{j=0}^{q} \theta_{j}^{2}\right)$ for a MA($\infty$) process.

**Note (printed slip).** The denominator prints upper summation limit $q$ in $\sum_{j=0}^{q} \theta_{j}^{2}$ for an $\mathrm{MA}(\infty)$ process; read $\sum_{j=0}^{\infty} \theta_{j}^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y_t = \mu + \sum_{j=0}^\infty \theta_j e_{t-j}$ with weak white noise $e_t \sim \mathrm{WN}(0, \sigma^2)$ satisfying $0 < \sigma^2 < \infty$, square-summability $0 < \sum_{j=0}^\infty \theta_j^2 < \infty$ (with normalization $\theta_0 = 1$), $k \ge 0$, and read the denominator upper summation limit as $\infty$ in place of the printed $q$.

**Note.** Asks for a verification of the MA(infty) autocorrelation formula stated in Result (14.21 moments of infinite-order moving average process). Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2687-2687; manuscript p. 508.

---

### Exercise 14.8

**Depends on:** Definition 14.1, Definition 14.2, Definition (14.23 random walk and explosive AR(1) processes)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.8** Suppose $Y_{t}=Y_{t-1}+e_{t}$ with $e_{t}$ i.i.d. $(0,1)$ and $Y_{0}=0$. Find $\operatorname{var}\left[Y_{t}\right]$. Is $Y_{t}$ stationary?

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2689-2689; manuscript p. 508.

---

### Exercise 14.9

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial), Definition (14.26 impulse response function), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p))

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.9** Take the AR(1) model with no intercept $Y_{t}=\alpha_{1} Y_{t-1}+e_{t}$.

(a) Find the impulse response function $b_{j}=\frac{\partial}{\partial e_{t}} Y_{t+j}$.
(b) Let $\widehat{\alpha}_{1}$ be the least squares estimator of $\alpha_{1}$. Find an estimator of $b_{j}$.
(c) Let $s\left(\widehat{\alpha}_{1}\right)$ be a standard error for $\widehat{\alpha}_{1}$. Use the delta method to find a 95\% asymptotic confidence interval for $b_{j}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $|\alpha_1| < 1$ and that $(Y_t, e_t)$ is the causal strictly stationary ergodic $\operatorname{AR}(1)$ process satisfying the regularity conditions of `Theorem 14.30` and `Theorem 14.33` ($\mathbb{E}[e_t \mid \mathscr{F}_{t-1}] = 0$, $\sigma^2 > 0$, $\mathbb{E}[Y_t^4] < \infty$, $\mathbb{E}[Y_{t-1}^2 e_t^2] > 0$) so $\sqrt{n}(\widehat{\alpha}_1 - \alpha_1)$ is asymptotically normal with consistent standard error $s(\widehat{\alpha}_1)$; in part (c), for horizons $j \ge 2$, non-degeneracy of the first-order delta-method normal approximation (`Theorem 6.8`) additionally requires $\alpha_1 \ne 0$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2691-2695; manuscript p. 508.

---

### Exercise 14.10

**Depends on:** Definition (14.24 AR(2) process and companion VAR(1) form), Definition (14.26 impulse response function), Procedure (14.26 IRF calculation by recursion and companion matrix), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p))

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.10** Take the AR(2) model $Y_{t}=\alpha_{1} Y_{t-1}+\alpha_{2} Y_{t-1}+e_{t}$.

(a) Find expressions for the impulse responses $b_{1}, b_{2}, b_{3}$ and $b_{4}$.
(b) Let $\left(\widehat{\alpha}_{1}, \widehat{\alpha}_{2}\right)$ be the least squares estimator. Find an estimator of $b_{2}$.
(c) Let $\widehat{\boldsymbol{V}}$ be the estimated covariance matrix for the coefficients. Use the delta method to find a $95 \%$ asymptotic confidence interval for $b_{2}$.

**Note (printed slip).** The model equation prints $Y_{t} = \alpha_{1} Y_{t-1} + \alpha_{2} Y_{t-1} + e_{t}$ with lag $t-1$ repeated in the second term; for an AR(2) model read $Y_{t} = \alpha_{1} Y_{t-1} + \alpha_{2} Y_{t-2} + e_{t}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Read the second lag in the model equation as $Y_{t-2}$ ($Y_t = \alpha_1 Y_{t-1} + \alpha_2 Y_{t-2} + e_t$), and for parts (b)–(c) assume causal stationarity (`Theorem 14.22`) together with the regularity conditions of `Theorem 14.30` and `Theorem 14.33` (strict stationarity, ergodicity, $\mathbb{E}[e_t \mid \mathscr{F}_{t-1}] = 0$, $\sigma^2 > 0$, $\mathbb{E}[Y_t^4] < \infty$, and positive-definite score covariance $\Sigma > 0$) so $\sqrt{n}((\widehat{\alpha}_1, \widehat{\alpha}_2)' - (\alpha_1, \alpha_2)')$ is asymptotically normal and $\widehat{\boldsymbol{V}}$ is consistent.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2697-2701; manuscript p. 508.

---

### Exercise 14.11

**Depends on:** Definition 14.7, Definition (14.25 AR(p) process and companion matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.11** Show that the models

$$
\alpha(\mathrm{L}) Y_{t}=\alpha_{0}+e_{t}
$$

and

$$
\begin{aligned}
& \alpha(\mathrm{L}) Y_{t}=\mu+u_{t} \\
& \alpha(\mathrm{~L}) u_{t}=e_{t}
\end{aligned}
$$

are identical. Find an expression for $\mu$ in terms of $\alpha_{0}$ and $\alpha(\mathrm{L})$.

**Note (addendum).** Mathematical completion (problem hypotheses): Note a printed slip in the first line of the second display: writing $\alpha(\mathrm{L})Y_t = \mu + u_t$ together with $\alpha(\mathrm{L})u_t = e_t$ implies $\alpha(\mathrm{L})^2 Y_t = \alpha(1)\mu + e_t$ (an $\operatorname{AR}(2p)$ equation rather than $\alpha(\mathrm{L})Y_t = \alpha_0 + e_t$); to match Section 14.25 equations (14.44)–(14.45), read the first line of the second display as $Y_t = \mu + u_t$ with $\alpha(\mathrm{L})u_t = e_t$, and assume $\alpha(1) = 1 - \alpha_1 - \cdots - \alpha_p \ne 0$ (which holds automatically under causal stationarity `Theorem 14.23`).

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2703-2718; manuscript p. 509.

---

### Exercise 14.12

**Depends on:** Definition 14.7, Definition (14.25 AR(p) process and companion matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.12** Take the model

$$
\begin{aligned}
& \alpha(\mathrm{L}) Y_{t}=u_{t} \\
& \beta(\mathrm{~L}) u_{t}=e_{t}
\end{aligned}
$$

where $\alpha(\mathrm{L})$ and $\beta(\mathrm{L})$ are $p$ and $q$ order lag polynomials. Show that these equations imply that

$$
\gamma(\mathrm{L}) Y_{t}=e_{t}
$$

for some lag polynomial $\gamma(\mathrm{L})$. What is the order of $\gamma(\mathrm{L})$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume leading-lag non-degeneracy $\alpha_p \ne 0$ and $\beta_q \ne 0$ so that $\alpha(\mathrm{L}) = 1 - \sum_{i=1}^p \alpha_i \mathrm{L}^i$ and $\beta(\mathrm{L}) = 1 - \sum_{j=1}^q \beta_j \mathrm{L}^j$ have exact degrees $p \ge 0$ and $q \ge 0$ respectively.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2720-2735; manuscript p. 509.

---

### Exercise 14.13

**Depends on:** Definition (14.4 autocorrelations), Definition 14.6, Definition (14.20 MA(1) and MA(q) processes), Result (14.20 moments of MA(1) and MA(q) processes)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.13** Suppose that $Y_{t}=e_{t}+u_{t}+\theta u_{t-1}$ where $u_{t}$ and $e_{t}$ are mutually independent i.i.d. $(0,1)$ processes.

(a) Show that $Y_{t}$ is a MA(1) process $Y_{t}=\eta_{t}+\psi \eta_{t-1}$ for a white noise error $\eta_{t}$.

(b) Find an expression for $\psi$ in terms of $\theta$.
(c) Suppose $\theta=1$. Find $\psi$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Calculate the autocorrelation function of $Y_{t}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Index $(u_t)_{t \in \mathbb{Z}}$ and $(e_t)_{t \in \mathbb{Z}}$ over $t \in \mathbb{Z}$, and in parts (b) and (c) impose the invertibility condition $|\psi| \le 1$ (`Result (14.29 non-identification of MA and ARMA models)`) so that $\psi$ is uniquely determined rather than determined only up to reciprocal pair $\{\psi, \psi^{-1}\}$.

**Note.** The source hint sits immediately after part (a). Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2737-2739, 2741-2742; manuscript p. 509.

---

### Exercise 14.14

**Depends on:** Definition 14.7, Definition (14.22 AR(1) process and autoregressive polynomial), Definition (14.27 ARMA and ARIMA processes)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.14** Suppose that

$$
\begin{aligned}
& Y_{t}=X_{t}+e_{t} \\
& X_{t}=\alpha X_{t-1}+u_{t}
\end{aligned}
$$

where the errors $e_{t}$ and $u_{t}$ are mutually independent i.i.d. processes. Show that $Y_{t}$ is an ARMA(1,1) process.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $|\alpha| < 1$ (so $X_t$ is the unique causal stationary solution of $X_t = \alpha X_{t-1} + u_t$ on $t \in \mathbb{Z}$, `Theorem 14.21`) and that $(e_t)_{t \in \mathbb{Z}}$ and $(u_t)_{t \in \mathbb{Z}}$ have zero means $\mathbb{E}[e_t] = \mathbb{E}[u_t] = 0$ and finite strictly positive variances $0 < \sigma_e^2 = \operatorname{var}[e_t] < \infty$, $0 < \sigma_u^2 = \operatorname{var}[u_t] < \infty$ (with $\alpha \ne 0$ so the autoregressive order is genuinely $1$).

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2744-2753; manuscript p. 509.

---

### Exercise 14.15

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial), Theorem 14.21, Result (14.22 AR(1) moments and autocorrelations)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.15** A Gaussian AR model is an autoregression with i.i.d. $\mathrm{N}\left(0, \sigma^{2}\right)$ errors. Consider the Gaussian AR(1) model

$$
\begin{aligned}
& Y_{t}=\alpha_{0}+\alpha_{1} Y_{t-1}+e_{t} \\
& e_{t} \sim \mathrm{~N}\left(0, \sigma^{2}\right)
\end{aligned}
$$

with $\left|\alpha_{1}\right|<1$. Show that the marginal distribution of $Y_{t}$ is also normal:

$$
Y_{t} \sim \mathrm{~N}\left(\frac{\alpha_{0}}{1-\alpha_{1}}, \frac{\sigma^{2}}{1-\alpha_{1}^{2}}\right) .
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the MA representation of $Y_{t}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e_t)_{t \in \mathbb{Z}}$ are mutually independent and identically distributed $\mathrm{N}(0, \sigma^2)$ across $t \in \mathbb{Z}$ with $\sigma^2 > 0$, and take $Y_t$ under $|\alpha_1| < 1$ to be the unique causal strictly stationary solution (`Theorem 14.21`) of $Y_t = \alpha_0 + \alpha_1 Y_{t-1} + e_t$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2755-2768; manuscript p. 509.

---

### Exercise 14.16

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial), Definition (14.29 identification from autocorrelation function), Exercise 14.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.16** Assume that $Y_{t}$ is a Gaussian AR(1) as in the previous exercise. Calculate the moments

$$
\begin{aligned}
\mu & =\mathbb{E}\left[Y_{t}\right] \\
\sigma_{Y}^{2} & =\mathbb{E}\left[\left(Y_{t}-\mu\right)^{2}\right] \\
\kappa & =\mathbb{E}\left[\left(Y_{t}-\mu\right)^{4}\right]
\end{aligned}
$$

A colleague suggests estimating the parameters $\left(\alpha_{0}, \alpha_{1}, \sigma^{2}\right)$ of the Gaussian AR(1) model by GMM applied to the corresponding sample moments. He points out that there are three moments and three parameters, so it should be identified. Can you find a flaw in his approach?

**Hint (unverified, from source exercise, not a proof):**
Hint: This is subtle.

**Note.** Continues the Gaussian AR(1) setup of Exercise 14.15 (which is UNVERIFIED as an unsolved source exercise). Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2772-2782; manuscript p. 510.

---

### Exercise 14.17

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Theorem 14.5, Theorem 14.21

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.17** Take the nonlinear process

$$
Y_{t}=Y_{t-1}^{\alpha} u_{t}^{1-\alpha}
$$

where $u_{t}$ is i.i.d. with strictly positive support.

(a) Find the condition under which $Y_{t}$ is strictly stationary and ergodic.
(b) Find an explicit expression for $Y_{t}$ as a function of $\left(u_{t}, u_{t-1}, \ldots\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(u_t)_{t \in \mathbb{Z}}$ is i.i.d. on $t \in \mathbb{Z}$ with $\mathbb{P}(u_t > 0) = 1$ and finite logarithmic first moment $\mathbb{E}|\log u_t| < \infty$ (so `Theorem 14.21` applies after taking logarithms on $Y_t > 0$), and restrict attention to strictly positive processes $Y_t > 0$ (with non-degenerate $u_t$, $\mathbb{P}(u_t = c) < 1$ for all $c > 0$, to exclude trivial constant solutions).

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2786-2795; manuscript p. 510.

---

### Exercise 14.18

**Depends on:** Definition (14.3 differences and growth rates), Procedure (14.26 IRF calculation by recursion and companion matrix), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p)), Definition (14.35 HAC and Newey-West covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.18** Take the quarterly series *pnfix* (nonresidential real private fixed investment) from `FRED-QD`.

(a) Transform the series into quarterly growth rates.
(b) Estimate an AR(4) model. Report using heteroskedastic-consistent standard errors.
(c) Repeat using the Newey-West standard errors, using $M=5$.
(d) Comment on the magnitude and interpretation of the coefficients.
(e) Calculate (numerically) the impulse responses for $j=1, \ldots, 10$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2797-2803; manuscript p. 510.

---

### Exercise 14.19

**Depends on:** Definition (14.3 differences and growth rates), Definition (14.23 random walk and explosive AR(1) processes), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p)), Procedure (14.36 test for no serial correlation)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.19** Take the quarterly series *oilpricex* (real price of crude oil) from `FRED-QD`.

(a) Transform the series by taking first differences.
(b) Estimate an AR(4) model. Report using heteroskedastic-consistent standard errors.
(c) Test the hypothesis that the real oil prices is a random walk by testing that the four AR coefficients jointly equal zero.
(d) Interpret the coefficient estimates and test result.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (c), testing $\alpha_1 = \alpha_2 = \alpha_3 = \alpha_4 = 0$ in the $\operatorname{AR}(4)$ model with intercept for $\Delta \mathit{oilpricex}_t$ tests the uncorrelated-increment / martingale-difference implication of a random walk (possibly with drift $\alpha_0$), under the regularity conditions of `Theorem 14.30` and `Theorem 14.33` applied to the first-differenced series.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2805-2810; manuscript p. 510.

---

### Exercise 14.20

**Depends on:** Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p)), Definition (14.38 AIC for autoregressive order selection)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.20** Take the monthly series *unrate* (unemployment rate) from `FRED-MD`.

(a) Estimate AR(1) through AR(8) models, using the sample starting in 1960m1 so that all models use the same observations.
(b) Compute the AIC for each AR model and report.
(c) Which AR model has the lowest AIC?
(d) Report the coefficient estimates and standard errors for the selected model.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2812-2817; manuscript p. 510.

---

### Exercise 14.21

**Depends on:** Definition (14.34 covariance matrix estimators for AR(p)), Definition (14.35 HAC and Newey-West covariance matrix estimators), Definition (14.41 static distributed lag and AR-DL models), Definition (14.44 Granger causality), Procedure (14.44 Wald or F test for Granger causality)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.21** Take the quarterly series *unrate* (unemployment rate) and *claimsx* (initial claims) from `FRED-QD`. "Initial claims" are the number of individuals who file for unemployment insurance.

(a) Estimate a distributed lag regression of the unemployment rate on initial claims. Use lags 1 through 4. Which standard error method is appropriate?
(b) Estimate an autoregressive distributed lag regression of the unemployment rate on initial claims. Use lags 1 through 4 for both variables.
(c) Test the hypothesis that initial claims does not Granger cause the unemployment rate.
(d) Interpret your results.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2819-2824; manuscript p. 511.

---

### Exercise 14.22

**Depends on:** Definition (14.3 differences and growth rates), Definition (14.34 covariance matrix estimators for AR(p)), Definition (14.35 HAC and Newey-West covariance matrix estimators), Definition (14.41 static distributed lag and AR-DL models), Definition (14.44 Granger causality), Procedure (14.44 Wald or F test for Granger causality)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.22** Take the quarterly series *gdpc1* (real GDP) and *houst* (housing starts) from `FRED-QD`. "Housing starts" are the number of new houses on which construction is started.

(a) Transform the real GDP series into its one quarter growth rate.
(b) Estimate a distributed lag regression of GDP growth on housing starts. Use lags 1 through 4. Which standard error method is appropriate?
(c) Estimate an autoregressive distributed lag regression of GDP growth on housing starts. Use lags 1 through 2 for GDP growth and 1 through 4 for housing starts.
(d) Test the hypothesis that housing starts does not Granger cause GDP growth.
(e) Interpret your results.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2826-2832; manuscript p. 511.
