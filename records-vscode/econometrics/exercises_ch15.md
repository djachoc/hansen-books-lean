<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch15.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 20 entries (20 Exercise); 20 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 15.1

**Depends on:** Definition (15.6 first-order vector autoregression), Theorem 15.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.1** Take the VAR(1) model $Y_{t}=\boldsymbol{A} Y_{t-1}+e_{t}$. Assume $e_{t}$ is i.i.d. For each specified matrix $\boldsymbol{A}$ below, check if $Y_{t}$ is strictly stationary. Use mathematical software to compute eigenvalues if needed.

(a) $\boldsymbol{A}=\left[\begin{array}{ll}0.7 & 0.2 \\ 0.2 & 0.7\end{array}\right]$
(b) $\boldsymbol{A}=\left[\begin{array}{ll}0.8 & 0.4 \\ 0.4 & 0.8\end{array}\right]$
(c) $\boldsymbol{A}=\left[\begin{array}{cc}0.8 & 0.4 \\ -0.4 & 0.8\end{array}\right]$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}\|e_t\| < \infty$ so `Theorem 15.6` applies, and assume non-degeneracy $\Sigma = \operatorname{var}[e_t] > 0$ with causal stationarity (adaptability of $Y_t$ to $\sigma(e_t, e_{t-1}, \dots)$): without $\Sigma > 0$, $e_t \equiv 0$ a.s. admits the trivial stationary solution $Y_t \equiv 0$ for every $\boldsymbol{A}$, and if $\boldsymbol{A}$ has eigenvalues strictly outside the unit circle but none on the unit circle ($|\lambda_i(\boldsymbol{A})| \ne 1$), a non-causal future-dependent stationary solution exists even though no causal stationary solution exists.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1287-1291; manuscript p. 545.

---

### Exercise 15.2

**Depends on:** Definition (15.7 p-th order vector autoregression and characteristic roots), Theorem 15.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.2** Take the VAR(2) model $Y_{t}=\boldsymbol{A}_{1} Y_{t-1}+\boldsymbol{A}_{2} Y_{t-2}+e_{t}$ with $\boldsymbol{A}_{1}=\left[\begin{array}{ll}0.3 & 0.2 \\ 0.2 & 0.3\end{array}\right]$ and $\boldsymbol{A}_{2}=\left[\begin{array}{cc}0.4 & -0.1 \\ -0.1 & 0.4\end{array}\right]$. Assume $e_{t}$ is i.i.d. Is $Y_{t}$ strictly stationary? Use mathematical software if needed.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}\|e_t\| < \infty$ and $\Sigma = \operatorname{var}[e_t] > 0$, and interpret stationarity as existence of a causal strictly stationary solution adapted to $\sigma(e_t, e_{t-1}, \dots)$ so the root condition of `Theorem 15.7` applies without degenerate ($e_t \equiv 0$) or anticipative two-sided solutions.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1293-1293; manuscript p. 545.

---

### Exercise 15.3

**Depends on:** Definition (15.6 first-order vector autoregression), Definition (15.7 p-th order vector autoregression and characteristic roots)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.3** Suppose $Y_{t}=\boldsymbol{A} Y_{t-1}+u_{t}$ and $u_{t}=\boldsymbol{B} u_{t-1}+e_{t}$. Show that $Y_{t}$ is a VAR(2) and derive the coefficient matrices and equation error.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y_t, u_t, e_t \in \mathbb{R}^m$ and $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{m \times m}$ are conformable for all $t \in \mathbb{Z}$, and assume $(e_t)_{t \in \mathbb{Z}}$ is $m$-dimensional white noise (`Definition 15.1`, or strictly stationary and ergodic white noise as in `Definition (15.7 p-th order vector autoregression and characteristic roots)`).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1295-1295; manuscript p. 545.

---

### Exercise 15.4

**Depends on:** Definition (15.7 p-th order vector autoregression and characteristic roots)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.4** Suppose $Y_{i t}, i=1, \ldots, m$, are independent AR(p) processes. Derive the form of their joint VAR representation.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume each scalar process $(Y_{it})_{t \in \mathbb{Z}}$ ($i = 1, \dots, m$) satisfies an $\operatorname{AR}(p)$ equation with white-noise error $e_{it}$ (`Definition 14.6`: $\mathbb{E}[e_{it}] = 0$, $\operatorname{var}[e_{it}] = \sigma_i^2 < \infty$, $\operatorname{cov}(e_{it}, e_{i,t-\ell}) = 0$ for $\ell \ne 0$) and that the entire processes $\{(Y_{it}, e_{it})_{t \in \mathbb{Z}}\}_{i=1}^m$ are mutually independent across $i = 1, \dots, m$ so the stacked error $e_t = (e_{1t}, \dots, e_{mt})^{\prime}$ satisfies `Definition 15.1`.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1297-1297; manuscript p. 545.

---

### Exercise 15.5

**Depends on:** Theorem 15.2, Theorem 15.5, Definition (15.6 first-order vector autoregression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.5** In the VAR(1) model $Y_{t}=\boldsymbol{A}_{1} Y_{t-1}+e_{t}$ find an explicit expression for the $h$-step moving average matrix $\Theta_{h}$ from (15.3).

**Referenced equations:**

$$
Y_{t}=\mu+\sum_{\ell=0}^{\infty} \Theta_{\ell} e_{t-\ell} \tag{15.3}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e_t)_{t \in \mathbb{Z}}$ is multivariate white noise (`Definition 15.1`) with nonsingular covariance $\Sigma = \mathbb{E}[e_t e_t^{\prime}] > 0$ and that all eigenvalues of $\boldsymbol{A}_1$ satisfy $|\lambda_i(\boldsymbol{A}_1)| < 1$ (`Theorem 15.6`), ensuring that $Y_t$ is covariance stationary and purely non-deterministic with unique Wold representation (15.3) driven by $e_t$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1299-1299; manuscript p. 545.

---

### Exercise 15.6

**Depends on:** Theorem 15.2, Theorem 15.5, Definition (15.7 p-th order vector autoregression and characteristic roots)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.6** In the VAR(2) model $Y_{t}=\boldsymbol{A}_{1} Y_{t-1}+\boldsymbol{A}_{2} Y_{t-2}+e_{t}$ find explicit expressions for the moving average matrix $\Theta_{h}$ from (15.3) for $h=1, \ldots 4$.

**Referenced equations:**

$$
Y_{t}=\mu+\sum_{\ell=0}^{\infty} \Theta_{\ell} e_{t-\ell} \tag{15.3}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e_t)_{t \in \mathbb{Z}}$ is multivariate white noise (`Definition 15.1`) with $\Sigma = \mathbb{E}[e_t e_t^{\prime}] > 0$ and that all roots $r \in \mathbb{C}$ of $\det(\boldsymbol{I}_m - \boldsymbol{A}_1 z - \boldsymbol{A}_2 z^2) = 0$ satisfy $|r| > 1$ (`Theorem 15.7`), ensuring that $Y_t$ admits the convergent Wold representation (15.3) with innovation $e_t$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1301-1301; manuscript p. 546.

---

### Exercise 15.7

**Depends on:** Definition (15.5 impulse response function), Result (15.5 impulse response equals Wold coefficient), Definition (15.6 first-order vector autoregression), Definition (15.7 p-th order vector autoregression and characteristic roots)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.7** Derive a VAR(1) representation of a VAR(p) process analogously to equation (14.33) for autoregressions. Use this to derive an explicit formula for the $h$-step impulse response IRF(h) analogously to (14.42).

**Referenced equations:**

$$
\widetilde{Y}_{t}=\boldsymbol{A} \widetilde{Y}_{t-1}+\widetilde{e}_{t} \tag{14.33}
$$

$$
b_{j}=\frac{\partial}{\partial e_{t}} Y_{t+j}=S^{\prime} \boldsymbol{A}^{j} S . \tag{14.42}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume zero intercept $a_0 = 0$ (matching (14.33)), multivariate white-noise innovations $e_t$ (`Definition 15.1`) with $\Sigma = \mathbb{E}[e_t e_t^{\prime}] > 0$, and causal stability $|r| > 1$ for all roots of $\det\boldsymbol{A}(z) = 0$ (`Theorem 15.7`) so `Result (15.5 impulse response equals Wold coefficient)` identifies $\operatorname{IRF}(h) = \Theta_h$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1303-1303; manuscript p. 546.

---

### Exercise 15.8

**Depends on:** Definition (15.2 vector autoregressive model), Definition (15.7 p-th order vector autoregression and characteristic roots)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.8** Let $Y_{t}=\left(Y_{1 t}, Y_{2 t}\right)^{\prime}$ be $2 \times 1$ and consider a VAR(2) model. Suppose $Y_{2 t}$ does not Granger-cause $Y_{1 t}$. What are the implications for the VAR coefficient matrices $\boldsymbol{A}_{1}$ and $\boldsymbol{A}_{2}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_t)_{t \in \mathbb{Z}}$ is a causal stationary $\operatorname{VAR}(2)$ (`Theorem 15.7`: all roots of $\det(\boldsymbol{I}_2 - \boldsymbol{A}_1 z - \boldsymbol{A}_2 z^2) = 0$ satisfy $|r| > 1$) with innovations $e_t$ satisfying $\mathbb{E}[e_t \mid \mathscr{F}_{t-1}] = 0$ for $\mathscr{F}_{t-1} = \sigma(Y_{t-1}, Y_{t-2}, \dots)$ (matching conditional-mean Granger non-causality in `Definition (14.44 Granger causality)`, or white noise for linear-projection Granger non-causality) and nonsingular covariance $0 < \Sigma = \mathbb{E}[e_t e_t^{\prime}] < \infty$ so $\boldsymbol{A}_1$ and $\boldsymbol{A}_2$ are uniquely identified (`Theorem 15.8`).

**Note.** Uses the definition of Granger non-causality from Section 14.42. Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1305-1305; manuscript p. 546.

---

### Exercise 15.9

**Depends on:** Definition (15.2 vector autoregressive model), Definition (15.7 p-th order vector autoregression and characteristic roots), Exercise 15.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.9** Continuting the previous exercise, suppose that both $Y_{2 t}$ does not Granger-cause $Y_{1 t}$, and $Y_{1 t}$ does not Granger-cause $Y_{2 t}$. What are the implications for the VAR coefficient matrices $\boldsymbol{A}_{1}$ and $\boldsymbol{A}_{2}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Maintain the causal stationarity ($|r| > 1$), martingale-difference (or white-noise) innovation, and positive-definite innovation covariance ($0 < \Sigma < \infty$) assumptions stated for `Exercise 15.8` so the $\operatorname{VAR}(2)$ matrices $\boldsymbol{A}_1$ and $\boldsymbol{A}_2$ are uniquely identified.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1307-1307; manuscript p. 546.

---

### Exercise 15.10

**Depends on:** Definition (15.8 VAR multivariate regression notation), Definition (15.9 VAR least squares estimator), Definition (15.12 Akaike information criterion for VAR lag selection)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.10** Suppose that you have 20 years of monthly observations on $m=8$ variables. Your advisor recommends $p=12$ lags to account for annual patterns. How many coefficients per equation will you be estimating? How many observations do you have? In this context does it make sense to you to estimate a VAR(12) with all eight variables?

**Note (addendum).** Mathematical completion (problem hypotheses): Include an intercept in each equation as in `Definition (15.8 VAR multivariate regression notation)`, and distinguish between the total raw sample of $20 \times 12 = 240$ monthly observations and the effective estimation sample $n = 240 - p = 228$ remaining after conditioning on $p = 12$ initial lags.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1309-1309; manuscript p. 546.

---

### Exercise 15.11

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.20 orthogonalized impulse response estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.11** Let $\widehat{e}_{t}$ be the least squares residuals from an estimated VAR, $\widehat{\Sigma}$ be the residual covariance matrix, and $\widehat{\boldsymbol{B}}=\operatorname{chol}(\widehat{\Sigma})$. Show that $\widehat{\boldsymbol{B}}$ can be calculated by recursive least squares using the residuals.

**Referenced equations:**

$$
\widehat{\Sigma}=\frac{1}{n} \sum_{t=1}^{n} \widehat{e}_{t} \widehat{e}_{t}^{\prime} . \tag{15.8}
$$

$$
\boldsymbol{B}=\operatorname{chol}(\Sigma) . \tag{15.16}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\widehat{\Sigma} = \frac{1}{n}\sum_{t=1}^n \widehat{e}_t \widehat{e}_t^{\prime} > 0$ is strictly positive definite (requiring $n \ge m(p + 1) + 1$ and linearly independent residual components) so $\widehat{\boldsymbol{B}} = \operatorname{chol}(\widehat{\Sigma})$ is uniquely defined with strictly positive diagonal entries (`Definition (A.16 Cholesky decomposition)`), and evaluate residual variances in the recursive regressions with the $1/n$ divisor matching (15.8).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1311-1311; manuscript p. 546.

---

### Exercise 15.12

**Depends on:** Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.12** Cholesky factorization

(a) Derive the Cholesky decomposition of the covariance matrix $\left[\begin{array}{cc}\sigma_{1}^{2} & \rho \sigma_{1} \sigma_{2} \\ \rho \sigma_{1} \sigma_{2} & \sigma_{1}^{2}\end{array}\right]$.
(b) Write the answer for the correlation matrix (the special case $\sigma_{1}^{2}=1$ and $\sigma_{2}^{2}=1$ ).
(c) Find an upper triangular decomposition for the correlation matrix. That is, an upper-triangular matrix $R$ which satisfies $R R^{\prime}=\left[\begin{array}{cc}1 & \rho \\ \rho & 1\end{array}\right]$.
(d) Suppose $\Theta_{h}=\left[\begin{array}{ll}1 & 0 \\ 1 & 1\end{array}\right], \sigma_{1}^{2}=1$, and $\sigma_{2}^{2}=1$, and $\rho=0.8$. Find the orthogonalized impulse response OIRF(h) using the Cholesky decomposition.
(e) Suppose that the ordering of the variables is reversed. This is equivalent to using the upper triangular decomposition from part (c). Calculate the orthogonalized impulse response OIRF(h).
(f) Compare the two orthogonalized impulse responses.

**Referenced equations:**

$$
\boldsymbol{B}=\operatorname{chol}(\Sigma) . \tag{15.16}
$$

**Note (printed slip).** In part (a), the $(2, 2)$ entry of the covariance matrix prints $\sigma_1^2$; read $\sigma_2^2$ (consistent with the off-diagonal covariance $\rho \sigma_1 \sigma_2$ and with part (b), which specializes to $\sigma_1^2 = 1$ and $\sigma_2^2 = 1$).

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (a)-(c), assume $\sigma_1 > 0$, $\sigma_2 > 0$, and $|\rho| < 1$ so the covariance and correlation matrices are strictly positive definite (`Definition (A.16 Cholesky decomposition)`), and require nonnegative (hence strictly positive) diagonal entries on the upper-triangular matrix $R$ in part (c) so $R$ is uniquely determined without column sign ambiguity.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1313-1320; manuscript p. 546.

---

### Exercise 15.13

**Depends on:** Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Example (15.23 monetary policy and aggregate supply shock identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.13** You read an empirical paper which estimates a VAR in a listed set of variables and displays estimated orthogonalized impulse response functions. No comment is made in the paper about the ordering or the identification of the system, and you have no reason to believe that the order used is "standard" in the literature. How should you interpret the estimated impulse response functions?

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1322-1322; manuscript p. 546.

---

### Exercise 15.14

**Depends on:** Definition (15.5 cumulative and long-run impulse response), Example (Section 15.13 Illustration), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Definition (15.20 orthogonalized impulse response estimator), Example (Section 15.21 Illustration), Example (15.23 monetary policy and aggregate supply shock identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.14** Take the quarterly series *gdpc1* (real GDP), *gdpctpi* (GDP price deflator), and *fedfunds* (Fed funds interest rate) from `FRED-QD`. Transform the first two into growth rates as in Section 15.13. Estimate the same three-variable VAR(6) using the same ordering. The identification strategy discussed in Section 15.23 specifies the supply shock as the orthogonalized shock to the GDP equation. Calculate the impulse response function of GDP, the price level, and the Fed funds rate with respect to this supply shock. For the first two this will require calculating the cumulative impulse response function. (Explain why.) Comment on the estimated functions.

**Note (addendum).** Mathematical completion (problem hypotheses): When cumulating the orthogonalized impulse responses of the growth rates $100\Delta\log(\mathit{gdpc1}_t)$ and $100\Delta\log(\mathit{gdpctpi}_t)$ with respect to the first (supply) shock to obtain the responses of $100\log(\mathit{gdpc1}_{t+h})$ and $100\log(\mathit{gdpctpi}_{t+h})$, include the $\ell = 0$ contemporaneous impact term $\widehat{\operatorname{OIRF}}(0) = \widehat{\boldsymbol{B}}$ in the cumulative sum $\sum_{\ell=0}^h \widehat{\operatorname{OIRF}}(\ell)$ (`Definition (15.5 cumulative and long-run impulse response)` printed-slip note).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1324-1324; manuscript p. 546.

---

### Exercise 15.15

**Depends on:** Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Definition (15.20 orthogonalized impulse response estimator), Example (Section 15.24 Oil Price Shocks)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.15** Take the `Kilian2009` dataset which has the variables *oil* (oil production), *output* (global economic activity), and *price* (price of crude oil). Estimate an orthogonalized VAR(4) using the same ordering as in Kilian (2009) as described in Section 15.24. (As described in that section, multiply "oil" by -1 so that all shocks increase prices.) Estimate the impulse response of output with respect to the three shocks. Comment on the estimated functions.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1326-1326; manuscript p. 547.

**Note (references).** (1) Kilian, Lutz (2009): “Not all oil price shocks are alike: Disentangling demand and supply shocks in the crude oil market,” *American Economic Review*, 99, 1053-1069. · [DOI 10.1257/aer.99.3.1053](https://doi.org/10.1257/aer.99.3.1053)

---

### Exercise 15.16

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Definition (15.20 orthogonalized impulse response estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.16** Take the monthly series *permit* (building permits), *houst* (housing starts), and *realln* (real estate loans) from FRED-MD. The listed ordering is motivated by transaction timing. A developer is required to obtain a building permit before they start building a house (the latter is known as a "housing start"). A real estate loan is obtained when the house is purchased.

(a) Transform *realln* into growth rates (first difference of logs).
(b) Select an appropriate lag order for the three-variable system by comparing the AIC of VARs of order 1 through 8.
(c) Estimate the VAR model and plot the impulse response functions of housing starts with respect to the three shocks.
(d) Interpret your findings.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), assume $\mathit{realln}_t > 0$ for all $t$, and in part (b) compute $\operatorname{AIC}(p)$ for all $p \in \{1, \dots, 8\}$ over the identical effective sample conditioning on the maximum lag $\bar{p} = 8$ with $\widehat{\Sigma}(p) > 0$ (`Definition (15.12 Akaike information criterion for VAR lag selection)`).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1328-1333; manuscript p. 547.

---

### Exercise 15.17

**Depends on:** Example (15.23 monetary policy and aggregate supply shock identification), Definition (15.25 structural VAR with short-run restrictions and structural IRF), Procedure (15.26 sequential IV check for SVAR identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.17** Take the quarterly series *gpdic1* (Real Gross Private Domestic Investment), *gdpctpi* (GDP price deflator), *gdpc1* (real GDP), and *fedfunds* (Fed funds interest rate) from `FRED-QD`. Transform the first three into logs, e.g. *gdp* $=100 \log ($*gdpc1*$)$. Consider a structural VAR based on short-run restrictions. Use a structure of the form $\boldsymbol{A} e_{t}=\varepsilon_{t}$. Impose the restrictions that the first three variables do not react to the fed funds rate, that investment does not respond to prices, and that prices do not respond to investment. Finally, impose that investment is short-run unit elastic with respect to GDP (in the equation for investment, the $\boldsymbol{A}$ coefficient on GDP is -1).

(a) Write down the matrix $\boldsymbol{A}$ similar to (15.22), imposing the identifying constraints as defined above.
(b) Is the model identified? Is there a condition for identification? Explain.
(c) In this model are output and price simultaneous, or recursive as in the example described in Section 15.23?
(d) Estimate the structural VAR using 6 lags or a different number of your choosing (justify your choice) and include an exogenous time trend. Report your estimates of the $\boldsymbol{A}$ matrix. Can you interpret the coefficients?
(e) Estimate and report the following three impulse response functions:
    1. The effect of the fed funds rate on GDP.
    2. The effect of the GDP shock on GDP.
    3. The effect of the GDP shock on prices.

**Referenced equations:**

$$
\boldsymbol{A} e_{t}=\varepsilon_{t} \tag{15.17}
$$

$$
\boldsymbol{A} e_{t}=\boldsymbol{B} \varepsilon_{t} \tag{15.21}
$$

$$
\boldsymbol{A}=\left[\begin{array}{ccc}
1 & a_{12} & a_{13} \\
a_{21} & 1 & a_{23} \\
a_{31} & a_{32} & 1
\end{array}\right], \quad \boldsymbol{B}=\left[\begin{array}{lll}
b_{11} & b_{12} & b_{13} \\
b_{21} & b_{22} & b_{23} \\
b_{31} & b_{32} & b_{33}
\end{array}\right] . \tag{15.22}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the reduced-form error covariance satisfies $\Sigma = \mathbb{E}[e_t e_t^{\prime}] > 0$, the structural shocks $\varepsilon_t$ in $\boldsymbol{A}e_t = \varepsilon_t$ are mutually uncorrelated with strictly positive variances $\Sigma_{\varepsilon} = \operatorname{diag}(\sigma_1^2, \sigma_2^2, \sigma_3^2, \sigma_4^2) > 0$ (following `Procedure (15.26 sequential IV check for SVAR identification)` where diagonal scale is absorbed into $\Sigma_{\varepsilon}$), and $\det\boldsymbol{A} \ne 0$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1335-1344; manuscript p. 547.

---

### Exercise 15.18

**Depends on:** Example (Section 15.24 Oil Price Shocks), Definition (15.25 structural VAR with short-run restrictions and structural IRF), Procedure (15.26 sequential IV check for SVAR identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.18** Take the `Kilian2009` dataset which has the variables *oil* (oil production), *output* (global economic activity), and *price* (price of crude oil). Consider a structural VAR based on short-run restrictions. Use a structure of the form $\boldsymbol{A} e_{t}=\varepsilon_{t}$. Impose the restrictions that oil production does not respond to output or oil prices, and that output does not respond to oil production. The last restriction can be motivated by the observation that supply disruptions take more than a month to reach the retail market so the effect on economic activity is similarly delayed by one month.

(a) Write down the matrix $\boldsymbol{A}$ similar to (15.22) imposing the identifying constraints as defined above.
(b) Is the model identified? Is there a condition for identification? Explain.
(c) Estimate the structural VAR using 4 lags or a different number of your choosing (justify your choice). (As described in that section, multiply "oil" by -1 so that all shocks increase prices.) Report your estimates of the $\boldsymbol{A}$ matrix. Can you interpret the coefficients?
(d) Estimate the impulse response of oil price with respect to the three shocks. Comment on the estimated functions.

**Referenced equations:**

$$
\boldsymbol{A} e_{t}=\varepsilon_{t} \tag{15.17}
$$

$$
\boldsymbol{A} e_{t}=\boldsymbol{B} \varepsilon_{t} \tag{15.21}
$$

$$
\boldsymbol{A}=\left[\begin{array}{ccc}
1 & a_{12} & a_{13} \\
a_{21} & 1 & a_{23} \\
a_{31} & a_{32} & 1
\end{array}\right], \quad \boldsymbol{B}=\left[\begin{array}{lll}
b_{11} & b_{12} & b_{13} \\
b_{21} & b_{22} & b_{23} \\
b_{31} & b_{32} & b_{33}
\end{array}\right] . \tag{15.22}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Sigma = \mathbb{E}[e_t e_t^{\prime}] > 0$, mutually uncorrelated structural shocks $\varepsilon_t$ in $\boldsymbol{A}e_t = \varepsilon_t$ with diagonal positive definite covariance $\Sigma_{\varepsilon} = \operatorname{diag}(\sigma_1^2, \sigma_2^2, \sigma_3^2) > 0$ (`Procedure (15.26 sequential IV check for SVAR identification)`), and $\det\boldsymbol{A} \ne 0$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1346-1351; manuscript p. 547-548.

---

### Exercise 15.19

**Depends on:** Definition (15.5 cumulative and long-run impulse response), Definition (15.27 structural VAR with long-run restrictions)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.19** Take the quarterly series *gdpc1* (real GDP), *m1realx* (real M1 money stock), and *cpiaucsl* (CPI) from `FRED-QD`. Create nominal M1 (multiply *m1realx* times *cpiaucsl*), and transform real GDP and nominal M1 to growth rates. The hypothesis of monetary neutrality is that the nominal money supply has no effect on real outcomes such as GDP. Strict monetary neutrality states that there is no short or long-term effect. Long-run neutrality states that there is no long-term effect.

(a) To test strict neutrality use a Granger-causality test. Regress GDP growth on four lags of GDP growth and four lags of money growth. Test the hypothesis that the four money lags jointly have zero coeffficients. Use robust standard errors. Interpret the results.
(b) To test long-run neutrality test if the sum of the four coefficients on money growth equals zero. Interpret the results.
(c) Estimate a structural VAR in real GDP growth and nominal money growth imposing the long-run neutrality of money. Explain your method.
(d) Report estimates of the impulse responses of the levels of GDP and nominal money to the two shocks. Interpret the results.

**Referenced equations:**

$$
\boldsymbol{C}=\left[\begin{array}{cc}
c_{11} & 0 \\
c_{21} & c_{22}
\end{array}\right] . \tag{15.24}
$$

$$
\boldsymbol{C} \boldsymbol{C}^{\prime}=\boldsymbol{A}(1)^{-1} \boldsymbol{B} \boldsymbol{B}^{\prime} \boldsymbol{A}(1)^{-1 \prime}=\boldsymbol{A}(1)^{-1} \Sigma \boldsymbol{A}(1)^{-1 \prime} . \tag{15.25}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (c)-(d), assume the bivariate growth-rate $\operatorname{VAR}(p)$ is causal and covariance stationary with $\Sigma > 0$ and $\det\boldsymbol{A}(1) \ne 0$, order real GDP growth first and nominal money growth second to match the lower-triangular long-run neutrality matrix $\boldsymbol{C}$ in (15.24) with positive diagonal normalization $c_{11} > 0, c_{22} > 0$ (`Definition (15.27 structural VAR with long-run restrictions)`), and include the $\ell = 0$ impact term when cumulating growth-rate responses into log-level responses in part (d).

**Note.** Part (a) also uses the Granger non-causality test from Section 14.42. Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1353-1358; manuscript p. 548.

---

### Exercise 15.20

**Depends on:** Definition (15.5 cumulative and long-run impulse response), Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.27 structural VAR with long-run restrictions)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.20** Shapiro and Watson (1988) estimated a structural VAR imposing long-run constraints. Replicate a simplified version of their model. Take the quarterly series *hoanbs* (hours worked, nonfarm business sector), *gdpc1* (real GDP), and *gdpctpi* (GDP deflator) from `FRED-QD`. Transform the first two to growth rates and for the third (GDP deflator) take the second difference of the logarithm (differenced inflation). Shapiro and Watson estimated a structural model imposing the constraints that labor supply hours are long-run unaffected by output and inflation and GDP is long-run unaffected by demand shocks. This implies a recursive ordering in the variables for a long-run restriction.

(a) Write down the matrix $\boldsymbol{C}$ as in (15.24) imposing the identifying constraints as defined above.
(b) Is the model identified?
(c) Use the AIC to select the number of lags for a VAR.
(d) Estimate the structural VAR. Report the estimated $\boldsymbol{C}$ matrix. Can you interpret the coefficients?
(e) Estimate the structural impulse responses of the level of GDP with respect to the three shocks. Interpret the results.

**Referenced equations:**

$$
\boldsymbol{C}=\left[\begin{array}{cc}
c_{11} & 0 \\
c_{21} & c_{22}
\end{array}\right] . \tag{15.24}
$$

$$
\boldsymbol{C} \boldsymbol{C}^{\prime}=\boldsymbol{A}(1)^{-1} \boldsymbol{B} \boldsymbol{B}^{\prime} \boldsymbol{A}(1)^{-1 \prime}=\boldsymbol{A}(1)^{-1} \Sigma \boldsymbol{A}(1)^{-1 \prime} . \tag{15.25}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the three-variable transformed $\operatorname{VAR}(p)$ is causal and covariance stationary with $\Sigma > 0$ and $\det\boldsymbol{A}(1) \ne 0$, evaluate $\operatorname{AIC}(p)$ in part (c) on a common post-maximum-lag sample, impose positive diagonal sign normalizations $c_{11}, c_{22}, c_{33} > 0$ on the $3 \times 3$ lower-triangular long-run matrix $\boldsymbol{C}$ (`Definition (15.27 structural VAR with long-run restrictions)`), and include the $\ell = 0$ impact term when cumulating GDP growth responses into log-level GDP responses in part (e).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1360-1366; manuscript p. 548.

**Note (references).** (1) Shapiro, Matthew D. and Mark W. Watson (1988): “Sources of business cycle fluctuations,” in Stanley Fischer (editor) *NBER Macroeconomics Annual*, 111-148, MIT Press. · [DOI 10.1086/654078](https://doi.org/10.1086/654078)
