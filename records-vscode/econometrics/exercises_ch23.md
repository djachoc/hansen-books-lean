<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch23.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 10 entries (10 Exercise); 10 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 23.1

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.1** Take the model $Y=\exp (\theta)+e$ with $\mathbb{E}[e]=0$.

(a) Is the CEF linear or nonlinear in $\theta$ ? Is this a nonlinear regression model?
(b) Is there a way to estimate the model using linear methods? If so, explain how to obtain an estimator $\widehat{\theta}$ for $\theta$.
(c) Is your answer in part (b) the same as the NLLS estimator, or different?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i})_{i=1}^{n}$ is an i.i.d. sample with $\mathbb{E}[Y^{2}] < \infty$ and $\theta \in \Theta \subseteq \mathbb{R}$; because $\exp(\theta) > 0$ for all $\theta \in \mathbb{R}$, finite-sample attainment of an unconstrained parameter estimate on $\Theta = \mathbb{R}$ in parts (b)–(c) requires restricting to sample realizations on which the unrestricted mean target is strictly positive (an event whose probability approaches $1$ as $n \to \infty$ since $\mathbb{E}[Y] = \exp(\theta_{0}) > 0$), or taking $\Theta = [\underline{\theta}, \overline{\theta}]$ compact with $\theta_{0} \in \Theta$.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 528-532; manuscript p. 787.

---

### Exercise 23.2

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.1 Box-Cox regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.2** Take the model $Y^{(\lambda)}=\beta_{0}+\beta_{1} X+e$ with $\mathbb{E}[e \mid X]=0$ where $Y^{(\lambda)}$ is the Box-Cox transformation of $Y$.

(a) Is this a nonlinear regression model in the parameters $\left(\lambda, \beta_{0}, \beta_{1}\right)$? (Careful, this is tricky.)

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of the Box–Cox transformation $Y^{(\lambda)}$ in (23.1) and of the conditional expectations $\mathbb{E}[Y^{(\lambda)} \mid X]$ and $\mathbb{E}[Y \mid X]$ in `Definition (23.1 nonlinear regression model)` requires $Y > 0$ almost surely, $\mathbb{E}|Y^{(\lambda)}| < \infty$, and $\mathbb{E}|Y| < \infty$.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 534-536; manuscript p. 787-788.

---

### Exercise 23.3

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 correct specification and point identification), Definition (23.3 nonlinear least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.3** Take the model $Y=\frac{\beta_{1}}{\beta_{2}+\beta_{3} X}+e$ with $\mathbb{E}[e \mid X]=0$.

(a) Are the parameters $\left(\beta_{1}, \beta_{2}, \beta_{3}\right)$ identified?
(b) If not, what parameters are identified? How would you estimate the model?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i})_{i=1}^{n}$ are i.i.d. with $\mathbb{E}[Y^{2}] < \infty$, $X$ has non-degenerate variation ($\mathbb{P}[X = c] < 1$ for all $c \in \mathbb{R}$), and the admissible parameter domain satisfies $\mathbb{P}[\beta_{2} + \beta_{3}X = 0] = 0$ (with $|\beta_{2} + \beta_{3}X| \ge \delta > 0$ a.s. for envelope integrability in part (b), and $\beta_{1} \ne 0$ plus $\beta_{2} \ne 0$ or $\beta_{3} \ne 0$ when characterizing non-trivial identified functions of the parameters).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 538-541; manuscript p. 788.

---

### Exercise 23.4

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 correct specification and point identification), Definition (23.3 nonlinear least squares estimator), Definition (23.5 NLLS covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.4** Take the model $Y=\beta_{1} \exp \left(\beta_{2} X\right)+e$ with $\mathbb{E}[e \mid X]=0$.

(a) Are the parameters $\left(\beta_{1}, \beta_{2}\right)$ identified?
(b) Find an expression to calculate the covariance matrix of the NLLS estimatiors $\left(\widehat{\beta}_{1}, \widehat{\beta}_{2}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i})_{i=1}^{n}$ are i.i.d. and $X$ takes at least two distinct values with positive probability; in part (b), assume the true parameter $\theta_{0} = (\beta_{1,0}, \beta_{2,0})$ lies in the interior of a compact set $\Theta \subset \mathbb{R}^{2}$ within the identified region where $\boldsymbol{Q} = \mathbb{E}[m_{\theta i}m_{\theta i}^{\prime}] > 0$, $\mathbb{E}[Y^{4}] < \infty$, and $\mathbb{E}[\sup_{\theta \in \mathscr{N}}(1 + X^{4})\exp(4\beta_{2}X)] < \infty$ on a neighborhood $\mathscr{N}$ of $\theta_{0}$ so `Assumption 23.2` and `Theorem 23.2` apply.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 543-546; manuscript p. 788.

---

### Exercise 23.5

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.5** Take the model $Y=m(X, \theta)+e$ with $e \mid X \sim \mathrm{~N}\left(0, \sigma^{2}\right)$. Find the MLE for $\theta$ and $\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{i}, X_{i})_{i=1}^{n}$ are i.i.d. (or condition on $(X_{1}, \dots, X_{n})$ with the marginal distribution of $X_{i}$ ancillary for $(\theta, \sigma^{2})$), $(\theta, \sigma^{2}) \in \Theta \times (0, \infty)$ with $\Theta$ nonempty compact and $\theta \mapsto m(X_{i}, \theta)$ continuous so a maximizer in $\theta$ exists, and $\mathbb{P}[\exists \theta \in \Theta : Y_{i} = m(X_{i}, \theta) \text{ for all } i = 1, \dots, n] = 0$ (preventing a zero-residual fit along which the Gaussian log-likelihood diverges to $+\infty$ as $\sigma^{2} \downarrow 0$).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 548-548; manuscript p. 788.

---

### Exercise 23.6

**Depends on:** Definition (23.1 nonlinear regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.6** Take the model $Y=\exp \left(X^{\prime} \theta\right)+e$ with $\mathbb{E}[Z e]=0$, where $X$ is $k \times 1$ and $Z$ is $\ell \times 1$.

(a) What relationship between $\ell$ and $k$ is necessary for identification of $\theta$ ?
(b) Describe how to estimate $\theta$ by GMM.
(c) Describe an estimator of the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For parts (b)–(c), assume $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ are i.i.d. on a compact parameter space $\Theta \subset \mathbb{R}^{k}$ with $\theta_{0} \in \operatorname{int}(\Theta)$, $\mathbb{E}[\|Z\|^{2}(Y^{2} + \sup_{\theta \in \Theta}\exp(2X^{\prime}\theta))] < \infty$, $\mathbb{E}[\sup_{\theta \in \mathscr{N}}\|ZX^{\prime}\|\exp(X^{\prime}\theta)] < \infty$ on a neighborhood $\mathscr{N}$ of $\theta_{0}$, unique population moment root $\mathbb{E}[Z(Y - \exp(X^{\prime}\theta))] = 0 \iff \theta = \theta_{0}$ on $\Theta$, $\Omega := \mathbb{E}[e^{2}ZZ^{\prime}] > 0$, and weight matrix $\widehat{\boldsymbol{W}} \xrightarrow{p} \boldsymbol{W} > 0$ such that $\boldsymbol{G}^{\prime}\boldsymbol{W}\boldsymbol{G}$ is nonsingular for $\boldsymbol{G} := -\mathbb{E}[\exp(X^{\prime}\theta_{0})ZX^{\prime}]$ (Newey and McFadden (1994, Theorems 2.6, 3.4, and 4.5)).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 550-554; manuscript p. 788.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Exercise 23.7

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator), Theorem 23.2, Definition (23.5 NLLS covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.7** Suppose that $Y=m(X, \theta)+e$ with $\mathbb{E}[e \mid X]=0, \widehat{\theta}$ is the NLLS estimator, and $\widehat{\boldsymbol{V}}$ the estimator of $\operatorname{var}[\widehat{\theta}]$. You are interested in the CEF $\mathbb{E}[Y \mid X=x]=m(x)$ at some $x$. Find an asymptotic 95\% confidence interval for $m(x)$.

**Note (printed slip).** The problem statement calls $\widehat{\boldsymbol{V}}$ 'the estimator of $\operatorname{var}[\widehat{\theta}]$', whereas in Section 23.5 (equation 23.6) $\widehat{\boldsymbol{V}}$ estimates the asymptotic variance $\boldsymbol{V}$ of $\sqrt{n}(\widehat{\theta}-\theta_{0})$ and $\operatorname{var}[\widehat{\theta}]$ is estimated by $n^{-1}\widehat{\boldsymbol{V}}$; if $\widehat{\boldsymbol{V}}$ denotes (23.6), scale by $n^{-1}$ inside the delta-method standard error.

**Note (addendum).** Mathematical completion (problem hypotheses): Beyond `Assumption 23.1`, `Assumption 23.2`, and consistency of the variance estimator ($n\widehat{\operatorname{var}}[\widehat{\theta}] \xrightarrow{p} \boldsymbol{V}$), constructing a valid non-degenerate first-order delta-method confidence interval (`Theorem 6.8`) for $m(x, \theta_{0})$ at the fixed evaluation point $x$ requires $\theta \mapsto m(x, \theta)$ to be continuously differentiable in a neighborhood of $\theta_{0}$ at $x$ and $m_{\theta}(x, \theta_{0})^{\prime}\boldsymbol{V}m_{\theta}(x, \theta_{0}) > 0$ (in particular $m_{\theta}(x, \theta_{0}) \ne 0$ and $\Omega > 0$).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 556-556; manuscript p. 788.

---

### Exercise 23.8

**Depends on:** Definition (23.1 CES production function regression model), Example (23.1 CES electricity production), Example (23.3 NLLS estimation of Box-Cox CES and regression kink models)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.8** The file `PSS2017` contains a subset of the data from Papageorgiou, Saam, and Schulte (2017). For a robustness check they re-estimated their CES production function using approximated capital stocks rather than capacities as their input measures. Estimate the model (23.3) using this alternative measure. The variables for $Y, X_{1}$, and $X_{2}$ are *EG_total*, *EC_c_alt*, and *EC_d_alt*, respectively. Compare the estimates with those reported in Table 23.1.

**Referenced equations:**

$$
\log Y=\beta+\frac{\nu}{\rho} \log \left(\alpha X_{1}^{\rho}+(1-\alpha) X_{2}^{\rho}\right)+e \tag{23.3}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posed NLLS estimation of (23.3) requires strictly positive observations $Y_{it}, X_{1,it}, X_{2,it} > 0$, parameter domain constraints $\alpha \in (0, 1)$, $\nu > 0$, and $\rho \le 1$ with the Cobb–Douglas continuous extension $\beta + \nu[\alpha\log X_{1} + (1 - \alpha)\log X_{2}]$ at $\rho = 0$, and clustering standard errors by country for comparability with Table 23.1 (using $|g'(\widehat{\rho})| = (1 - \widehat{\rho})^{-2}$ if reporting the delta-method standard error of $\widehat{\sigma} = (1 - \widehat{\rho})^{-1}$).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 558-558; manuscript p. 788.

**Note (references).** (1) Papageorgiou, Chris, Marianne Saam, and Patrick Schulte (2017): “Substitution between clean and dirty energy inputs: A macroeconomic perspective,” *The Review of Economics and Statistics*, 99, 281-290. · [DOI 10.1162/rest_a_00592](https://doi.org/10.1162/rest_a_00592)

---

### Exercise 23.9

**Depends on:** Definition (23.1 regression kink model), Example (23.1 Reinhart-Rogoff regression kink)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.9** The file `RR2010` contains the U.S. observations from the Reinhart and Rogoff (2010). The data set has observations on real GDP growth, debt/GDP, and inflation rates. Estimate the model (23.4) setting $Y$ as the inflation rate and $X$ as the debt ratio.

**Referenced equations:**

$$
Y_{t}=\beta_{1}\left(X_{t-1}-c\right)_{-}+\beta_{2}\left(X_{t-1}-c\right)_{+}+\beta_{3} Y_{t-1}+\beta_{4}+e_{t} \tag{23.4}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posed NLLS estimation of (23.4) requires restricting the kink location $c$ to a compact trimmed interior interval strictly inside the observed range of $X_{t-1}$ (so $(X_{t-1} - c)_{-}$ and $(X_{t-1} - c)_{+}$ are both non-zero and linearly independent), while point identification of $c$ and standard asymptotic inference require a non-zero slope change $\beta_{1} \ne \beta_{2}$ and stationarity $|\beta_{3}| < 1$.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 560-560; manuscript p. 788.

**Note (references).** (1) Reinhart, Carmen M. and Kenneth S. Rogoff (2010): “Growth in a time of debt,” *American Economic Review: Papers and Proceedings*, 100, 573-578. · [DOI 10.1257/aer.100.2.573](https://doi.org/10.1257/aer.100.2.573)

---

### Exercise 23.10

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.3 nested minimization and concentrated criterion), Definition (23.5 NLLS covariance matrix estimators), Exercise 9.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.10** In Exercise 9.26, you estimated a cost function on a cross-section of electric companies. Consider the nonlinear specification

$$
\log T C=\beta_{1}+\beta_{2} \log Q+\beta_{3}(\log P L+\log P K+\log P F)+\beta_{4} \frac{\log Q}{1+\exp (-(\log Q-\gamma))}+e . \tag{23.11}
$$

This model is called a **smooth threshold** model. For values of $\log Q$ much below $\gamma$, the variable $\log Q$ has a regression slope of $\beta_{2}$. For values much above $\beta_{7}$, the regression slope is $\beta_{2}+\beta_{4}$. The model imposes a smooth transition between these regimes.

(a) The model works best when $\gamma$ is selected so that several values (in this example, at least 10 to 15) of $\log Q_{i}$ are both below and above $\gamma$. Examine the data and pick an appropriate range for $\gamma$.
(b) Estimate the model by NLLS using a global numerical search over $\left(\beta_{1}, \beta_{2}, \beta_{3}, \beta_{4}, \gamma\right)$.
(c) Estimate the model by NLLS using a concentrated numerical search over $\gamma$. Do you obtain the same results?
(d) Calculate standard errors for all the parameters estimates $\left(\beta_{1}, \beta_{2}, \beta_{3}, \beta_{4}, \gamma\right)$.

**Note (printed slip).** The paragraph following (23.11) prints 'For values much above $\beta_{7}$, the regression slope is $\beta_{2}+\beta_{4}$'; read '$\gamma$' in place of '$\beta_{7}$'.

**Note (addendum).** Mathematical completion (problem hypotheses): Point identification of $\gamma$ in (23.11) requires $\beta_{4} \ne 0$ (under $\beta_{4} = 0$, $\gamma$ drops out as in Davies (1977)), and because $(1 + \exp(-(\log Q - \gamma)))^{-1}$ approaches $0$ as $\gamma \to +\infty$ and $1$ as $\gamma \to -\infty$ (making the fourth regressor approach $0$ or become collinear with $\log Q$), global optimization in parts (b)–(c) requires restricting $\gamma$ to the same compact interior interval $[\underline{\gamma}, \overline{\gamma}]$ selected in part (a), while valid standard errors in part (d) (`Theorem 23.2`) require $\beta_{4,0} \ne 0$, $\gamma_{0} \in (\underline{\gamma}, \overline{\gamma})$, i.i.d. observations with $\mathbb{E}[e \mid Q, PL, PK, PF] = 0$, finite fourth moments, and nonsingular sample Jacobian $\widehat{\boldsymbol{Q}} > 0$.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 562-573; manuscript p. 788.

**Note (references).** (1) Davies, Robert B. (1977): “Hypothesis testing when a nuisance parameter is present only under the alternative,” *Biometrika*, 64, 247-254. · [DOI 10.2307/2335690](https://doi.org/10.2307/2335690)
