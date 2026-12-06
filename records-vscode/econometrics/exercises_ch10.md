<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch10.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 31 entries (31 Exercise); 31 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 10.1

**Depends on:** Definition (10.3 jackknife variance estimator), Result (10.3 jackknife variance of the mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.1** Find the jackknife estimator of variance of the estimator $\widehat{\mu}_{r}=n^{-1} \sum_{i=1}^{n} Y_{i}^{r}$ for $\mu_{r}=\mathbb{E}\left[Y_{i}^{r}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$ for the leave-one-out formula to be well-defined, and for population interpretation assume $Y_1, \dots, Y_n$ are i.i.d. real-valued random variables with $\mathbb{E}[|Y_1|^{2r}] < \infty$ so $\mu_r = \mathbb{E}[Y_1^r]$ and $\operatorname{var}(Y_1^r)$ are finite.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1766-1766; manuscript p. 301.

---

### Exercise 10.2

**Depends on:** Definition (10.3 jackknife variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.2** Show that if the jackknife estimator of variance of $\widehat{\beta}$ is $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\text {jack }}$, then the jackknife estimator of variance of $\widehat{\theta}=\boldsymbol{a}+\boldsymbol{C} \widehat{\beta}$ is $\widehat{\boldsymbol{V}}_{\widehat{\theta}}^{\text {jack }}=\boldsymbol{C} \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\text {jack }} \boldsymbol{C}^{\prime}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$, $\boldsymbol{a} \in \mathbb{R}^q$ and $\boldsymbol{C} \in \mathbb{R}^{q \times k}$ are deterministic constants, and $\widehat{\beta}$ together with all $n$ leave-one-out estimators $\widehat{\beta}_{(-i)} \in \mathbb{R}^k$ ($i = 1, \dots, n$) exist and are finite, with $\widehat{\theta}_{(-i)} = \boldsymbol{a} + \boldsymbol{C}\widehat{\beta}_{(-i)}$.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1768-1768; manuscript p. 301.

---

### Exercise 10.3

**Depends on:** Definition (10.3 jackknife variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.3** A two-step estimator such as (12.49) is $\widehat{\beta}=\left(\sum_{i=1}^{n} \widehat{W}_{i} \widehat{W}_{i}^{\prime}\right)^{-1}\left(\sum_{i=1}^{n} \widehat{W}_{i} Y_{i}\right)$ where $\widehat{W}_{i}=\widehat{\boldsymbol{A}}^{\prime} Z_{i}$ and $\widehat{\boldsymbol{A}}=\left(\boldsymbol{Z}^{\prime} \boldsymbol{Z}\right)^{-1} \boldsymbol{Z}^{\prime} \boldsymbol{X}$. Describe how to construct the jackknife estimator of variance of $\widehat{\beta}$.

**Referenced equations:**

$$
\widehat{\beta}=\left(\sum_{i=1}^{n} \widehat{W}_{i} \widehat{W}_{i}^{\prime}\right)^{-1}\left(\sum_{i=1}^{n} \widehat{W}_{i} Y_{i}\right) . \tag{12.49}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$ and that on every leave-one-out subsample $(-i)$ ($i = 1, \dots, n$) both the first-stage Gram matrix $\boldsymbol{Z}_{(-i)}'\boldsymbol{Z}_{(-i)}$ and the recomputed second-stage Gram matrix $\sum_{j \neq i} \widehat{W}_{j,(-i)}\widehat{W}_{j,(-i)}'$ are positive definite (invertible).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1770-1770; manuscript p. 301.

---

### Exercise 10.4

**Depends on:** Definition (10.7 bootstrap estimator of variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.4** Show that if the bootstrap estimator of variance of $\widehat{\beta}$ is $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\text {boot }}$, then the bootstrap estimator of variance of $\widehat{\theta}=\boldsymbol{a}+\boldsymbol{C} \widehat{\beta}$ is $\widehat{\boldsymbol{V}}_{\widehat{\theta}}^{\text {boot }}=\boldsymbol{C} \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\text {boot }} \boldsymbol{C}^{\prime}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\boldsymbol{a} \in \mathbb{R}^q$ and $\boldsymbol{C} \in \mathbb{R}^{q \times k}$ are non-random constants, $B \ge 2$, and both $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{boot}}$ and $\widehat{\boldsymbol{V}}_{\widehat{\theta}}^{\mathrm{boot}}$ are computed on the identical sequence of $B$ bootstrap pseudo-samples $\{\widehat{\beta}_b^*\}_{b=1}^B$ (all finite; or $\mathbb{E}^*[\|\widehat{\beta}^*\|^2] < \infty$ for the ideal conditional variance).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1772-1772; manuscript p. 301.

---

### Exercise 10.5

**Depends on:** Definition (10.8 percentile interval), Result (10.8 transformation-respecting percentile interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.5** Show that if the percentile interval for $\beta$ is $[L, U]$ then the percentile interval for $a+c \beta$ is $[a+c L, a+c U]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the scalar multiplier satisfies $c > 0$ (if $c < 0$, the affine map $\beta \mapsto a + c\beta$ is strictly decreasing so the lower and upper endpoints reverse order!).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1774-1774; manuscript p. 301.

---

### Exercise 10.6

**Depends on:** Definition (10.8 percentile interval), Definition (10.19 bootstrap t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.6** Consider the following bootstrap procedure. Using the nonparametric bootstrap, generate bootstrap samples, calculate the estimate $\widehat{\theta}^{*}$ on these samples and then calculate

$$
T^{*}=\left(\widehat{\theta}^{*}-\widehat{\theta}\right) / s(\widehat{\theta}),
$$

where $s(\widehat{\theta})$ is the standard error in the original data. Let $q_{\alpha / 2}^{*}$ and $q_{1-\alpha / 2}^{*}$ denote the $\alpha / 2^{th}$ and $1-\alpha / 2^{th}$ quantiles of $T^{*}$, and define the bootstrap confidence interval

$$
C=\left[\widehat{\theta}+s(\widehat{\theta}) q_{\alpha / 2}^{*}, \quad \widehat{\theta}+s(\widehat{\theta}) q_{1-\alpha / 2}^{*}\right] .
$$

Show that $C$ exactly equals the percentile interval.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $s(\widehat{\theta}) > 0$ on the observed sample and that the empirical quantile operator $q_p^*(\cdot)$ is computed on the same $B$ bootstrap draws using an affine-equivariant quantile rule for positive scale factors.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1776-1788; manuscript p. 301.

---

### Exercise 10.7

**Depends on:** Definition 10.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.7** Prove Theorem 10.6.

**Note (addendum).** Mathematical completion (problem hypotheses): In `Theorem 10.6`, assume $a_n > 0$ with $a_n \to \infty$, $\Sigma \in \mathbb{R}^{m \times m}$ is symmetric positive semidefinite, and $g : U \to \mathbb{R}^k$ is continuously differentiable ($C^1$) on an open neighborhood $U \subset \mathbb{R}^m$ of $\theta$ (extending $g(\widehat{\theta}_n^*)$ measurably outside $U$).

**Note.** Asks for a proof of Theorem 10.6. Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1790-1790; manuscript p. 302.

---

### Exercise 10.8

**Depends on:** Theorem 10.4, Theorem 10.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.8** Prove Theorem 10.7.

**Note (addendum).** Mathematical completion (problem hypotheses): In `Theorem 10.7`, assume $Y_1, \dots, Y_n$ are i.i.d. with $\mathbb{E}[\|h(Y_1)\|^2] < \infty$ so $\mu = \mathbb{E}[h(Y_1)]$ and $\Sigma = \operatorname{var}[h(Y_1)]$ are finite, and $g$ is continuously differentiable ($C^1$) on an open neighborhood of $\mu$.

**Note.** Asks for a proof of Theorem 10.7. Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1792-1792; manuscript p. 302.

---

### Exercise 10.9

**Depends on:** Theorem 10.2, Theorem 10.3, Definition (10.12 bootstrap plug-in covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.9** Prove Theorem 10.8.

**Note (addendum).** Mathematical completion (problem hypotheses): In `Theorem 10.8`, assume $Y_1, \dots, Y_n$ are i.i.d. with $\mathbb{E}[\|h(Y_1)\|^2] < \infty$ and $n \ge 2$, and that $g$ is continuously differentiable ($C^1$) on an open neighborhood of $\mu = \mathbb{E}[h(Y_1)]$.

**Note.** Asks for a proof of Theorem 10.8. Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1794-1794; manuscript p. 302.

---

### Exercise 10.10

**Depends on:** Definition (10.8 percentile interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.10** Let $Y_{i}$ be i.i.d., $\mu=\mathbb{E}[Y]>0$, and $\theta=\mu^{-1}$. Let $\widehat{\mu}=\bar{Y}_{n}$ be the sample mean and $\widehat{\theta}=\widehat{\mu}^{-1}$.

(a) Is $\widehat{\theta}$ unbiased for $\theta$ ?

(b) If $\widehat{\theta}$ is biased, can you determine the direction of the bias $\mathbb{E}[\widehat{\theta}-\theta]$ (up or down)?

(c) Is the percentile interval appropriate in this context for confidence interval construction?

**Note (addendum).** Mathematical completion (problem hypotheses): For parts (a) and (b) to have a well-defined finite expectation $\mathbb{E}[\widehat{\theta}]$, assume $Y_i > 0$ almost surely (or $\mathbb{P}(\bar{Y}_n = 0) = 0$) with $\mathbb{E}[|\bar{Y}_n|^{-1}] < \infty$ and non-degenerate $0 < \operatorname{var}(Y_1) < \infty$ (note that if $Y_i \sim \mathrm{N}(\mu, \sigma^2)$ with $\sigma^2 > 0$, then $\mathbb{E}[|\bar{Y}_n|^{-1}] = +\infty$); for part (c), assume $\mathbb{P}^*(\bar{Y}_n^* > 0) = 1$ (e.g. $Y_i > 0$ a.s.) and $0 < \operatorname{var}(Y_1) < \infty$.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1796-1802; manuscript p. 302.

---

### Exercise 10.11

**Depends on:** Definition (10.27 pairs bootstrap), Result (10.27 empirical projection coefficient)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.11** Consider the following bootstrap procedure for a regression of $Y$ on $X$. Let $\widehat{\beta}$ denote the OLS estimator and $\widehat{e}_{i}=Y_{i}-X_{i}^{\prime} \widehat{\beta}$ the OLS residuals.

(a) Draw a random vector $\left(X^{*}, e^{*}\right)$ from the pair $\left\{\left(X_{i}, \widehat{e}_{i}\right): i=1, \ldots, n\right\}$. That is, draw a random integer $i^{\prime}$ from $[1,2, \ldots, n]$, and set $X^{*}=X_{i^{\prime}}$ and $e^{*}=\widehat{e}_{i^{\prime}}$. Set $Y^{*}=X^{* \prime} \widehat{\beta}+e^{*}$. Draw (with replacement) $n$ such vectors, creating a random bootstrap data set $\left(\boldsymbol{Y}^{*}, \boldsymbol{X}^{*}\right)$.

(b) Regress $\boldsymbol{Y}^{*}$ on $\boldsymbol{X}^{*}$, yielding OLS estimator $\widehat{\beta}^{*}$ and any other statistic of interest.
Show that this bootstrap procedure is (numerically) identical to the nonparametric bootstrap.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\boldsymbol{X}'\boldsymbol{X} > 0$ on the original sample so $\widehat{\beta}$ and $\widehat{e}_i$ are uniquely defined, and compare the two procedures under the *same* uniform random index draw $(i_1', \dots, i_n') \in \{1, \dots, n\}^n$ on any bootstrap realization where $\boldsymbol{X}^{*\prime}\boldsymbol{X}^* > 0$.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1804-1809; manuscript p. 302.

---

### Exercise 10.12

**Depends on:** Definition (10.17 bias-corrected percentile interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.12** Take $p^{*}$ as defined in (10.22) for the BC percentile interval. Show that it is invariant to replacing $\theta$ with $g(\theta)$ for any strictly monotonically increasing transformation $g(\theta)$. Does this extend to $z_{0}^{*}$ as defined in (10.23)?

**Referenced equations:**

$$
p^{*}=\frac{1}{B} \sum_{b=1}^{B} \mathbb{1}\left\{\widehat{\theta}_{b}^{*} \leq \widehat{\theta}\right\} \tag{10.22}
$$

$$
z_{0}=\Phi^{-1}\left(p^{*}\right) . \tag{10.23}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For $z_0^* = \Phi^{-1}(p^*)$ in (10.23) to be finite-valued in $\mathbb{R}$, assume $0 < p^* < 1$ (i.e. at least one bootstrap draw satisfies $\widehat{\theta}_b^* \le \widehat{\theta}$ and at least one satisfies $\widehat{\theta}_b^* > \widehat{\theta}$).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1811-1811; manuscript p. 302.

---

### Exercise 10.13

**Depends on:** Definition (10.19 percentile-t interval), Definition (10.19 bootstrap t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.13** Show that if the percentile-t interval for $\beta$ is $[L, U]$ then the percentile-t interval for $a+c \beta$ is $[a+b L, a+b U]$.

**Note (printed slip).** The exercise transforms $\beta$ to $a+c \beta$ but prints the interval as $[a+b L, a+b U]$. The letters $b$ and $c$ are the same constant: read $[a+c L, a+c U]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Read the target interval as $[a + c L, a + c U]$ (fixing the printed letter $b \mapsto c$), and assume: (i) $c > 0$ (for $c < 0$, the endpoints swap to $[a + c U, a + c L]$), (ii) $s(\widehat{\beta}) > 0$ and $s(\widehat{\beta}^*) > 0$ on all $B$ draws, and (iii) the standard-error functional is scale-equivariant, $s(a + c\widehat{\beta}) = c s(\widehat{\beta})$ and $s(a + c\widehat{\beta}^*) = c s(\widehat{\beta}^*)$, evaluated on the same $B$ bootstrap samples.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1813-1813; manuscript p. 302.

---

### Exercise 10.14

**Depends on:** Procedure (10.21 bootstrap t-test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.14** You want to test $\mathbb{H}_{0}: \theta=0$ against $\mathbb{H}_{1}: \theta>0$. The test for $\mathbb{H}_{0}$ is to reject if $T_{n}=\widehat{\theta} / s(\widehat{\theta})>c$ where $c$ is picked so that Type I error is $\alpha$. You do this as follows. Using the nonparametric bootstrap, you generate bootstrap samples, calculate the estimates $\widehat{\theta}^{*}$ on these samples and then calculate $T^{*}= \widehat{\theta}^{*} / s\left(\widehat{\theta}^{*}\right)$. Let $q_{1-\alpha}^{*}$ denote the $1-\alpha^{th}$ quantile of $T^{*}$. You replace $c$ with $q_{1-\alpha}^{*}$, and thus reject $\mathbb{H}_{0}$ if $T_{n}=\widehat{\theta} / s(\widehat{\theta})>q_{1-\alpha}^{*}$. What is wrong with this procedure?

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1815-1815; manuscript p. 302.

---

### Exercise 10.15

**Depends on:** Definition (10.8 percentile interval), Definition (10.17 bias-corrected percentile interval), Definition (10.19 percentile-t interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.15** Suppose that in an application, $\widehat{\theta}=1.2$ and $s(\widehat{\theta})=0.2$. Using the nonparametric bootstrap, 1000 samples are generated from the bootstrap distribution, and $\widehat{\theta}^{*}$ is calculated on each sample. The $\widehat{\theta}^{*}$ are sorted, and the $0.025^{th}$ and $0.975^{th}$ quantiles of the $\widehat{\theta}^{*}$ are .75 and 1.3, respectively.

(a) Report the 95\% percentile interval for $\theta$.

(c) With the given information, can you calculate the $95 \% \mathrm{BC}$ percentile interval or percentile-t interval for $\theta$ ?

**Note (printed slip).** The book labels the two parts (a) and (c). There is no part (b).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the reported $0.025$ and $0.975$ quantiles are computed from the $B = 1000$ draws via the chapter's empirical quantile convention, and for part (c) assume only the four summary numbers $(\widehat{\theta}, s(\widehat{\theta}), q_{0.025}^*(\widehat{\theta}^*), q_{0.975}^*(\widehat{\theta}^*))$—and not the individual bootstrap draws $(\widehat{\theta}_b^*, s(\widehat{\theta}_b^*))$—are available.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1817-1821; manuscript p. 302.

---

### Exercise 10.16

**Depends on:** Procedure (10.24 parametric bootstrap), Definition (10.19 bootstrap t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.16** Take the normal regression model $Y=X^{\prime} \beta+e$ with $e \mid X \sim \mathrm{~N}\left(0, \sigma^{2}\right)$ where we know the MLE equals the least squares estimators $\widehat{\beta}$ and $\widehat{\sigma}^{2}$.

(a) Describe the parametric regression bootstrap for this model. Show that the conditional distribution of the bootstrap observations is $Y_{i}^{*} \mid F_{n} \sim \mathrm{~N}\left(X_{i}^{\prime} \widehat{\beta}, \widehat{\sigma}^{2}\right)$.

(b) Show that the distribution of the bootstrap least squares estimator is $\widehat{\beta}^{*} \mid F_{n} \sim \mathrm{~N}\left(\widehat{\beta},\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \widehat{\sigma}^{2}\right)$.

(c) Show that the distribution of the bootstrap t-ratio with a homoskedastic standard error is $T^{*} \sim t_{n-k}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume sample size $n > k$, full-column-rank regressor matrix $\boldsymbol{X}'\boldsymbol{X} > 0$, and $\widehat{\sigma}^2 = \frac{1}{n}\sum_{i=1}^n \widehat{e}_i^2 > 0$ (which holds with probability $1$ when $\sigma^2 > 0$ and $n > k$), conditioning on $F_n = (\boldsymbol{Y}, \boldsymbol{X})$ with regressors $\boldsymbol{X}$ held fixed in the parametric regression bootstrap.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1823-1829; manuscript p. 302-303.

---

### Exercise 10.17

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.8 percentile interval), Definition (10.19 percentile-t interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.17** Consider the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid X]=0, Y$ scalar, and $X$ a $k$ vector. You have a random sample $\left(Y_{i}, X_{i}: i=1, \ldots, n\right)$. You are interested in estimating the regression function $m(x)= \mathbb{E}[Y \mid X=x]$ at a fixed vector $x$ and constructing a 95\% confidence interval.

(a) Write down the standard estimator and asymptotic confidence interval for $m(x)$.

(b) Describe the percentile bootstrap confidence interval for $m(x)$.

(c) Describe the percentile-t bootstrap confidence interval for $m(x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 7.2` ($\mathbb{E}[Y^4] < \infty$, $\mathbb{E}[\|X\|^4] < \infty$, $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$) and for parts (a) and (c) assume $x \neq 0$ with $x'\boldsymbol{V}_\beta x > 0$ (e.g. $\boldsymbol{\Omega} = \mathbb{E}[XX' e^2] > 0$) so the asymptotic variance of $x'\widehat{\beta}$ is strictly positive.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1831-1837; manuscript p. 303.

---

### Exercise 10.18

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.8 percentile interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.18** The observed data is $\left\{Y_{i}, X_{i}\right\} \in \mathbb{R} \times \mathbb{R}^{k}, k>1, i=1, \ldots, n$. Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$.

(a) Write down an estimator for $\mu_{3}=\mathbb{E}\left[e^{3}\right]$.

(b) Explain how to use the percentile method to construct a 90\% confidence interval for $\mu_{3}$ in this specific model.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_i, X_i)_{i=1}^n$ with $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$, $\mathbb{E}[|e|^6] < \infty$, $\mathbb{E}[\|X\|^6] < \infty$, and non-degenerate asymptotic variance of $\frac{1}{n}\sum_{i=1}^n \widehat{e}_i^3$ so $\sqrt{n}(\widehat{\mu}_3 - \mu_3)$ has a non-degenerate normal limit.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1839-1843; manuscript p. 303.

---

### Exercise 10.19

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.8 percentile interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.19** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$. Describe the bootstrap percentile confidence interval for $\sigma^{2}=\mathbb{E}\left[e^{2}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_i, X_i)_{i=1}^n$ satisfying `Assumption 7.2` ($\mathbb{E}[Y^4] < \infty$, $\mathbb{E}[\|X\|^4] < \infty$, $\boldsymbol{Q}_{XX} > 0$) with $\operatorname{var}(e_i^2) > 0$ so $\sqrt{n}(\widehat{\sigma}^2 - \sigma^2)$ has a non-degenerate normal limit.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1845-1845; manuscript p. 303.

---

### Exercise 10.20

**Depends on:** Definition (10.27 pairs bootstrap), Procedure (10.21 bootstrap t-test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.20** The model is $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$ with $\mathbb{E}[X e]=0$ and $X_{2}$ scalar. Describe how to test $\mathbb{H}_{0}: \beta_{2}=0$ against $\mathbb{H}_{1}: \beta_{2} \neq 0$ using the nonparametric bootstrap.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_i, X_{1i}', X_{2i})_{i=1}^n$ satisfying `Assumption 7.2` ($\mathbb{E}[Y^4] < \infty$, $\mathbb{E}[\|X\|^4] < \infty$, $\boldsymbol{Q}_{XX} > 0$) and positive asymptotic variance $[\boldsymbol{V}_\beta]_{22} > 0$ for $\widehat{\beta}_2$.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1847-1847; manuscript p. 303.

---

### Exercise 10.21

**Depends on:** Definition (10.27 pairs bootstrap), Procedure (10.22 bootstrap Wald test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.21** The model is $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$ with $\mathbb{E}[X e]=0$, and both $X_{1}$ and $X_{2} k \times 1$. Describe how to test $\mathbb{H}_{0}: \beta_{1}=\beta_{2}$ against $\mathbb{H}_{1}: \beta_{1} \neq \beta_{2}$ using the nonparametric bootstrap.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_i, X_{1i}', X_{2i}')_{i=1}^n$ satisfying `Assumption 7.2` ($\mathbb{E}[Y^4] < \infty$, $\mathbb{E}[\|X\|^4] < \infty$, $\boldsymbol{Q}_{XX} > 0$) and positive definite $k \times k$ asymptotic covariance matrix $\boldsymbol{R}'\boldsymbol{V}_\beta\boldsymbol{R} > 0$ for $\widehat{\beta}_1 - \widehat{\beta}_2$ where $\boldsymbol{R}' = [\boldsymbol{I}_k, -\boldsymbol{I}_k]$.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1849-1849; manuscript p. 303.

---

### Exercise 10.22

**Depends on:** Definition (10.27 pairs bootstrap), Procedure (10.21 bootstrap t-test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.22** Suppose a Ph.D. student has a sample ( $Y_{i}, X_{i}, Z_{i}: i=1, \ldots, n$ ) and estimates by OLS the equation $Y=Z \alpha+X^{\prime} \beta+e$ where $\alpha$ is the coefficient of interest. She is interested in testing $\mathbb{H}_{0}: \alpha=0$ against $\mathbb{H}_{1}: \alpha \neq 0$. She obtains $\widehat{\alpha}=2.0$ with standard error $s(\widehat{\alpha})=1.0$ so the value of the t-ratio for $\mathbb{H}_{0}$ is $T=\widehat{\alpha} / s(\widehat{\alpha})=2.0$. To assess significance, the student decides to use the bootstrap. She uses the following algorithm

1. Samples ( $Y_{i}^{*}, X_{i}^{*}, Z_{i}^{*}$ ) randomly from the observations. (Random sampling with replacement). Creates a random sample with $n$ observations.
2. On this pseudo-sample, estimates the equation $Y_{i}^{*}=Z_{i}^{*} \alpha+X_{i}^{* \prime} \beta+e_{i}^{*}$ by OLS and computes standard errors, including $s\left(\widehat{\alpha}^{*}\right)$. The t-ratio for $\mathbb{H}_{0}, T^{*}=\widehat{\alpha}^{*} / s\left(\widehat{\alpha}^{*}\right)$ is computed and stored.
3. This is repeated $B=10,000$ times.
4. The $0.95^{th}$ empirical quantile $q_{.95}^{*}=3.5$ of the bootstrap absolute t-ratios $\left|T^{*}\right|$ is computed.
5. The student notes that while $|T|=2>1.96$ (and thus an asymptotic 5\% size test rejects $\mathbb{H}_{0}$ ), $|T|= 2<q_{.95}^{*}=3.5$ and thus the bootstrap test does not reject $\mathbb{H}_{0}$. As the bootstrap is more reliable, the student concludes that $\mathbb{H}_{0}$ cannot be rejected in favor of $\mathbb{H}_{1}$.

Question: Do you agree with the student's method and reasoning? Do you see an error in her method?

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1851-1859; manuscript p. 303-304.

---

### Exercise 10.23

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.8 percentile interval), Definition (10.19 percentile-t interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.23** Take the model $Y=X_{1} \beta_{1}+X_{2} \beta_{2}+e$ with $\mathbb{E}[X e]=0$ and scalar $X_{1}$ and $X_{2}$. The parameter of interest is $\theta=\beta_{1} \beta_{2}$. Show how to construct a confidence interval for $\theta$ using the following three methods.

(a) Asymptotic Theory.

(b) Percentile Bootstrap.

(c) Percentile-t Bootstrap.

Your answer should be specific to this problem, not general.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_i, X_{1i}, X_{2i})_{i=1}^n$ satisfying `Assumption 7.2`, and for parts (a) and (c) assume $(\beta_1, \beta_2) \neq (0, 0)$ with $\boldsymbol{R}'\boldsymbol{V}_\beta\boldsymbol{R} > 0$ where $\boldsymbol{R} = (\beta_2, \beta_1)'$ (at $\beta_1 = \beta_2 = 0$, the first-order Jacobian $\boldsymbol{R} = 0$ vanishes so the delta-method standard error degenerates and the bootstrap fails!).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1861-1869; manuscript p. 304.

---

### Exercise 10.24

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.19 percentile-t interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.24** Take the model $Y=X_{1} \beta_{1}+X_{2} \beta_{2}+e$ with i.i.d observations, $\mathbb{E}[X e]=0$ and scalar $X_{1}$ and $X_{2}$. Describe how you would construct the percentile-t bootstrap confidence interval for $\theta=\beta_{1} / \beta_{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 7.2`, $\beta_2 \neq 0$ (non-zero denominator so $r(\beta) = \beta_1/\beta_2$ is $C^1$ near $\beta$), and $\boldsymbol{R}'\boldsymbol{V}_\beta\boldsymbol{R} > 0$ where $\boldsymbol{R} = (1/\beta_2, -\beta_1/\beta_2^2)'$, with measurable handling (or design/denominator trimming) on finite-sample draws where $\widehat{\beta}_2^* = 0$.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1871-1871; manuscript p. 304.

---

### Exercise 10.25

**Depends on:** Definition (10.27 pairs bootstrap)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.25** The model is i.i.d. data, $i=1, \ldots, n, Y=X^{\prime} \beta+e$ and $\mathbb{E}[e \mid X]=0$. Does the presence of conditional heteroskedasticity invalidate the application of the nonparametric bootstrap? Explain.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1873-1873; manuscript p. 304.

---

### Exercise 10.26

**Depends on:** Definition (10.27 pairs bootstrap), Procedure (10.21 bootstrap t-test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.26** The RESET specification test for nonlinearity in a random sample (due to Ramsey (1969)) is the following. The null hypothesis is a linear regression $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid X]=0$. The parameter $\beta$ is estimated by OLS yielding predicted values $\widehat{Y}_{i}$. Then a second-stage least squares regression is estimated including both $X_{i}$ and $\widehat{Y}_{i}$

$$
Y_{i}=X_{i}^{\prime} \widetilde{\beta}+\left(\widehat{Y}_{i}\right)^{2} \tilde{\gamma}+\widetilde{e}_{i}
$$

The RESET test statistic $R$ is the squared t-ratio on $\widetilde{\gamma}$.

A colleague suggests obtaining the critical value for the test using the bootstrap. He proposes the following bootstrap implementation.

- Draw $n$ observations ( $Y_{i}^{*}, X_{i}^{*}$ ) randomly from the observed sample pairs ( $Y_{i}, X_{i}$ ) to create a bootstrap sample.
- Compute the statistic $R^{*}$ on this bootstrap sample as described above.
- Repeat this $B$ times. Sort the bootstrap statistics $R^{*}$, take the $0.95^{th}$ quantile and use this as the critical value.
- Reject the null hypothesis if $R$ exceeds this critical value, otherwise do not reject.

Is this procedure a correct implementation of the bootstrap in this context? If not, propose a modification.

**Note (printed slip).** The sentence before the display says the second-stage regression includes “both $X_{i}$ and $\widehat{Y}_{i}$”. The regression meant is the displayed one, which adds the square $\left(\widehat{Y}_{i}\right)^{2}$; $\widehat{Y}_{i}$ itself is an exact linear combination of $X_{i}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations satisfying $\mathbb{E}[Y^4] < \infty$, $\mathbb{E}[\|X\|^8] < \infty$ (since the auxiliary regressor $(\widehat{Y}_i)^2 = (X_i'\widehat{\beta})^2$ is quadratic in $X_i$, requiring 8th moments of $X_i$ for second-stage asymptotic normality and heteroskedasticity-robust variance consistency!), $\mathbb{E}[XX'] > 0$, and that $(X_i'\beta)^2$ is not an exact linear combination of $X_i$ almost surely (in particular $\beta_{\mathrm{slope}} \neq 0$!).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1875-1890; manuscript p. 304.

**Note (references).** (1) Ramsey, James B. (1969): “Tests for specification errors in classical linear least-squares regression analysis,” *Journal of the Royal Statistical Society Series B*, 31, 350-371. · [DOI 10.1111/j.2517-6161.1969.tb00796.x](https://doi.org/10.1111/j.2517-6161.1969.tb00796.x)

---

### Exercise 10.27

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.17 bias-corrected percentile interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.27** The model is $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e] \neq 0$. We know that in this case, the least squares estimator may be biased for the parameter $\beta$. We also know that the nonparametric BC percentile interval is (generally) a good method for confidence interval construction in the presence of bias. Explain whether or not you expect the BC percentile interval applied to the least squares estimator will have accurate coverage in this context.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1892-1892; manuscript p. 304.

---

### Exercise 10.28

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.3 jackknife variance estimator), Definition (10.7 bootstrap standard error), Definition (10.8 percentile interval), Definition (10.18 accelerated bias-corrected percentile interval), Exercise 9.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.28** In Exercise 9.26 you estimated a cost function for 145 electric companies and tested the restriction $\theta=\beta_{3}+\beta_{4}+\beta_{5}=1$.

(a) Estimate the regression by unrestricted least squares and report standard errors calculated by asymptotic, jackknife and the bootstrap.

(b) Estimate $\theta=\beta_{3}+\beta_{4}+\beta_{5}$ and report standard errors calculated by asymptotic, jackknife and the bootstrap.

(c) Report confidence intervals for $\theta$ using the percentile and $\mathrm{BC}_{a}$ methods.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1894-1900; manuscript p. 304-305.

---

### Exercise 10.29

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.3 jackknife variance estimator), Definition (10.7 bootstrap standard error), Definition (10.8 percentile interval), Definition (10.17 bias-corrected percentile interval), Exercise 9.27

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.29** In Exercise 9.27 you estimated the Mankiw, Romer, and Weil (1992) unrestricted regression. Let $\theta$ be the sum of the second, third, and fourth coefficients.

(a) Estimate the regression by unrestricted least squares and report standard errors calculated by asymptotic, jackknife and the bootstrap.

(b) Estimate $\theta$ and report standard errors calculated by asymptotic, jackknife and the bootstrap.

(c) Report confidence intervals for $\theta$ using the percentile and BC methods.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1902-1908; manuscript p. 305.

**Note (references).** (1) Mankiw, N. Gregory, David Romer, and David N. Weil (1992): “A contribution to the empirics of economic growth,” *The Quarterly Journal of Economics*, 107, 407-437. · [DOI 10.2307/2118477](https://doi.org/10.2307/2118477)

---

### Exercise 10.30

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.3 jackknife variance estimator), Definition (10.7 bootstrap standard error), Definition (10.17 bias-corrected percentile interval), Exercise 7.28

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.30** In Exercise 7.28 you estimated a wage regression with the `cps09mar` dataset and the subsample of white Male Hispanics. Further restrict the sample to those never-married and live in the Midwest region. (This sample has 99 observations.) As in subquestion (b) let $\theta$ be the ratio of the return to one year of education to the return of one year of experience.

(a) Estimate $\theta$ and report standard errors calculated by asymptotic, jackknife and the bootstrap.

(b) Explain the discrepancy between the standard errors.

(c) Report confidence intervals for $\theta$ using the BC percentile method.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1910-1916; manuscript p. 305.

---

### Exercise 10.31

**Depends on:** Definition (10.30 pairs cluster bootstrap), Definition (10.18 accelerated bias-corrected percentile interval), Exercise 4.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.31** In Exercise 4.26 you extended the work from Duflo, Dupas, and Kremer (2011). Repeat that regression, now calculating the standard error by cluster bootstrap. Report a $\mathrm{BC}_{a}$ confidence interval for each coefficient.

**Note (addendum).** Mathematical completion (problem hypotheses): Note that under clustered sampling with $G$ mutually independent school clusters, computing the $\mathrm{BC}_a$ acceleration constant $\widehat{a}$ consistently requires **delete-cluster** leave-one-cluster-out estimates $\widehat{\beta}_{(-g)}$ ($g = 1, \dots, G$, assuming $\boldsymbol{X}_{(-g)}'\boldsymbol{X}_{(-g)} > 0$ for each $g$) rather than observation-level delete-1 jackknife differences.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1918-1918; manuscript p. 305.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
