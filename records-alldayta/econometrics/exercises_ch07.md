# Econometrics: Asymptotic Theory for Least Squares, exercises

Records of *Econometrics* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Exercise 7.1

**Depends on:** Theorem 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.1** Take the model $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$ with $\mathbb{E}[X e]=0$. Suppose that $\beta_{1}$ is estimated by regressing $Y$ on $X_{1}$ only. Find the probability limit of this estimator. In general, is it consistent for $\beta_{1}$ ? If not, under what conditions is this estimator consistent for $\beta_{1}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{1i}', X_{2i}')_{i=1}^{n}$ with $X = (X_{1}', X_{2}')' \in \mathbb{R}^{k_{1}+k_{2}}$, finite second moments $\mathbb{E}[Y^{2}] < \infty$ and $\mathbb{E}\Vert X\Vert^{2} < \infty$, and $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$ (ensuring $\boldsymbol{Q}_{11} = \mathbb{E}[X_{1}X_{1}'] > 0$ so the short-regression OLS estimator exists w.p.a. 1 and its probability limit is well-defined).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1333-1333; manuscript p. 189.

---

### Exercise 7.2

**Depends on:** Definition (7.2 OLS sample moments)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.2** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$. Define the **ridge regression** estimator

$$
    \widehat{\beta}=\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime}+\lambda \boldsymbol{I}_{k}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} Y_{i}\right) \tag{7.43}
$$

here $\lambda>0$ is a fixed constant. Find the probability limit of $\widehat{\beta}$ as $n \rightarrow \infty$. Is $\widehat{\beta}$ consistent for $\beta$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$ satisfying `Assumption 7.1` ($\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}\Vert X\Vert^{2} < \infty$, and $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$; while $\sum_{i=1}^{n} X_{i}X_{i}' + \lambda\boldsymbol{I}_{k} \ge \lambda\boldsymbol{I}_{k} > 0$ is invertible in every finite sample for $\lambda > 0$, nonsingularity of the limiting scaled denominator as $n \to \infty$ requires $\boldsymbol{Q}_{XX} > 0$).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1335-1341; manuscript p. 189.

---

### Exercise 7.3

**Depends on:** Exercise 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.3** For the ridge regression estimator (7.43), set $\lambda=c n$ where $c>0$ is fixed as $n \rightarrow \infty$. Find the probability limit of $\widehat{\beta}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \widehat{\beta}=\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime}+\lambda \boldsymbol{I}_{k}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} Y_{i}\right) \tag{7.43}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$ satisfying `Assumption 7.1` ($\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}\Vert X\Vert^{2} < \infty$, and $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$ so the target projection coefficient $\beta$ and sample moment limits are well-defined).

**Note.** The estimator formula referenced here is introduced in Exercise 7.2. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1343-1343; manuscript p. 189.

---

### Exercise 7.4

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.4** Verify some of the calculations reported in Section 7.4. Specifically, suppose that $X_{1}$ and $X_{2}$ only take the values $\{-1, +1\}$, symmetrically, with

$$
    \begin{aligned}
    \mathbb{P}\left[X_{1}=X_{2}=1\right] & =\mathbb{P}\left[X_{1}=X_{2}=-1\right]=3 / 8 \cr
    \mathbb{P}\left[X_{1}=1, X_{2}=-1\right] & =\mathbb{P}\left[X_{1}=-1, X_{2 i}=1\right]=1 / 8 \cr
    \mathbb{E}\left[e_{i}^{2} \mid X_{1}=X_{2}\right] & =\frac{5}{4} \cr
    \mathbb{E}\left[e_{i}^{2} \mid X_{1} \neq X_{2}\right] & =\frac{1}{4} .
    \end{aligned}
$$

Verify the following:

(a) $\mathbb{E}\left[X_{1}\right]=0$

(b) $\mathbb{E}\left[X_{1}^{2}\right]=1$

(c) $\mathbb{E}\left[X_{1} X_{2}\right]=\frac{1}{2}$

(d) $\mathbb{E}\left[e^{2}\right]=1$

(e) $\mathbb{E}\left[X_{1}^{2} e^{2}\right]=1$

(f) $\mathbb{E}\left[X_{1} X_{2} e^{2}\right]=\frac{7}{8}$.

**Note (printed slip).** The second line prints the event as X₁ = −1, X₂ᵢ = 1. Read X₂ = 1, with no observation subscript, as in the other three events. The two conditional moments are likewise printed with eᵢ²; read e², as in parts (d) to (f).

**Note.** Asks the reader to verify the moments used in the constructed example in Section 7.4. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1345-1368; manuscript p. 190.

---

### Exercise 7.5

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.5** Show (7.13)-(7.16).

**Referenced equations:**

$$
    \boldsymbol{V}_{\boldsymbol{\beta}}=\left[\begin{array}{ll}
    \boldsymbol{V}_{11} & \boldsymbol{V}_{12} \cr
    \boldsymbol{V}_{21} & \boldsymbol{V}_{22}
    \end{array}\right] \tag{7.13}
$$

$$
    \begin{aligned}
    & \boldsymbol{V}_{11}=\boldsymbol{Q}_{11 \cdot 2}^{-1}\left(\Omega_{11}-\boldsymbol{Q}_{12} \boldsymbol{Q}_{22}^{-1} \Omega_{21}-\Omega_{12} \boldsymbol{Q}_{22}^{-1} \boldsymbol{Q}_{21}+\boldsymbol{Q}_{12} \boldsymbol{Q}_{22}^{-1} \Omega_{22} \boldsymbol{Q}_{22}^{-1} \boldsymbol{Q}_{21}\right) \boldsymbol{Q}_{11 \cdot 2}^{-1}  \tag{7.14}
    \end{aligned}
$$

$$
    \begin{aligned}
    & \boldsymbol{V}_{21}=\boldsymbol{Q}_{22 \cdot 1}^{-1}\left(\Omega_{21}-\boldsymbol{Q}_{21} \boldsymbol{Q}_{11}^{-1} \Omega_{11}-\Omega_{22} \boldsymbol{Q}_{22}^{-1} \boldsymbol{Q}_{21}+\boldsymbol{Q}_{21} \boldsymbol{Q}_{11}^{-1} \Omega_{12} \boldsymbol{Q}_{22}^{-1} \boldsymbol{Q}_{21}\right) \boldsymbol{Q}_{11 \cdot 2}^{-1}  \tag{7.15}
    \end{aligned}
$$

$$
    \begin{aligned}
    & \boldsymbol{V}_{22}=\boldsymbol{Q}_{22 \cdot 1}^{-1}\left(\Omega_{22}-\boldsymbol{Q}_{21} \boldsymbol{Q}_{11}^{-1} \Omega_{12}-\Omega_{21} \boldsymbol{Q}_{11}^{-1} \boldsymbol{Q}_{12}+\boldsymbol{Q}_{21} \boldsymbol{Q}_{11}^{-1} \Omega_{11} \boldsymbol{Q}_{11}^{-1} \boldsymbol{Q}_{12}\right) \boldsymbol{Q}_{22 \cdot 1}^{-1} . \tag{7.16}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume conformal ${2 \times 2}$ block partitions of symmetric positive definite $\boldsymbol{Q}_{XX} > 0$ (which guarantees $\boldsymbol{Q}_{11} > 0$, $\boldsymbol{Q}_{22} > 0$, $\boldsymbol{Q}_{11 \cdot 2} > 0$, and $\boldsymbol{Q}_{22 \cdot 1} > 0$) and symmetric $\Omega = \Omega'$ as defined in Section 7.4.

**Note.** Asks for a proof of the block covariance formulas (7.13)–(7.16). Section 7.4 defines the regressor partition, Schur complements and covariance blocks before the displays. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1370-1370; manuscript p. 190.

---

### Exercise 7.6

**Depends on:** Definition (7.1 linear projection coefficient)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.6** The model is

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    \mathbb{E}[X e] & =0 \cr
    \Omega & =\mathbb{E}\left[X X^{\prime} e^{2}\right] .
    \end{aligned}
$$

Find the method of moments estimators ( $\widehat{\beta}, \widehat{\Omega}$ ) for ( ${\beta, \Omega}$ ).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an observed sample $(Y_{i}, X_{i})_{i=1}^{n}$ satisfying `Assumption 7.2` (or $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}\Vert X\Vert^{2} < \infty$, $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$, and $\mathbb{E}[\Vert X\Vert^{2}e^{2}] < \infty$) so $(\beta, \Omega)$ are uniquely defined and $\widehat{\boldsymbol{Q}}_{XX}$ is invertible w.p.a. 1.

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1372-1382; manuscript p. 190.

---

### Exercise 7.7

**Depends on:** Theorem 7.1, Theorem 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.7** Of the variables ( $Y^{*}, Y, X$ ) only the pair ( $Y, X$ ) are observed. In this case we say that $Y^{*}$ is a **latent variable**. Suppose

$$
    \begin{aligned}
    Y^{*} & =X^{\prime} \beta+e \cr
    \mathbb{E}[X e] & =0 \cr
    Y & =Y^{*}+u
    \end{aligned}
$$

where $u$ is a measurement error satisfying

$$
    \begin{aligned}
    \mathbb{E}[X u] & =0 \cr
    \mathbb{E}\left[Y^{*} u\right] & =0 .
    \end{aligned}
$$

Let $\widehat{\beta}$ denote the OLS coefficient from the regression of $Y$ on $X$.

(a) Is $\beta$ the coefficient from the linear projection of $Y$ on $X$ ?

(b) Is $\widehat{\beta}$ consistent for $\beta$ as $n \rightarrow \infty$ ?

(c) Find the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[(Y^{*})^{2}] < \infty$, $\mathbb{E}[u^{2}] < \infty$, $\mathbb{E}\Vert X\Vert^{2} < \infty$, and $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$ for part (a); i.i.d. observations $(Y_{i}^{*}, u_{i}, X_{i})_{i=1}^{n}$ for part (b); and finite composite-score second moments $\mathbb{E}[\Vert X\Vert^{2}(e + u)^{2}] < \infty$ (e.g., $\mathbb{E}\Vert X\Vert^{4} < \infty$, $\mathbb{E}[e^{4}] < \infty$, and $\mathbb{E}[u^{4}] < \infty$) for part (c).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1384-1409; manuscript p. 190-191.

---

### Exercise 7.8

**Depends on:** Definition (7.5 error variance estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.8** Find the asymptotic distribution of $\sqrt{n}\left(\widehat{\sigma}^{2}-\sigma^{2}\right)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$ satisfying `Assumption 7.2` (in particular $\mathbb{E}[e^{4}] < \infty$ so $\operatorname{var}[e^{2}] < \infty$, together with $\mathbb{E}\Vert X\Vert^{2} < \infty$, $\boldsymbol{Q}_{XX} > 0$, and $\mathbb{E}[\Vert X\Vert^{2}e^{2}] < \infty$).

**Note.** The estimators and target error variance are introduced in Section 7.5. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1411-1411; manuscript p. 191.

---

### Exercise 7.9

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.9** The model is $Y=X \beta+e$ with $\mathbb{E}[e \mid X]=0$ and $X \in \mathbb{R}$. Consider the two estimators

$$
    \begin{aligned}
    & \widehat{\beta}=\frac{\sum_{i=1}^{n} X_{i} Y_{i}}{\sum_{i=1}^{n} X_{i}^{2}} \cr
    & \widetilde{\beta}=\frac{1}{n} \sum_{i=1}^{n} \frac{Y_{i}}{X_{i}} .
    \end{aligned}
$$

(a) Under the stated assumptions are both estimators consistent for $\beta$ ?

(b) Are there conditions under which either estimator is efficient?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$ with $\mathbb{P}(X = 0) = 0$ (so $Y_{i}/X_{i}$ is almost surely finite in finite samples), $0 < \mathbb{E}[X^{2}] < \infty$, and $0 < \mathbb{E}[e^{2}] < \infty$ (evaluating whether any further moment or conditional-variance conditions are needed is part of (a)–(b)).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1413-1424; manuscript p. 191.

---

### Exercise 7.10

**Depends on:** Definition (7.15 point forecast and forecast error), Result (7.15 conditional forecast error variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.10** In the homoskedastic regression model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid x]=0$ and $\mathbb{E}\left[e^{2} \mid X\right]=\sigma^{2}$ suppose $\widehat{\beta}$ is the OLS estimator of $\beta$ with covariance matrix estimator $\widehat{\boldsymbol{V}}_{\widehat{\beta}}$ based on a sample of size $n$. Let $\widehat{\sigma}^{2}$ be the estimator of $\sigma^{2}$. You wish to forecast an out-of-sample value of $Y_{n+1}$ given that $X_{n+1}=x$. Thus the available information is the sample, the estimates $\left(\widehat{\beta}, \widehat{\boldsymbol{V}}_{\widehat{\beta}}, \widehat{\sigma}^{2}\right)$, the residuals $\widehat{e}_{i}$, and the out-of-sample value of the regressors $X_{n+1}$.

(a) Find a point forecast of $Y_{n+1}$.

(b) Find an estimator of the variance of this forecast.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the out-of-sample pair $(Y_{n+1}, X_{n+1})$ is independent of the estimation sample $\{(Y_{i}, X_{i})\}_{i=1}^{n}$ and satisfies $Y_{n+1} = X_{n+1}'\beta + e_{n+1}$ with $\mathbb{E}[e_{n+1} \mid X_{n+1}] = 0$ and $\mathbb{E}[e_{n+1}^{2} \mid X_{n+1}] = \sigma^{2} < \infty$, with $\operatorname{rank}(\boldsymbol{X}) = k$ ($n > k$).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1426-1430; manuscript p. 191.

---

### Exercise 7.11

**Depends on:** Theorem 7.3, Definition (7.3 covariance of the regression score)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.11** Take a regression model with i.i.d. observations $\left(Y_{i}, X_{i}\right)$ with $X \in \mathbb{R}$

$$
    \begin{aligned}
    Y & =X \beta+e \cr
    \mathbb{E}[e \mid X] & =0 \cr
    \Omega & =\mathbb{E}\left[X^{2} e^{2}\right] .
    \end{aligned}
$$

Let $\widehat{\beta}$ be the OLS estimator of $\beta$ with residuals $\widehat{e}_{i}=Y_{i}-X_{i} \widehat{\beta}$. Consider the estimators of $\Omega$

$$
    \begin{aligned}
    & \widetilde{\Omega}=\frac{1}{n} \sum_{i=1}^{n} X_{i}^{2} e_{i}^{2} \cr
    & \widehat{\Omega}=\frac{1}{n} \sum_{i=1}^{n} X_{i}^{2} \widehat{e}_{i}^{2} .
    \end{aligned}
$$

(a) Find the asymptotic distribution of $\sqrt{n}(\widetilde{\Omega}-\Omega)$ as $n \rightarrow \infty$.

(b) Find the asymptotic distribution of $\sqrt{n}(\widehat{\Omega}-\Omega)$ as $n \rightarrow \infty$.

(c) How do you use the regression assumption $\mathbb{E}\left[e_{i} \mid X_{i}\right]=0$ in your answer to (b)?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $0 < \mathbb{E}[X^{2}] < \infty$, $\mathbb{E}[X^{4}] < \infty$, and finite fourth score moment $\mathbb{E}[X^{4}e^{4}] < \infty$ (for instance $\mathbb{E}[X^{8}] < \infty$ and $\mathbb{E}[e^{8}] < \infty$, which also ensures $\Omega = \mathbb{E}[X^{2}e^{2}] < \infty$ and $\mathbb{E}[\vert X\vert^{3}\vert e\vert] < \infty$).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1432-1455; manuscript p. 191.

---

### Exercise 7.12

**Depends on:** Definition (7.10 plug-in parameter transformation), Definition (7.11 asymptotic standard error), Definition (7.13 conventional asymptotic confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.12** Consider the model

$$
    \begin{aligned}
    Y & =\alpha+\beta X+e \cr
    \mathbb{E}[e] & =0 \cr
    \mathbb{E}[X e] & =0
    \end{aligned}
$$

with both $Y$ and $X$ scalar. Assuming $\alpha>0$ and $\beta<0$ suppose the parameter of interest is the area under the regression curve (e.g. consumer surplus), which is $A=-\alpha^{2} / 2 \beta$.

Let $\widehat{\theta}=(\widehat{\alpha}, \widehat{\beta})^{\prime}$ be the least squares estimators of $\theta=(\alpha, \beta)^{\prime}$ so that $\sqrt{n}(\widehat{\theta}-\theta) \rightarrow_{d} N\left(0, \boldsymbol{V}_{\theta}\right)$ and let $\widehat{\boldsymbol{V}}_{\theta}$ be a standard estimator for $\boldsymbol{V}_{\theta}$.

(a) Given the above, describe an estimator of $A$.

(b) Construct an asymptotic $1-\eta$ confidence interval for $A$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\eta \in (0, 1)$, consistent covariance estimation $\widehat{\boldsymbol{V}}_{\theta} \xrightarrow{p} \boldsymbol{V}_{\theta}$, and nondegenerate transformed asymptotic variance $\nabla A(\theta)'\boldsymbol{V}_{\theta}\nabla A(\theta) > 0$ (`Assumption 7.4`; note $\beta < 0$ ensures $\widehat{\beta} \ne 0$ w.p.a. 1).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1457-1473; manuscript p. 191-192.

---

### Exercise 7.13

**Depends on:** Definition (7.10 plug-in parameter transformation), Definition (7.11 asymptotic standard error)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.13** Consider an i.i.d. sample $\left\{Y_{i}, X_{i}\right\} i=1, \ldots, n$ where $Y$ and $X$ are scalar. Consider the reverse projection model $X=Y \gamma+u$ with $\mathbb{E}[Y u]=0$ and define the parameter of interest as $\theta=1 / \gamma$.

(a) Propose an estimator $\widehat{\gamma}$ of $\gamma$.

(b) Propose an estimator $\widehat{\theta}$ of $\theta$.

(c) Find the asymptotic distribution of $\widehat{\theta}$.

(d) Find an asymptotic standard error for $\widehat{\theta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $0 < \mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}[X^{4}] < \infty$, nonzero cross-moment $\mathbb{E}[XY] \ne 0$ so $\gamma = \mathbb{E}[XY]/\mathbb{E}[Y^{2}] \ne 0$ (making $\theta = 1/\gamma$ well-defined and differentiable at $\gamma$), and $\mathbb{E}[Y^{2}u^{2}] > 0$ for part (d).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1475-1483; manuscript p. 192.

---

### Exercise 7.14

**Depends on:** Definition (7.10 plug-in parameter transformation), Definition (7.11 asymptotic standard error), Definition (7.13 conventional asymptotic confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.14** Take the model

$$
    \begin{aligned}
    Y & =X_{1} \beta_{1}+X_{2} \beta_{2}+e \cr
    \mathbb{E}[X e] & =0
    \end{aligned}
$$

with both $\beta_{1} \in \mathbb{R}$ and $\beta_{2} \in \mathbb{R}$, and define the parameter $\theta=\beta_{1} \beta_{2}$.

(a) What is the appropriate estimator $\widehat{\theta}$ for $\theta$ ?

(b) Find the asymptotic distribution of $\widehat{\theta}$ under standard regularity conditions.

(c) Show how to calculate an asymptotic $95 \%$ confidence interval for $\theta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Under "standard regularity conditions" in parts (b)–(c), include i.i.d. observations $(Y_{i}, X_{1i}, X_{2i})_{i=1}^{n}$ satisfying `Assumption 7.2` on $X = (X_{1}, X_{2})'$ together with $(\beta_{1}, \beta_{2}) \ne (0, 0)$ and $(\beta_{2}, \beta_{1})\boldsymbol{V}_{\beta}(\beta_{2}, \beta_{1})' > 0$ (`Assumptions 7.3` and `7.4`; at $\beta_{1} = \beta_{2} = 0$ the first-order gradient vanishes and the normal-approximation interval in (c) loses first-order validity).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1485-1500; manuscript p. 192.

---

### Exercise 7.15

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.15** Take the linear model $Y=X \beta+e$ with $\mathbb{E}[e \mid X]=0$ and $X \in \mathbb{R}$. Consider the estimator

$$
    \widehat{\beta}=\frac{\sum_{i=1}^{n} X_{i}^{3} Y_{i}}{\sum_{i=1}^{n} X_{i}^{4}} .
$$

Find the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$ with $0 < \mathbb{E}[X^{4}] < \infty$ (so $\mathbb{P}(X = 0) < 1$ and $n^{-1}\sum_{i=1}^{n} X_{i}^{4}$ has a positive probability limit) and $\mathbb{E}[X^{6}e^{2}] < \infty$ (ensuring $\mathbb{E}\vert X^{3}e\vert \le (\mathbb{E}[X^{6}e^{2}])^{1/2} < \infty$ and a finite score variance for the CLT).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1502-1508; manuscript p. 192.

---

### Exercise 7.16

**Depends on:** Theorem 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.16** From an i.i.d. sample $\left(Y_{i}, X_{i}\right)$ of size $n$ you randomly take half the observations. You estimate a least squares regression of $Y$ on $X$ using only this sub-sample. Is the estimated slope coefficient $\widehat{\beta}$ consistent for the population projection coefficient? Explain your reasoning.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 7.1` ($\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}\Vert X\Vert^{2} < \infty$, and $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$), subsample size $\lfloor n/2 \rfloor$, and a random subsampling mechanism statistically independent of $\{(Y_{i}, X_{i})\}_{i=1}^{n}$.

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1510-1510; manuscript p. 192.

---

### Exercise 7.17

**Depends on:** Definition (7.13 conventional asymptotic confidence interval), Definition (7.10 estimated variance of a transformation)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.17** An economist reports a set of parameter estimates, including the coefficient estimates $\widehat{\beta}_{1}=1.0, \widehat{\beta}_{2}=0.8$, and standard errors $s\left(\widehat{\beta}_{1}\right)=0.07$ and $s\left(\widehat{\beta}_{2}\right)=0.07$. The author writes "The estimates show that $\beta_{1}$ is larger than $\beta_{2}$."

(a) Write down the formula for an asymptotic 95\% confidence interval for $\theta=\beta_{1}-\beta_{2}$, expressed as a function of $\widehat{\beta}_{1}, \widehat{\beta}_{2}, s\left(\widehat{\beta}_{1}\right), s\left(\widehat{\beta}_{2}\right)$ and $\widehat{\rho}$, where $\widehat{\rho}$ is the estimated correlation between $\widehat{\beta}_{1}$ and $\widehat{\beta}_{2}$.

(b) Can $\widehat{\rho}$ be calculated from the reported information?

(c) Is the author correct? Does the reported information support the author's claim?

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1512-1518; manuscript p. 192-193.

---

### Exercise 7.18

**Depends on:** Result (7.14 pointwise regression interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.18** Suppose an economic model suggests

$$
    m(x)=\mathbb{E}[Y \mid X=x]=\beta_{0}+\beta_{1} x+\beta_{2} x^{2}
$$

where $X \in \mathbb{R}$. You have a random sample $\left(Y_{i}, X_{i}\right), i=1, \ldots, n$.

(a) Describe how to estimate $m(x)$ at a given value $x$.

(b) Describe (be specific) an appropriate confidence interval for $m(x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}[X^{8}] < \infty$ (so the generated regressor vector $Z = (1, X, X^{2})'$ satisfies $\mathbb{E}\Vert Z\Vert^{4} < \infty$), $\mathbb{E}[ZZ'] > 0$ (which holds if and only if the support of $X$ contains at least three distinct points), and $(1, x, x^{2})\boldsymbol{V}_{\beta}(1, x, x^{2})' > 0$ at the evaluation point $x$.

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1520-1530; manuscript p. 193.

---

### Exercise 7.19

**Depends on:** Theorem 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.19** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$ and suppose you have observations $i=1, \ldots, 2 n$. (The number of observations is ${2} n$.) You randomly split the sample in half, (each has $n$ observations), calculate $\widehat{\beta}_{1}$ by least squares on the first sample, and $\widehat{\beta}_{2}$ by least squares on the second sample. What is the asymptotic distribution of $\sqrt{n}\left(\widehat{\beta}_{1}-\widehat{\beta}_{2}\right)$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{2n}$ satisfying `Assumption 7.2` (or $\mathbb{E}\Vert X\Vert^{2} < \infty$, $\boldsymbol{Q}_{XX} > 0$, and $\mathbb{E}[\Vert X\Vert^{2}e^{2}] < \infty$) and a random partition into two subsamples of size $n$ independent of $\{(Y_{i}, X_{i})\}_{i=1}^{2n}$.

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1532-1532; manuscript p. 193.

---

### Exercise 7.20

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.20** The variables $\left\{Y_{i}, X_{i}, W_{i}\right\}$ are a random sample. The parameter $\beta$ is estimated by minimizing the criterion function

$$
    S(\beta)=\sum_{i=1}^{n} W_{i}\left(Y_{i}-X_{i}^{\prime} \beta\right)^{2}
$$

That is $\widehat{\beta}=\operatorname{argmin}_{\beta} S(\beta)$.

(a) Find an explicit expression for $\widehat{\beta}$.

(b) What population parameter $\beta$ is $\widehat{\beta}$ estimating? Be explicit about any assumptions you need to impose. Do not make more assumptions than necessary.

(c) Find the probability limit for $\widehat{\beta}$ as $n \rightarrow \infty$.

(d) Find the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ as $n \rightarrow \infty$.

**Note.** The weights and the estimating criterion are given in the question itself. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1534-1548; manuscript p. 193.

---

### Exercise 7.21

**Depends on:** Definition (7.15 point forecast and forecast error), Definition (7.15 conventional forecast interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.21** Take the model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    \mathbb{E}[e \mid X] & =0 \cr
    \mathbb{E}\left[e^{2} \mid X\right] & =Z^{\prime} \gamma
    \end{aligned}
$$

where $Z$ is a (vector) function of $X$. The sample is $i=1, \ldots, n$ with i.i.d. observations. Assume that $Z^{\prime} \gamma>0$ for all $Z$. Suppose you want to forecast $Y_{n+1}$ given $X_{n+1}=x$ and $Z_{n+1}=z$ for an out-of-sample observation $n+1$. Describe how you would construct a point forecast and a forecast interval for $Y_{n+1}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{n+1}, X_{n+1})$ is independent of $\{(Y_{i}, X_{i})\}_{i=1}^{n}$ from the same conditional model, with $\mathbb{E}[XX'] > 0$, $\mathbb{E}[ZZ'] > 0$, and finite fourth moments of $(Y, X)$ and second moments of $Z$ when estimating $(\beta, \gamma)$ by least squares (noting from Section 7.15 that nominal coverage of a normal-quantile forecast interval additionally requires conditional normality of $e_{n+1} \mid X_{n+1} = x$, whereas distribution-free intervals require conditional error quantiles).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1550-1560; manuscript p. 193.

---

### Exercise 7.22

**Depends on:** Theorem 7.1, Theorem 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.22** Take the model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    \mathbb{E}[e \mid X] & =0 \cr
    Z & =X^{\prime} \beta \gamma+u \cr
    \mathbb{E}[u \mid X] & =0
    \end{aligned}
$$

where $X$ is a $k$ vector and $Z$ is scalar. Your goal is to estimate the scalar parameter $\gamma$. You use a two-step estimator:

- Estimate $\widehat{\beta}$ by least squares of $Y$ on $X$.
- Estimate $\widehat{\gamma}$ by least squares of $Z$ on $X^{\prime} \widehat{\beta}$.

(a) Show that $\widehat{\gamma}$ is consistent for $\gamma$.

(b) Find the asymptotic distribution of $\widehat{\gamma}$ when $\gamma=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, Z_{i}, X_{i})_{i=1}^{n}$ with $\boldsymbol{Q}_{XX} = \mathbb{E}[XX'] > 0$, the essential identification condition ${\beta \ne 0}$ (if $\beta = 0$, $X'\beta \equiv 0$ leaves $\gamma$ unidentified and $\widehat{\gamma}$ fails to be consistent in part (a)), finite second moments $\mathbb{E}\Vert X\Vert^{2} < \infty$, $\mathbb{E}[e^{2}] < \infty$, and $\mathbb{E}[u^{2}] < \infty$ for part (a), and $\mathbb{E}[\Vert X\Vert^{2}e^{2}] < \infty$ and $\mathbb{E}[\Vert X\Vert^{2}u^{2}] < \infty$ for part (b).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1562-1580; manuscript p. 193-194.

---

### Exercise 7.23

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.23** The model is $Y=X+e$ with $\mathbb{E}[e \mid X]=0$ and $X \in \mathbb{R}$. Consider the estimator

$$
    \widetilde{\beta}=\frac{1}{n} \sum_{i=1}^{n} \frac{Y_{i}}{X_{i}} .
$$

Find conditions under which $\widetilde{\beta}$ is consistent for $\beta$ as $n \rightarrow \infty$.

**Note (printed slip).** The model is printed as Y = X + e, with no coefficient, yet the exercise asks when β̃ is consistent for β. Read Y = Xβ + e, the model of Exercise 7.9, where the same estimator β̃ is introduced.

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1582-1588; manuscript p. 194.

---

### Exercise 7.24

**Depends on:** Definition (7.2 OLS sample moments)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.24** The parameter $\beta$ is defined in the model $Y=X^{*} \beta+e$ where $e$ is independent of $X^{*} \geq 0$, $\mathbb{E}[e]=0, \mathbb{E}\left[e^{2}\right]=\sigma^{2}$. The observables are $(Y, X)$ where $X=X^{*} v$ and $v>0$ is random scale measurement error, independent of $X^{*}$ and $e$. Consider the least squares estimator $\widehat{\beta}$ for $\beta$.

(a) Find the plim of $\widehat{\beta}$ expressed in terms of $\beta$ and moments of ( $X, v, e$ ).

(b) Can you find a non-trivial condition under which $\widehat{\beta}$ is consistent for $\beta$ ? (By non-trivial we mean something other than $v=1$.)

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{i}^{*}, v_{i})_{i=1}^{n}$ with $\mathbb{P}(X^{*} > 0) > 0$, $\mathbb{E}[(X^{*})^{2}] < \infty$, and $\mathbb{E}[v^{2}] < \infty$ so $0 < \mathbb{E}[X^{2}] = \mathbb{E}[(X^{*})^{2}]\mathbb{E}[v^{2}] < \infty$ and the OLS probability limit in part (a) is well-defined.

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1590-1594; manuscript p. 194.

---

### Exercise 7.25

**Depends on:** Definition (7.2 OLS sample moments)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.25** Take the projection model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$. For a positive function $w(x)$ let $W_{i}=w\left(X_{i}\right)$. Consider the estimator

$$
    \widetilde{\beta}=\left(\sum_{i=1}^{n} W_{i} X_{i} X_{i}^{\prime}\right)^{-1}\left(\sum_{i=1}^{n} W_{i} X_{i} Y_{i}\right) .
$$

Find the probability limit (as $n \rightarrow \infty$ ) of $\widetilde{\beta}$. Do you need to add an assumption? Is $\widetilde{\beta}$ consistent for $\widetilde{\beta}$ ? If not, under what assumption is $\widetilde{\beta}$ consistent for $\beta$ ?

**Note (printed slip).** The question is printed as 'Is β̃ consistent for β̃?'. Read 'Is β̃ consistent for β?': the target is the projection coefficient β, as in the question that follows.

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1596-1602; manuscript p. 194.

---

### Exercise 7.26

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.26** Take the regression model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    \mathbb{E}[e \mid X] & =0 \cr
    \mathbb{E}\left[e^{2} \mid X=x\right] & =\sigma^{2}(x)
    \end{aligned}
$$

with $X \in \mathbb{R}^{k}$. Assume that $\mathbb{P}[e=0]=0$. Consider the infeasible estimator

$$
    \widetilde{\beta}=\left(\sum_{i=1}^{n} e_{i}^{-2} X_{i} X_{i}^{\prime}\right)^{-1}\left(\sum_{i=1}^{n} e_{i}^{-2} X_{i} Y_{i}\right) .
$$

This is a WLS estimator using the weights $e_{i}^{-2}$.

(a) Find the asymptotic distribution of $\widetilde{\beta}$.

(b) Contrast your result with the asymptotic distribution of infeasible GLS.

**Note (addendum).** The only condition placed on the weights eᵢ⁻² is P[e = 0] = 0, which does not make their moments finite. If e has a continuous density that is positive at zero (normal errors, for example), then E[e⁻²] is infinite and the usual law of large numbers and central limit argument does not apply. The asymptotic distribution asked for therefore needs additional moment assumptions, such as E[‖X‖² e⁻²] < ∞, which the answer should state.

**Note (addendum).** Mathematical completion (problem hypotheses): Beyond finite inverse-error moments $\mathbb{E}[\Vert X\Vert^{2}e^{-2}] < \infty$ noted in the addendum, assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$, positive definiteness $\mathbb{E}[e^{-2}XX'] > 0$, and inverse-error orthogonality $\mathbb{E}[Xe^{-1}] = 0$ (for example via conditional symmetry $e \mid X \stackrel{d}{=} -e \mid X$, since $\mathbb{E}[e \mid X] = 0$ alone does not imply $\mathbb{E}[e^{-1} \mid X] = 0$) for $\widetilde{\beta}$ in part (a), together with $\sigma^{2}(X) > 0$ a.s. and $\mathbb{E}[\sigma^{-2}(X)XX'] > 0$ for infeasible GLS in part (b).

**Note.** The comparison requested in part (b) uses infeasible generalized least squares. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1604-1624; manuscript p. 194.

---

### Exercise 7.27

**Depends on:** Theorem 7.1, Theorem 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.27** The model is $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid X]=0$. An econometrician is worried about the impact of some unusually large values of the regressors. The model is thus estimated on the subsample for which $\left\vert X_{i}\right\vert \leq c$ for some fixed $c$. Let $\widetilde{\beta}$ denote the OLS estimator on this subsample. It equals

$$
    \widetilde{\beta}=\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \mathbb{1}\left\{\left\vert X_{i}\right\vert \leq c\right\}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} Y_{i} \mathbb{1}\left\{\left\vert X_{i}\right\vert \leq c\right\}\right) .
$$

(a) Show that $\widetilde{\beta} \xrightarrow[p]{ } \beta$.

(b) Find the asymptotic distribution of $\sqrt{n}(\widetilde{\beta}-\beta)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret $\vert X_{i}\vert \le c$ for $X_{i} \in \mathbb{R}^{k}$ as $\Vert X_{i}\Vert \le c$ (or $\max_{1 \le j \le k}\vert X_{ij}\vert \le c$, with $c \ge 1$ if $X$ includes an intercept), and assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$, positive definiteness of the truncated design matrix $\mathbb{E}[XX'\mathbb{1}\{\Vert X\Vert \le c\}] > 0$ (requiring $\mathbb{P}(\Vert X\Vert \le c) > 0$ and no collinearity on the truncated support), $\mathbb{E}[\vert e\vert\mathbb{1}\{\Vert X\Vert \le c\}] < \infty$ for part (a), and $\mathbb{E}[e^{2}\mathbb{1}\{\Vert X\Vert \le c\}] < \infty$ for part (b).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1626-1634; manuscript p. 195.

---

### Exercise 7.28

**Depends on:** Definition (7.11 asymptotic standard error), Definition (7.13 conventional asymptotic confidence interval), Result (7.14 pointwise regression interval), Definition (7.15 conventional forecast interval), Exercise 3.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.28** As in Exercise 3.26, use the `cps09mar` dataset and the subsample of white male Hispanics. Estimate the regression

$$
    \widehat{\log (\mathit{wage})}=\beta_{1} \mathit{education}+\beta_{2} \mathit{experience}+\beta_{3} \mathit{experience}^{2} / 100+\beta_{4} .
$$

(a) Report the coefficient estimates and robust standard errors.

(b) Let $\theta$ be the ratio of the return to one year of education to the return to one year of experience for *experience* $=10$. Write $\theta$ as a function of the regression coefficients and variables. Compute $\widehat{\theta}$ from the estimated model.

(c) Write out the formula for the asymptotic standard error for $\widehat{\theta}$ as a function of the covariance matrix for $\widehat{\beta}$. Compute $s(\widehat{\theta})$ from the estimated model.

(d) Construct a 90\% asymptotic confidence interval for $\theta$ from the estimated model.

(e) Compute the regression function at $\mathit{education}=12$ and $\mathit{experience}=20$. Compute a 95\% confidence interval for the regression function at this point.

(f) Consider an out-of-sample individual with 16 years of education and 5 years experience. Construct an 80\% forecast interval for their log wage and wage. [To obtain the forecast interval for the wage, apply the exponential function to both endpoints.]

**Note (addendum).** Mathematical completion (problem hypotheses): Theoretical validity of the delta-method standard error and $90\%$ confidence interval in parts (b)–(d) requires a nonzero population return to experience at ${10}$ years ($\beta_{2} + 0.2\beta_{3} \ne 0$) and positive asymptotic variance (`Assumptions 7.3` and `7.4`); in part (f), exponentiating endpoints preserves interval coverage probability because $\exp : \mathbb{R} \to (0, \infty)$ is a strictly increasing bijection ($\{\exp(Y_{n+1}) \in [e^{L}, e^{U}]\} = \{Y_{n+1} \in [L, U]\}$), subject to the normal-error caveat of Section 7.15 for $[L, U]$ itself.

**Note.** The dataset and subsample refer back to Exercise 3.26. All six parts, including the final instruction in brackets, are part of the assignment. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1636-1652; manuscript p. 195.
