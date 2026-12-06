# Econometrics: Instrumental Variables, exercises

Records of *Econometrics* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Exercise 12.1

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.1** Consider the single equation model $Y=Z \beta+e$ where $Y$ and $Z$ are both real-valued (${1 \times 1}$). Let $\widehat{\beta}$ denote the IV estimator of $\beta$ using as an instrument a dummy variable $D$ (takes only the values 0 and 1). Find a simple expression for the IV estimator in this context.

**Note (addendum).** Mathematical completion (problem hypotheses): For the finite-sample IV estimator $\widehat{\beta}$ in the no-intercept model $Y = Z\beta + e$ using binary instrument $D \in \{0, 1\}$ to be well-defined and finite on the sample $\{(Y_{i}, Z_{i}, D_{i})\}_{i=1}^{n}$, assume $\sum_{i=1}^{n}D_{i}Z_{i} \neq 0$ (which requires in particular that $\sum_{i=1}^{n}D_{i} \ge 1$).

**Note.** Derives the binary-instrument IV formula (compare Definition (12.11 Wald estimator) when an intercept is included). Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3466-3466; manuscript p. 407.

---

### Exercise 12.2

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.2** Take the linear model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid X]=0$. Suppose $\sigma^{2}(x)=\mathbb{E}\left[e^{2} \mid X=x\right]$ is known. Show that the GLS estimator of $\beta$ can be written as an IV estimator using some instrument $Z$. (Find an expression for $Z$.)

**Note (addendum).** Mathematical completion (problem hypotheses): For both the known-variance GLS estimator and the corresponding IV estimator to be well-defined in finite samples (and consistent in population), assume Borel-measurable observations $(Y_{i}, X_{i})_{i=1}^{n}$ with strictly positive conditional error variance $\sigma^{2}(X_{i}) > 0$ $\mathbb{P}$-a.s. (and for all $i = 1, \dots, n$), finite weighted second moments $\mathbb{E}[\Vert X\Vert^{2}/\sigma^{2}(X)] < \infty$ with $\mathbb{E}[XX^{\prime}/\sigma^{2}(X)] > 0$, and nonsingular sample GLS denominator matrix $\sum_{i=1}^{n}\sigma^{-2}(X_{i})X_{i}X_{i}^{\prime} > 0$ ($n \ge k$).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3468-3468; manuscript p. 407.

---

### Exercise 12.3

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.3** Take the linear model $Y=X^{\prime} \beta+e$. Let the OLS estimator for $\beta$ be $\widehat{\beta}$ with OLS residual $\widehat{e}_{i}$. Let the IV estimator for $\beta$ using some instrument $Z$ be $\widetilde{\beta}$ with IV residual $\widetilde{e}_{i}=Y_{i}-X_{i}^{\prime} \widetilde{\beta}$. If $X$ is indeed endogenous, will IV "fit" better than OLS in the sense that $\sum_{i=1}^{n} \widetilde{e}_{i}^{2}<\sum_{i=1}^{n} \widehat{e}_{i}^{2}$, at least in large samples?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\operatorname{dim}(Z) = \operatorname{dim}(X) = k$ with nonsingular sample matrices $\boldsymbol{X}^{\prime}\boldsymbol{X} > 0$ and $\det(\boldsymbol{Z}^{\prime}\boldsymbol{X}) \neq 0$ (so both $\widehat{\beta}$ and $\widetilde{\beta}$ exist uniquely in finite samples), and for the large-sample comparison assume i.i.d. draws $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ satisfying `Assumption 12.1` together with $\mathbb{E}[XX^{\prime}] > 0$ and $\mathbb{E}[Xe] \neq 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3470-3470; manuscript p. 407.

---

### Exercise 12.4

**Depends on:** Definition (12.7 linear reduced form and least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.4** The reduced form between the regressors $X$ and instruments $Z$ takes the form $X=\Gamma^{\prime} Z+u$ where $X$ is $k \times 1$, $Z$ is ${\ell \times 1}$, and $\Gamma$ is $\ell \times k$. The parameter $\Gamma$ is defined by the population moment condition $\mathbb{E}\left[Z u^{\prime}\right]=0$. Show that the method of moments estimator for $\Gamma$ is $\widehat{\Gamma}=\left(\boldsymbol{Z}^{\prime} \boldsymbol{Z}\right)^{-1}\left(\boldsymbol{Z}^{\prime} \boldsymbol{X}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}\Vert Z\Vert^{2} < \infty$, $\mathbb{E}\Vert X\Vert^{2} < \infty$, and $\mathbb{E}[ZZ^{\prime}] > 0$ so the population parameter $\Gamma$ is uniquely defined by $\mathbb{E}[Z(X - \Gamma^{\prime}Z)^{\prime}] = 0$, and assume sample nonsingularity $\boldsymbol{Z}^{\prime}\boldsymbol{Z} = \sum_{i=1}^{n}Z_{i}Z_{i}^{\prime} > 0$ ($n \ge \ell$) so the method of moments estimator $\widehat{\Gamma}$ exists uniquely.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3472-3472; manuscript p. 407.

---

### Exercise 12.5

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators), Definition (12.8 parameter identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.5** In the structural model $Y=X^{\prime} \beta+e$ with $X=\Gamma^{\prime} Z+u$ and $\Gamma$ $\ell \times k$, $\ell \geq k$, we claim that a necessary condition for $\beta$ to be identified (can be recovered from the reduced form) is $\operatorname{rank}(\Gamma)=k$. Explain why this is true. That is, show that if $\operatorname{rank}(\Gamma)<k$ then $\beta$ is not identified.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}\Vert X\Vert^{2} < \infty$, $\mathbb{E}\Vert Z\Vert^{2} < \infty$, instrument exogeneity $\mathbb{E}[Ze] = 0$, reduced-form projection orthogonality $\mathbb{E}[Zu^{\prime}] = 0$, and $\mathbb{E}[ZZ^{\prime}] > 0$, where identification refers to unique recovery of $\beta$ from the reduced-form parameters $(\lambda, \Gamma)$ (without imposing auxiliary parametric restrictions on the joint error covariance of $(e, u)$).

**Note.** Asks for a proof of the necessity of $\operatorname{rank}(\Gamma) = k$ for structural identification in Result (12.8 rank condition and identification of structural parameters from reduced form). Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3474-3474; manuscript p. 407.

---

### Exercise 12.6

**Depends on:** Assumption 12.2, Theorem 12.1, Theorem 12.2, Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.6** For Theorem 12.3 establish that $\widehat{\boldsymbol{V}}_{\beta} \xrightarrow[p]{ } \boldsymbol{V}_{\beta}$.

**Note.** Asks for a proof of the heteroskedasticity-robust covariance matrix consistency $\widehat{\boldsymbol{V}}_\beta \xrightarrow{p} \boldsymbol{V}_\beta$ in Theorem 12.3. Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3476-3476; manuscript p. 407.

---

### Exercise 12.7

**Depends on:** Definition 12.1, Definition (12.12 two-stage least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.7** Take the linear model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid X]=0$ where $X$ and $\beta$ are ${1 \times 1}$.

(a) Show that $\mathbb{E}[X e]=0$ and $\mathbb{E}\left[X^{2} e\right]=0$. Is $Z=\left(\begin{array}{ll}X & X^{2}\end{array}\right)^{\prime}$ a valid instrument for estimation of $\beta$ ?
(b) Define the 2SLS estimator of $\beta$ using $Z$ as an instrument for $X$. How does this differ from OLS?

**Note (addendum).** Mathematical completion (problem hypotheses): For the expectations in part (a) and the 2SLS estimator in part (b) to be well-defined, assume i.i.d. scalar observations $(Y_{i}, X_{i})_{i=1}^{n}$ with finite moments $\mathbb{E}[e^{2}] < \infty$ and $\mathbb{E}[X^{4}] < \infty$ (so $\mathbb{E}\vert Xe\vert < \infty$, $\mathbb{E}\vert X^{2}e\vert \le (\mathbb{E}[X^{4}])^{1/2}(\mathbb{E}[e^{2}])^{1/2} < \infty$, and $\mathbb{E}\Vert Z\Vert^{2} = \mathbb{E}[X^{2} + X^{4}] < \infty$), support of $X$ not concentrated on a two-point set $\{0, c\}$ for any single $c \in \mathbb{R}$ (required for $\mathbb{E}[ZZ^{\prime}] > 0$ with $Z = (X, X^{2})^{\prime}$ in `Definition 12.1`!), and at least two distinct non-zero sample values of $X_{i}$ ($n \ge 2$) so $\boldsymbol{Z}^{\prime}\boldsymbol{Z} > 0$ and $\boldsymbol{X}^{\prime}\boldsymbol{P}_{\boldsymbol{Z}}\boldsymbol{X} > 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3478-3481; manuscript p. 407.

---

### Exercise 12.8

**Depends on:** Definition (12.8 parameter identification), Result (12.8 rank condition and identification of structural parameters from reduced form)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.8** Suppose that price and quantity are determined by the intersection of the linear demand and supply curves

$$
    \begin{aligned}
    \text { Demand: } & Q=a_{0}+a_{1} P+a_{2} Y+e_{1} \cr
    \text { Supply: } & Q=b_{0}+b_{1} P+b_{2} W+e_{2}
    \end{aligned}
$$

where income ($Y$) and wage ($W$) are determined outside the market. In this model are the parameters identified?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume finite second moments of $(Q, P, Y, W, e_{1}, e_{2})$, market-clearing slope non-parallelism $a_{1} \neq b_{1}$, exogenous determination $\mathbb{E}[(1, Y, W)^{\prime}e_{1}] = \mathbb{E}[(1, Y, W)^{\prime}e_{2}] = 0$, positive-definite exogenous second-moment matrix $\mathbb{E}[(1, Y, W)^{\prime}(1, Y, W)] > 0$ (no exact linear collinearity between income $Y$ and wage $W$), and examine identification explicitly in terms of whether the structural shifter coefficients $a_{2}$ and $b_{2}$ are non-zero.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3483-3492; manuscript p. 408.

---

### Exercise 12.9

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.9** Consider the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[e \mid Z]=0$ with $Y$ scalar and $X$ and $Z$ each a $k$ vector. You have a random sample $\left(Y_{i}, X_{i}, Z_{i}: i=1, \ldots, n\right)$.

(a) Assume that $X$ is exogenous in the sense that $\mathbb{E}[e \mid Z, X]=0$. Is the IV estimator $\widehat{\beta}_{\mathrm{iv}}$ unbiased?
(b) Continuing to assume that $X$ is exogenous, find the conditional covariance matrix $\operatorname{var}\left[\widehat{\beta}_{\mathrm{iv}} \mid \boldsymbol{X}, \boldsymbol{Z}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Because finite-sample unconditional moments of $\widehat{\beta}_{\mathrm{iv}}$ may fail to exist (`Theorem 12.7`) and $\boldsymbol{Z}^{\prime}\boldsymbol{X}$ must be invertible, interpret part (a) on the conditioning event $\{\det(\boldsymbol{Z}^{\prime}\boldsymbol{X}) \neq 0\}$ conditional on $(\boldsymbol{X}, \boldsymbol{Z})$ (assuming $\mathbb{E}[\Vert\boldsymbol{e}\Vert \mid \boldsymbol{X}, \boldsymbol{Z}] < \infty$ and joint conditional mean independence $\mathbb{E}[\boldsymbol{e} \mid \boldsymbol{X}, \boldsymbol{Z}] = 0$, which follows from $\mathbb{E}[e_{i} \mid Z_{i}, X_{i}] = 0$ under i.i.d. sampling), and in part (b) assume finite conditional second moments $\mathbb{E}[e_{i}^{2} \mid Z_{i}, X_{i}] = \sigma^{2}(Z_{i}, X_{i}) < \infty$ on $\{\det(\boldsymbol{Z}^{\prime}\boldsymbol{X}) \neq 0\}$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3494-3497; manuscript p. 408.

---

### Exercise 12.10

**Depends on:** Definition (12.28 control function regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.10** Consider the model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    X & =\Gamma^{\prime} Z+u \cr
    \mathbb{E}[Z e] & =0 \cr
    \mathbb{E}\left[Z u^{\prime}\right] & =0
    \end{aligned}
$$

with $Y$ scalar and $X$ and $Z$ each a $k$ vector. You have a random sample $\left(Y_{i}, X_{i}, Z_{i}: i=1, \ldots, n\right)$. Take the control function equation $e=u^{\prime} \gamma+\nu$ with $\mathbb{E}[u \nu]=0$ and assume for simplicity that $u$ is observed. Inserting into the structural equation we find $Y=Z^{\prime} \beta+u^{\prime} \gamma+\nu$. The control function estimator $(\widehat{\beta}, \widehat{\gamma})$ is OLS estimation of this equation.

(a) Show that $\mathbb{E}[X \nu]=0$ (algebraically).
(b) Derive the asymptotic distribution of $(\widehat{\beta}, \widehat{\gamma})$.

**Note (printed slip).** When inserting $e = u'\gamma + \nu$ into $Y = X'\beta + e$, the problem text prints $Y = Z'\beta + u'\gamma + \nu$; read $Y = X'\beta + u'\gamma + \nu$.

**Note (addendum).** Mathematical completion (problem hypotheses): With the corrected regression equation $Y = X^{\prime}\beta + u^{\prime}\gamma + \nu$ (see printed-slip note), assume $\mathbb{E}[Y^{2}], \mathbb{E}\Vert X\Vert^{2}, \mathbb{E}\Vert Z\Vert^{2} < \infty$ and $\mathbb{E}[uu^{\prime}] > 0$ in part (a) (so $\gamma = (\mathbb{E}[uu^{\prime}])^{-1}\mathbb{E}[ue]$ is uniquely defined), and in part (b) assume `Assumption 12.1` ($\ell = k$, $\mathbb{E}[ZZ^{\prime}] > 0$, $\det(\mathbb{E}[ZX^{\prime}]) \neq 0$) strengthened by finite fourth moments $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}\Vert X\Vert^{4} < \infty$, $\mathbb{E}\Vert Z\Vert^{4} < \infty$, $\mathbb{E}[uu^{\prime}] > 0$, and positive-definite score covariance $\mathbb{E}[(X^{\prime}, u^{\prime})^{\prime}(X^{\prime}, u^{\prime})\nu^{2}] > 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3499-3513; manuscript p. 408.

---

### Exercise 12.11

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators), Result (12.8 rank condition and identification of structural parameters from reduced form)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.11** Consider the structural equation

$$
    Y=\beta_{0}+\beta_{1} X+\beta_{2} X^{2}+e \tag{12.93}
$$

with $X \in \mathbb{R}$ treated as endogenous so that $\mathbb{E}[X e] \neq 0$. We have an instrument $Z \in \mathbb{R}$ which satisfies $\mathbb{E}[e \mid Z]=0$ so in particular $\mathbb{E}[e]=0, \mathbb{E}[Z e]=0$ and $\mathbb{E}\left[Z^{2} e\right]=0$.

(a) Should $X^{2}$ be treated as endogenous or exogenous?
(b) Suppose we have a scalar instrument $Z$ which satisfies

$$
    X=\gamma_{0}+\gamma_{1} Z+u \tag{12.94}
$$

with $u$ independent of $Z$ and mean zero.
Consider using $\left(1, Z, Z^{2}\right)$ as instruments. Is this a sufficient number of instruments? Is (12.93) just-identified, over-identified, or under-identified?
(c) Write out the reduced form equation for $X^{2}$. Under what condition on the reduced form parameters (12.94) are the parameters in (12.93) identified?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume finite moments $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}[X^{4}] < \infty$, $\mathbb{E}[Z^{4}] < \infty$, and $\mathbb{E}[u^{4}] < \infty$ (ensuring $X^{2}$ and $Z^{2}$ belong to $L^{2}(\mathbb{P})$ and $\mathbb{E}[Z^{2}e]$ is finite), together with positive definiteness $\mathbb{E}[(1, Z, Z^{2})^{\prime}(1, Z, Z^{2})] > 0$ (equivalently, the support of $Z$ contains at least three distinct points, ruling out a binary instrument $Z \in \{0, 1\}$ where $Z^{2} \equiv Z$!).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3515-3532; manuscript p. 408.

---

### Exercise 12.12

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.12** Consider the structural equation and reduced form

$$
    \begin{aligned}
    Y & =\beta X^{2}+e \cr
    X & =\gamma Z+u \cr
    \mathbb{E}[Z e] & =0 \cr
    \mathbb{E}[Z u] & =0
    \end{aligned}
$$

with $X^{2}$ treated as endogenous so that $\mathbb{E}\left[X^{2} e\right] \neq 0$. For simplicity assume no intercepts. $Y, Z$, and $X$ are scalar. Assume ${\gamma \neq 0}$. Consider the following estimator. First, estimate $\gamma$ by OLS of $X$ on $Z$ and construct the fitted values $\widehat{X}_{i}=\widehat{\gamma} Z_{i}$. Second, estimate $\beta$ by OLS of $Y_{i}$ on $\left(\widehat{X}_{i}\right)^{2}$.

(a) Write out this estimator $\widehat{\beta}$ explicitly as a function of the sample.
(b) Find its probability limit as $n \rightarrow \infty$.
(c) In general, is $\widehat{\beta}$ consistent for $\beta$ ? Is there a reasonable condition under which $\widehat{\beta}$ is consistent?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ with $\mathbb{E}[Z^{4}] < \infty$, $\mathbb{E}[u^{4}] < \infty$ (so $\mathbb{E}[X^{4}] < \infty$), $\mathbb{E}[e^{2}] < \infty$, and $\mathbb{E}[Z^{2}] > 0$ (which implies $\mathbb{E}[Z^{4}] \ge (\mathbb{E}[Z^{2}])^{2} > 0$ by Jensen's inequality and w.p.a.-1 positivity of $\sum_{i=1}^{n}Z_{i}^{2}$ and $\sum_{i=1}^{n}Z_{i}^{4}$, provided $\widehat{\gamma} \neq 0$ w.p.a. 1 under ${\gamma \neq 0}$).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3534-3549; manuscript p. 409.

---

### Exercise 12.13

**Depends on:** Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.13** Consider the structural equation $Y_{1}=Z_{1}^{\prime} \beta_{1}+Y_{2}^{\prime} \beta_{2}+e$ with $\mathbb{E}[Z e]=0$ where $Y_{2}$ is $k_{2} \times 1$ and treated as endogenous. The variables $Z=\left(Z_{1}, Z_{2}\right)$ are treated as exogenous where $Z_{2}$ is $\ell_{2} \times 1$ and $\ell_{2} \geq k_{2}$. You are interested in testing the hypothesis $\mathbb{H}_{0}: \beta_{2}=0$.

Consider the reduced form equation for $Y_{1}$

$$
    Y_{1}=Z_{1}^{\prime} \lambda_{1}+Z_{2}^{\prime} \lambda_{2}+u_{1} . \tag{12.95}
$$

Show how to test $\mathbb{H}_{0}$ using only the OLS estimates of (12.95).

**Hint (unverified, from source exercise, not a proof):**
Hint: This will require an analysis of the reduced form equations and their relation to the structural equation.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y_{1i}, Y_{2i}, Z_{1i}, Z_{2i})_{i=1}^{n}$ with finite fourth moments of $(Y_{1}, Y_{2}, Z)$, $\mathbb{E}[ZZ^{\prime}] > 0$, positive-definite reduced-form score covariance $\mathbb{E}[ZZ^{\prime}u_{1}^{2}] > 0$, and full-rank relevance $\operatorname{rank}(\Gamma_{22}) = k_{2}$ in the first-stage reduced form $Y_{2} = \Gamma_{12}^{\prime}Z_{1} + \Gamma_{22}^{\prime}Z_{2} + u_{2}$ (so that equivalence between $\mathbb{H}_{0} : \beta_{2} = 0$ and the reduced-form restriction holds in both directions).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3551-3559; manuscript p. 409.

---

### Exercise 12.14

**Depends on:** Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.12 two-stage least squares estimator), Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.14** Take the linear instrumental variables equation $Y_{1}=Z_{1}^{\prime} \beta_{1}+Y_{2}^{\prime} \beta_{2}+e$ with $\mathbb{E}[Z e]=0$ where $Z_{1}$ is $k_{1} \times 1, Y_{2}$ is $k_{2} \times 1$, and $Z$ is ${\ell \times 1}$, with $\ell \geq k=k_{1}+k_{2}$. The sample size is $n$. Assume that $\boldsymbol{Q}_{Z Z}=$ $\mathbb{E}\left[Z Z^{\prime}\right]>0$ and $Q_{Z X}=\mathbb{E}\left[Z X^{\prime}\right]$ has full rank $k$.

Suppose that only $\left(Y_{1}, Z_{1}, Z_{2}\right)$ are available and $Y_{2}$ is missing from the dataset.

Consider the 2SLS estimator $\widehat{\beta}_{1}$ of $\beta_{1}$ obtained from the misspecified IV regression of $Y_{1}$ on $Z_{1}$ only, using $Z_{2}$ as an instrument for $Z_{1}$.

(a) Find a stochastic decomposition $\widehat{\beta}_{1}=\beta_{1}+b_{1 n}+r_{1 n}$ where $r_{1 n}$ depends on the error $e$ and $b_{1 n}$ does not depend on the error $e$.
(b) Show that $r_{1 n} \rightarrow_{p} 0$ as $n \rightarrow \infty$.
(c) Find the probability limit of $b_{1 n}$ and $\widehat{\beta}_{1}$ as $n \rightarrow \infty$.
(d) Does $\widehat{\beta}_{1}$ suffer from "omitted variables bias"? Explain. Under what conditions is there no omitted variables bias?
(e) Find the asymptotic distribution as $n \rightarrow \infty$ of $\sqrt{n}\left(\widehat{\beta}_{1}-\beta_{1}-b_{1 n}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): **Omitted dimension and rank conditions for the misspecified regression**: Regressing $Y_{1}$ on $Z_{1} \in \mathbb{R}^{k_{1}}$ by 2SLS using *only* $Z_{2} \in \mathbb{R}^{\ell_{2}}$ as the instrument vector additionally requires **$\ell_{2} \ge k_{1}$** and **$\operatorname{rank}(\mathbb{E}[Z_{2}Z_{1}^{\prime}]) = k_{1}$**—neither of which is implied by the stated assumptions $\ell_{1} + \ell_{2} \ge k_{1} + k_{2}$, $\boldsymbol{Q}_{ZZ} > 0$, and $\operatorname{rank}(\boldsymbol{Q}_{ZX}) = k$ (for instance, if $Z_{1}$ and $Z_{2}$ are uncorrelated, $\mathbb{E}[Z_{2}Z_{1}^{\prime}] = 0$ even when `Assumption 12.1` holds!). Assume further an i.i.d. sample $(Y_{1i}, Y_{2i}, Z_{1i}, Z_{2i})_{i=1}^{n}$ with $\mathbb{E}[Y_{1}^{2}], \mathbb{E}\Vert Y_{2}\Vert^{2}, \mathbb{E}\Vert Z\Vert^{2} < \infty$ in parts (b)–(d), strengthened in part (e) to $\mathbb{E}[Y_{1}^{4}], \mathbb{E}\Vert Y_{2}\Vert^{4}, \mathbb{E}\Vert Z\Vert^{4} < \infty$ and $\mathbb{E}[Z_{2}Z_{2}^{\prime}e^{2}] > 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3563-3573; manuscript p. 409.

---

### Exercise 12.15

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.12 two-stage least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.15** Take the linear instrumental variables equation $Y_{1}=Z \beta_{1}+Y_{2} \beta_{2}+e$ with $\mathbb{E}[e \mid Z]=0$ where both $X$ and $Z$ are scalar ${1 \times 1}$.

(a) Can the coefficients $\left(\beta_{1}, \beta_{2}\right)$ be estimated by 2SLS using $Z$ as an instrument for $Y_{2}$ ?
Why or why not?
(b) Can the coefficients $\left(\beta_{1}, \beta_{2}\right)$ be estimated by 2SLS using $Z$ and $Z^{2}$ as instruments?
(c) For the 2SLS estimator suggested in (b), what is the implicit exclusion restriction?
(d) In (b) what is the implicit assumption about instrument relevance?
[Hint: Write down the implied reduced form equation for $Y_{2}$.]
(e) In a generic application would you be comfortable with the assumptions in (c) and (d)?

**Note (printed slip).** The opening sentence prints 'where both $X$ and $Z$ are scalar ${1 \times 1}$' for the equation $Y_1 = Z\beta_1 + Y_2\beta_2 + e$; read 'where both $Y_2$ and $Z$ are scalar ${1 \times 1}$'.

**Note (addendum).** Mathematical completion (problem hypotheses): With the printed-slip correction ($Y_{2}$ and $Z$ scalar in the no-intercept model $Y_{1} = Z\beta_{1} + Y_{2}\beta_{2} + e$), assume an i.i.d. sample $(Y_{1i}, Y_{2i}, Z_{i})_{i=1}^{n}$ ($n \ge 2$) with $\mathbb{E}[Y_{1}^{2}] < \infty$, $\mathbb{E}[Y_{2}^{2}] < \infty$, $\mathbb{E}[Z^{4}] < \infty$, and for parts (b)–(d) assume the distribution of $Z$ is not supported solely on $\{0, c\}$ for any single constant $c \in \mathbb{R}$ so $\mathbb{E}[(Z, Z^{2})^{\prime}(Z, Z^{2})] > 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3575-3583; manuscript p. 409-410.

---

### Exercise 12.16

**Depends on:** Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators), Theorem 12.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.16** Take a linear equation with endogeneity and a just-identified linear reduced form $Y=$ $X \beta+e$ with $X=\gamma Z+u_{2}$ where both $X$ and $Z$ are scalar ${1 \times 1}$. Assume that $\mathbb{E}[Z e]=0$ and $\mathbb{E}\left[Z u_{2}\right]=0$.

(a) Derive the reduced form equation $Y=Z \lambda+u_{1}$. Show that $\beta=\lambda / \gamma$ if ${\gamma \neq 0}$, and that $\mathbb{E}[Z u]=0$.
(b) Let $\widehat{\lambda}$ denote the OLS estimate from linear regression of $Y$ on $Z$, and let $\widehat{\gamma}$ denote the OLS estimate from linear regression of $X$ on $Z$. Write $\theta=(\lambda, \gamma)^{\prime}$ and let $\widehat{\theta}=(\widehat{\lambda}, \widehat{\gamma})^{\prime}$. Define $u=\left(u_{1}, u_{2}\right)$. Write $\sqrt{n}(\widehat{\theta}-\theta)$ using a single expression as a function of the error $u$.
(c) Show that $\mathbb{E}[Z u]=0$.
(d) Derive the joint asymptotic distribution of $\sqrt{n}(\widehat{\theta}-\theta)$ as $n \rightarrow \infty$. Hint: Define $\Omega_{u}=\mathbb{E}\left[Z^{2} u u^{\prime}\right]$.
(e) Using the previous result and the Delta Method find the asymptotic distribution of the Indirect Least Squares estimator $\widehat{\beta}=\widehat{\lambda} / \widehat{\gamma}$.
(f) Is the answer in (e) the same as the asymptotic distribution of the 2SLS estimator in Theorem 12.2? Hint: Show that $\left(\begin{array}{ll}1 & -\beta\end{array}\right) u=e$ and $\left(\begin{array}{ll}1 & -\beta\end{array}\right) \Omega_{u}\binom{1}{-\beta}=\mathbb{E}\left[Z^{2} e^{2}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ satisfying $\mathbb{E}[Z^{2}] > 0$, finite fourth moments $\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}[X^{4}] < \infty$, $\mathbb{E}[Z^{4}] < \infty$ (ensuring $\Omega_{u} = \mathbb{E}[Z^{2}uu^{\prime}]$ is finite by `Result (Cauchy-Schwarz Inequality B.32)` and `Result (Minkowski's Inequality B.34)`), and $\mathbb{E}[Z^{2}e^{2}] > 0$ (or $\Omega_{u} > 0$) for non-degenerate asymptotic normality in parts (d)–(f).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3585-3592; manuscript p. 410.

---

### Exercise 12.17

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.17** Take the model $Y=X^{\prime} \beta+e$ with $\mathbb{E}[Z e]=0$ and consider the two-stage least squares estimator. The first-stage estimate is least squares of $X$ on $Z$ with least squares fitted values $\widehat{X}$. The second-stage is least squares of $Y$ on $\widehat{X}$ with coefficient estimator $\widehat{\beta}$ and least squares residuals $\widehat{e}_{i}=$ $Y_{i}-\widehat{X}_{i} \widehat{\beta}$. Consider $\widehat{\sigma}^{2}=\frac{1}{n} \sum_{i=1}^{n} \widehat{e}_{i}^{2}$ as an estimator for $\sigma^{2}=\mathbb{E}\left[e_{i}^{2}\right]$. Is this appropriate? If not, propose an alternative estimator.

**Note (printed slip).** The second-stage residual definition prints $\widehat{e}_i = Y_i - \widehat{X}_i \widehat{\beta}$ without a transpose prime on the vector $\widehat{X}_i$; read $\widehat{e}_i = Y_i - \widehat{X}_i' \widehat{\beta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ satisfying `Assumption 12.1` (so $\boldsymbol{Z}^{\prime}\boldsymbol{Z} > 0$ and $\boldsymbol{X}^{\prime}\boldsymbol{P}_{\boldsymbol{Z}}\boldsymbol{X} > 0$ hold w.p.a. 1 and $\sigma^{2} = \mathbb{E}[e_{i}^{2}] < \infty$ is well-defined).

**Note.** Examines consistency of the naive second-stage OLS error-variance estimator analyzed in Result (12.18 invalidity of second-stage OLS residuals and standard errors in 2SLS). Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3594-3594; manuscript p. 410.

---

### Exercise 12.18

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators), Theorem 12.2, Theorem 12.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.18** You have two independent i.i.d. samples ($Y_{1 i}, X_{1 i}, Z_{1 i}: i=1, \ldots, n$) and $\left(Y_{2 i}, X_{2 i}, Z_{2 i}: i=\right.$ $1, \ldots, n)$. The dependent variables $Y_{1}$ and $Y_{2}$ are real-valued. The regressors $X_{1}$ and $X_{2}$ and instruments $Z_{1}$ and $Z_{2}$ are $k$-vectors. The model is standard just-identified linear instrumental variables

$$
    \begin{aligned}
    Y_{1} & =X_{1}^{\prime} \beta_{1}+e_{1} \cr
    \mathbb{E}\left[Z_{1} e_{1}\right] & =0 \cr
    Y_{2} & =X_{2}^{\prime} \beta_{2}+e_{2} \cr
    \mathbb{E}\left[Z_{2} e_{2}\right] & =0 .
    \end{aligned}
$$

For concreteness, sample 1 are women and sample 2 are men. You want to test $\mathbb{H}_{0}: \beta_{1}=\beta_{2}$, that the two samples have the same coefficients.

(a) Develop a test statistic for $\mathbb{H}_{0}$.
(b) Derive the asymptotic distribution of the test statistic.
(c) Describe (in brief) the testing procedure.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume both independent i.i.d. samples $s \in \{1, 2\}$ separately satisfy `Assumption 12.2` with $\ell = k$, namely $\mathbb{E}[Y_{s}^{4}] < \infty$, $\mathbb{E}\Vert X_{s}\Vert^{4} < \infty$, $\mathbb{E}\Vert Z_{s}\Vert^{4} < \infty$, $\mathbb{E}[Z_{s}Z_{s}^{\prime}] > 0$, $\det(\mathbb{E}[Z_{s}X_{s}^{\prime}]) \neq 0$, and $\Omega_{s} = \mathbb{E}[Z_{s}Z_{s}^{\prime}e_{s}^{2}] > 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3596-3611; manuscript p. 410-411.

---

### Exercise 12.19

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.19** You want to use household data to estimate $\beta$ in the model $Y=X \beta+e$ with $X$ scalar and endogenous, using as an instrument the state of residence.

(a) What are the assumptions needed to justify this choice of instrument?
(b) Is the model just identified or overidentified?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the sample spans $S \ge 2$ distinct states of residence with positive population shares, clarify whether an intercept is included in the structural and first-stage equations (if an intercept is included, state of residence is encoded via $S - 1$ non-redundant state dummy excluded instruments alongside ${1}$; if no intercept is included as printed, $S$ mutually exclusive state dummies span the constant), and consider household-level sampling with potential within-state error correlation (`Section 12.25`).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3613-3616; manuscript p. 411.

---

### Exercise 12.20

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.20** The model is $Y=X^{\prime} \beta+e$ with $\mathbb{E}[Z e]=0$. An economist wants to obtain the 2SLS estimates and standard errors for $\beta$. He uses the following steps

- Regresses $X$ on $Z$, obtains the predicted values $\widehat{X}$.
- Regresses $Y$ on $\widehat{X}$, obtains the coefficient estimate $\widehat{\beta}$ and standard error $s(\widehat{\beta})$ from this regression.

Is this correct? Does this produce the 2SLS estimates and standard errors?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y_{i}, X_{i}, Z_{i})_{i=1}^{n}$ satisfying `Assumption 12.2` with finite-sample $\boldsymbol{Z}^{\prime}\boldsymbol{Z} > 0$ and $\operatorname{rank}(\boldsymbol{Z}^{\prime}\boldsymbol{X}) = k$ so both least-squares steps are uniquely defined.

**Note.** Examines two-step OLS computation of 2SLS point estimates and standard errors analyzed in Result (12.18 invalidity of second-stage OLS residuals and standard errors in 2SLS). Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3618-3623; manuscript p. 411.

---

### Exercise 12.21

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.21** In the linear model $Y=X \beta+e$ with $X \in \mathbb{R}$ suppose $\sigma^{2}(x)=\mathbb{E}\left[e^{2} \mid X=x\right]$ is known. Show that the GLS estimator of $\beta$ can be written as an instrumental variables estimator using some instrument $Z$. (Find an expression for $Z$.)

**Note (addendum).** Mathematical completion (problem hypotheses): **Omitted exogeneity hypothesis**: Unlike `Exercise 12.2`, the printed statement of `Exercise 12.21` omits conditional mean independence **$\mathbb{E}[e \mid X] = 0$ $\mathbb{P}$-a.s.**—which is essential so that an instrument constructed as a measurable function of $X$ satisfies $\mathbb{E}[Ze] = 0$! Assume also strictly positive conditional variance $\sigma^{2}(X) > 0$ $\mathbb{P}$-a.s. (and $\sigma^{2}(X_{i}) > 0$ for all $i = 1, \dots, n$), $0 < \mathbb{E}[X^{2}/\sigma^{2}(X)] < \infty$, and $\sum_{i=1}^{n}X_{i}^{2}/\sigma^{2}(X_{i}) > 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3625-3625; manuscript p. 411.

---

### Exercise 12.22

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.12 two-stage least squares estimator), Definition (12.13 limited information maximum likelihood estimator), Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators), Definition (12.28 control function regression), Definition (12.31 Sargan and Basmann overidentification test statistics), Procedure (12.38 Stock-Yogo first-stage F test for weak instruments), Example (Section 12.40 Acemoglu Johnson and Robinson 2001)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.22** You will replicate and extend the work reported in Acemoglu, Johnson, and Robinson (2001). The authors provided an expanded set of controls when they published their 2012 extension and posted the data on the AER website. This dataset is `AJR2001` on the textbook website.

(a) Estimate the OLS regression (12.86), the reduced form regression (12.87), and the 2SLS regression (12.88). (Which point estimate is different by 0.01 from the reported values? This is a common phenomenon in empirical replication).
(b) For the above estimates calculate both homoskedastic and heteroskedastic-robust standard errors. Which were used by the authors (as reported in (12.86)-(12.87)-(12.88)?)
(c) Calculate the 2SLS estimates by the Indirect Least Squares formula. Are they the same?
(d) Calculate the 2SLS estimates by the two-stage approach. Are they the same?
(e) Calculate the 2SLS estimates by the control variable approach. Are they the same?
(f) Acemoglu, Johnson, and Robinson (2001) reported many specifications including alternative regressor controls, for example *latitude* and *africa*. Estimate by least squares the equation for log-GDP adding *latitude* and *africa* as regressors. Does this regression suggest that *latitude* and *africa* are predictive of the level of GDP?
(g) Now estimate the same equation as in (f) but by 2SLS using log(mortality) as an instrument for *risk*. How does the interpretation of the effect of *latitude* and *africa* change?
(h) Return to our baseline model (without including *latitude* and *africa*). The authors' reduced form equation uses log(*mortality*) as the instrument, rather than, say, the level of mortality. Estimate the reduced form for risk with *mortality* as the instrument. (This variable is not provided in the dataset so you need to take the exponential of log(mortality).) Can you explain why the authors preferred the equation with log(*mortality*)?
(i) Try an alternative reduced form including both log(*mortality*) and the square of log(*mortality*). Interpret the results. Re-estimate the structural equation by 2SLS using both log(*mortality*) and its square as instruments. How do the results change?
(j) For the estimates in (i) are the instruments strong or weak using the Stock-Yogo test?
(k) Calculate and interpret a test for exogeneity of the instruments.
(l) Estimate the equation by LIML using the instruments log(*mortality*) and the square of log(*mortality*).

**Referenced equations:**

$$
    \widehat{\log (\mathit{GDP\nobreakspace per\nobreakspace Capita})}=\underset{(0.06)}{0.52} \nobreakspace\mathit{risk} . \tag{12.86}
$$

$$
    \mathit{risk}=\underset{(0.13)}{-0.61} \nobreakspace\log (\mathit{mortality})+\widehat{u} . \tag{12.87}
$$

$$
    \widehat{\log (\mathit{GDP\nobreakspace per\nobreakspace Capita})}=\underset{(0.16)}{0.94} \nobreakspace\mathit{risk} . \tag{12.88}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In replicating (12.86)–(12.88) on `AJR2001` ($n = 64$), include an intercept in every OLS, reduced-form, 2SLS, LIML, and control-function specification (intercepts are suppressed from the printed displays (12.86)–(12.88), see `Example (Section 12.42 Programming)`), and in part (k) note that 'a test for exogeneity of the instruments' refers to the overidentification test (`Section 12.31`) applied to the overidentified specification of part (i) ($\ell_{2} = 2 > k_{2} = 1$).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3627-3640; manuscript p. 411-412.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369)

---

### Exercise 12.23

**Depends on:** Procedure (12.23 pairs bootstrap for 2SLS), Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions), Example (Section 12.40 Acemoglu Johnson and Robinson 2001), Exercise 12.22

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.23** In Exercise 12.22 you extended the work reported in Acemoglu, Johnson, and Robinson (2001). Consider the 2SLS regression (12.88). Compute the standard errors both by the asymptotic formula and by the bootstrap using a large number $(10,000)$ of bootstrap replications. Re-calculate the bootstrap standard errors. Comment on the reliability of bootstrap standard errors for IV regression.

**Referenced equations:**

$$
    \widehat{\log (\mathit{GDP\nobreakspace per\nobreakspace Capita})}=\underset{(0.16)}{0.94} \nobreakspace\mathit{risk} . \tag{12.88}
$$

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3642-3642; manuscript p. 412.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369)

---

### Exercise 12.24

**Depends on:** Example (Section 12.6 College Proximity), Example (12.9 Card college proximity IV and reduced form estimates), Definition (12.12 two-stage least squares estimator), Example (12.12 Card college proximity 2SLS estimates), Definition (12.13 limited information maximum likelihood estimator), Theorem 12.14, Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.24** You will replicate and extend the work reported in the chapter relating to Card (1995). The data is from the author's website and is posted as `Card1995`. The model we focus on is labeled 2SLS(a) in Table 12.1 which uses *public* and *private* as instruments for *edu*. The variables you will need for this exercise include *lwage76*, *ed76*, *age76*, *smsa76r*, *reg76r*, *nearc2*, *nearc4*, *nearc4a*, *nearc4b*. See the description file for definitions. Experience is not in the dataset, so needs to be generated as *age*$-$*edu*$-$6.

(a) First, replicate the reduced form regression presented in the final column of Table 12.2, and the 2SLS regression described above (using *public* and *private* as instruments for *edu*) to verify that you have the same variable defintions.
(b) Try a different reduced form model. The variable *nearc2* means "grew up near a 2-year college". See if adding it to the reduced form equation is useful.
(c) Try more interactions in the reduced form. Create the interactions _nearc4a*age76_ and _nearc4a*age76_${}^{2}/100$, and add them to the reduced form equation. Estimate this by least squares. Interpret the coefficients on the two new variables.
(d) Estimate the structural equation by 2SLS using the expanded instrument set \{_nearc4a_, _nearc4b_, _nearc4a*age76_, _nearc4a*age76_${}^{2} / 100$\}.
What is the impact on the structural estimate of the return to schooling?
(e) Using the Stock-Yogo test are the instruments strong or weak?
(f) Test the hypothesis that *edu* is exogenous for the structural return to schooling.
(g) Re-estimate the last equation by LIML. Do the results change meaningfully?

**Note (addendum).** Mathematical completion (problem hypotheses): To match the sample and variable definitions of `Table 12.1` and `Table 12.2` (`Example (Section 12.42 Programming)`), drop observations with missing `lwage76` (leaving $n = 3{,}010$), include `black` alongside `exp`, `exp2` (`= exp^2 / 100`), `reg76r` (`south`), `smsa76r` (`urban`), and an intercept as included exogenous regressors, and map `public` = `nearc4a` and `private` = `nearc4b`.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3644-3653; manuscript p. 412.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

### Exercise 12.25

**Depends on:** Example (Section 12.6 College Proximity), Procedure (12.23 pairs bootstrap for 2SLS), Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions), Exercise 12.24

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.25** In Exercise 12.24 you extended the work reported in Card (1995). Now, estimate the IV equation corresponding to the IV(a) column of Table 12.1 which is the baseline specification considered in Card. Use the bootstrap to calculate a BC percentile confidence interval. In this example should we also report the bootstrap standard error?

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3655-3655; manuscript p. 412.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

### Exercise 12.26

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.13 limited information maximum likelihood estimator), Procedure (12.38 Stock-Yogo first-stage F test for weak instruments), Example (Section 12.41 Angrist and Krueger 1991)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.26** You will extend Angrist and Krueger (1991) using the data file `AK1991` on the textbook website.. Their Table VIII reports estimates of an analog of (12.90) for the subsample of 26,913 Black men. Use this sub-sample for the following analysis.

(a) Estimate an equation which is identical in form to (12.90) with the same additional regressors (year-of-birth, region-of-residence, and state-of-birth dummy variables) and 180 excluded instrumental variables (the interactions of quarter-of-birth times year-of-birth dummy variables and quarter-of-birth times state-of-birth interactions) but use the subsample of Black men. One regressor must be omitted to achieve identification. Which variable is this?
(b) Estimate the reduced form for the above equation by least squares. Calculate the $F$ statistic for the excluded instruments. What do you conclude about the strength of the instruments?
(c) Repeat, estimating the reduced form for the analog of (12.89) which has 30 excluded instrumental variables and does not include the state-of-birth dummy variables in the regression. What do you conclude about the strength of the instruments?
(d) Repeat, estimating the reduced form for the analog of (12.92) which has only 3 excluded instrumental variables. Are the instruments sufficiently strong for 2SLS estimation? For LIML estimation?
(e) Estimate the structural wage equation using what you believe is the most appropriate set of regressors, instruments, and the most appropriate estimation method. What is the estimated return to education (for the subsample of Black men) and its standard error? Without doing a formal hypothesis test, do these results (or in which way?) appear meaningfully different from the results for the full sample?

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.009)}{0.083} \nobreakspace\mathit{edu}-\underset{(0.011)}{0.233} \nobreakspace\mathit{Black}+\underset{(0.009)}{0.151} \nobreakspace\mathit{urban}+\underset{(0.004)}{0.244} \nobreakspace\mathit{married} . \tag{12.90}
$$

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.016)}{0.081} \nobreakspace\mathit{edu}-\underset{(0.026)}{0.230} \nobreakspace\mathit{Black}+\underset{(0.017)}{0.158} \nobreakspace\mathit{urban}+\underset{(0.005)}{0.244} \nobreakspace\mathit{married} \tag{12.89}
$$

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.021)}{0.099} \nobreakspace\mathit{edu}-\underset{(0.033)}{0.201} \nobreakspace\mathit{Black}+\underset{(0.022)}{0.139} \nobreakspace\mathit{urban}+\underset{(0.006)}{0.240} \nobreakspace\mathit{married} . \tag{12.92}
$$

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3657-3663; manuscript p. 412-413.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1991): “Does compulsory school attendance affect schooling and earnings?” *Quarterly Journal of Economics*, 106, 979-1014. · [DOI 10.2307/2937954](https://doi.org/10.2307/2937954)

---

### Exercise 12.27

**Depends on:** Procedure (12.23 pairs bootstrap for 2SLS), Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions), Example (Section 12.41 Angrist and Krueger 1991), Exercise 12.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.27** In Exercise 12.26 you extended the work reported in Angrist and Krueger (1991) by estimating wage equations for the subsample of Black men. Re-estimate equation (12.92) for this group using as instruments only the three quarter-of-birth dummy variables. Calculate the standard error for the return to education by asymptotic and bootstrap methods. Calculate a BC percentile interval. In this application of 2SLS is it appropriate to report the bootstrap standard error?

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.021)}{0.099} \nobreakspace\mathit{edu}-\underset{(0.033)}{0.201} \nobreakspace\mathit{Black}+\underset{(0.022)}{0.139} \nobreakspace\mathit{urban}+\underset{(0.006)}{0.240} \nobreakspace\mathit{married} . \tag{12.92}
$$

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3665-3665; manuscript p. 413.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1991): “Does compulsory school attendance affect schooling and earnings?” *Quarterly Journal of Economics*, 106, 979-1014. · [DOI 10.2307/2937954](https://doi.org/10.2307/2937954)
