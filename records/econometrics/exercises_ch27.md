<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch27.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 11 entries (11 Exercise); 11 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 27.1

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.2 truncated distribution), Definition (27.3 inverse Mills ratio), hansen_2022_probabilitystatistics :: Theorem 5.7, hansen_2022_probabilitystatistics :: Theorem 5.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.1 Derive (27.2) and (27.3).

**Referenced equations:**

$$
    \begin{aligned}
    m^{\ast}(X) & =𝔼\left[Y^{\ast} \mid X\right]=X^{\prime} \beta, \cr
    m(X) & =𝔼[Y \mid X]=X^{\prime} \beta \Phi\left(\frac{X^{\prime} \beta}{\sigma}\right)+\sigma \phi\left(\frac{X^{\prime} \beta}{\sigma}\right)  \qquad (27.2)
    \end{aligned}
$$

$$
    \begin{aligned}
    m^{{\char"23}}(X) & =𝔼\left[Y^{{\char"23}} \mid X\right]=X^{\prime} \beta+\sigma \lambda\left(\frac{X^{\prime} \beta}{\sigma}\right) . \qquad (27.3)
    \end{aligned}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use Theorems 5.7 and 5.8 of *Probability and Statistics for Economists*.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\sigma \gt 0}$ in the Tobit model (27.1) so that the standardized index $X'\beta/\sigma$ is finite and the conditioning event $\lbrace Y \gt 0\rbrace = \lbrace Y^{\ast} \gt 0\rbrace$ for $Y^{{\char"23}}$ in (27.3) has strictly positive conditional probability $ℙ[Y^{\ast} \gt 0 \mid X] = \Phi(X'\beta/\sigma) \gt 0$ for every $X \in ℝ^{k}$.

**Note.** Asks for a derivation of equations (27.2) and (27.3) in Result (27.3 censored and truncated conditional means). Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 574-574; manuscript p. 867.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Exercise 27.2

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.2 Take the model

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    e & \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    Y & =\left\lbrace\begin{array}{cc}
    Y^{\ast} & \text { if } Y^{\ast} \leq \tau \cr
    \text { missing } & \text { if } Y^{\ast}\gt\tau
    \end{array} .\right.
    \end{aligned}
$$

In this model, we say that $Y$ is capped from above. Suppose you regress $Y$ on $X$. Is OLS consistent for $\beta$ ? Describe the nature of the effect of the mis-measured observation on the OLS estimator.

**Note (printed slip).** The display prints $\text{'}\text{missing}$ if $Y^{\ast} \gt \tau$' (truncation from above), whereas the text calls $Y$ 'capped from above' and refers to 'the mis-measured observation' (censoring/top-coding from above, $\text{'}\tau$ if $Y^{\ast} \gt \tau$').

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}^{\ast}, X _ {i}) _ {i=1}^{n}$ with conditional normality $e _ {i} \mid X _ {i} \sim \mathrm{N}(0, \sigma^{2})$ (i.e., $e _ {i} \perp X _ {i}$, omitted in the unconditional display $e \sim \mathrm{N}(0, \sigma^{2}){}$), ${\sigma \gt 0}$, $𝔼\Vert X\Vert^{2} \lt \infty$, and positive-definite regressor second-moment matrix ($𝔼[XX'] \gt 0$ under upper censoring $Y = \min(Y^{\ast}, \tau)$ as described in the prose, or $ℙ[Y^{\ast} \le \tau] \gt 0$ and $𝔼[XX' \mid Y^{\ast} \le \tau] \gt 0$ under upper truncation as printed in the display; include an intercept in $X$ when distinguishing slope bias from intercept shift).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 577-590; manuscript p. 867.

---

### Exercise 27.3

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.3 Take the model

$$
    \begin{aligned}
    & Y=X^{\prime} \beta+e \cr
    & e \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) .
    \end{aligned}
$$

Let $\widehat{\beta}$ denote the OLS estimator for $\beta$ based on an available sample.

(a) Suppose that an observation is in the sample only if $X _ {1}\gt0$ where $X _ {1}$ is an element of $X$. Is $\widehat{\beta}$ consistent for $\beta$ ? Obtain an expression for its probability limit.
(b) Suppose that an observation is in the sample only if $Y\gt0$. Is $\widehat{\beta}$ consistent for $\widehat{\beta}$ ? Obtain an expression for its probability limit.

**Note (printed slip).** Part (b) prints 'Is $\widehat{\beta}$ consistent for $\widehat{\beta}$ ?'; read 'Is $\widehat{\beta}$ consistent for $\beta$ ?'.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. draws $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with conditional normality $e _ {i} \mid X _ {i} \sim \mathrm{N}(0, \sigma^{2})$ (equivalently $e _ {i} \perp X _ {i}$, omitted from the display $e \sim \mathrm{N}(0, \sigma^{2}){}$), ${\sigma \gt 0}$, and $𝔼\Vert X\Vert^{2} \lt \infty$; in addition, assume $ℙ[X _ {1} \gt 0] \gt 0$ and $𝔼[XX' \mid X _ {1} \gt 0] \gt 0$ in part (a), and $ℙ[Y \gt 0] \gt 0$ and $𝔼[XX' \mid Y \gt 0] \gt 0$ in part (b) so that the selected-sample OLS estimators exist w.p.a. 1 and possess well-defined probability limits.

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 592-604; manuscript p. 867.

---

### Exercise 27.4

**Depends on:** Definition (27.2 Tobit regression model), Result (27.3 censored and truncated conditional means)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.4 For the censored conditional mean (27.2) propose a NLLS estimator of $(\beta, \sigma)$.

**Referenced equations:**

$$
    \begin{aligned}
    m^{\ast}(X) & =𝔼\left[Y^{\ast} \mid X\right]=X^{\prime} \beta, \cr
    m(X) & =𝔼[Y \mid X]=X^{\prime} \beta \Phi\left(\frac{X^{\prime} \beta}{\sigma}\right)+\sigma \phi\left(\frac{X^{\prime} \beta}{\sigma}\right)  \qquad (27.2)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Restrict the parameter space to $(\beta, \sigma) \in \Theta \subset ℝ^{k} \times (0, \infty)$ (e.g., compact $\Theta$ with $\sigma \ge \underline{\sigma} \gt 0$ so $X'\beta/\sigma$ is everywhere defined), and assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ from (27.1) with $𝔼\Vert X\Vert^{2} \lt \infty$ and non-degenerate index variation $\mathop{\mathrm{var}}\nolimits(X'\beta _ {0}) \gt 0$ such that the $(k + 1) \times 1$ conditional-mean gradient $\nabla _ {(\beta', \sigma)'}m(X; \beta _ {0}, \sigma _ {0})$ has positive-definite second-moment matrix (if $X$ contains an intercept and all slope coefficients vanish, $m(X; \beta, \sigma)$ is constant and $(\beta _ {0}, \sigma _ {0})$ is not separately identified from the conditional mean alone).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 606-606; manuscript p. 867.

---

### Exercise 27.5

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.2 truncated distribution), Definition (27.3 inverse Mills ratio), Result (27.3 censored and truncated conditional means)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.5 For the truncated conditional mean (27.3) propose a NLLS estimator of $(\beta, \sigma)$.

**Referenced equations:**

$$
    \begin{aligned}
    m^{{\char"23}}(X) & =𝔼\left[Y^{{\char"23}} \mid X\right]=X^{\prime} \beta+\sigma \lambda\left(\frac{X^{\prime} \beta}{\sigma}\right) . \qquad (27.3)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Estimation is performed on the uncensored subsample $\lbrace i \le n : Y _ {i} \gt 0\rbrace$; assume $(\beta, \sigma) \in \Theta \subset ℝ^{k} \times (0, \infty)$ (with $\sigma \ge \underline{\sigma} \gt 0$), i.i.d. draws from (27.1) with $ℙ[Y \gt 0] \gt 0$ and $𝔼\Vert X\Vert^{2} \lt \infty$, and non-constant index variation $\mathop{\mathrm{var}}\nolimits(X'\beta _ {0} \mid Y \gt 0) \gt 0$ such that the $(k + 1) \times 1$ gradient $\nabla _ {(\beta', \sigma)'}m^{{\char"23}}(X; \beta _ {0}, \sigma _ {0})$ has positive-definite second-moment matrix conditional on $Y \gt 0$ (again excluding zero slopes when $X$ includes an intercept, where $m^{{\char"23}}(X; \beta, \sigma)$ reduces to a single constant).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 608-608; manuscript p. 867.

---

### Exercise 27.6

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.6 A latent variable $Y^{\ast}$ is generated by

$$
    \begin{gathered}
    Y^{\ast}=\beta _ {0}+X \beta _ {1}+e \cr
    e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}(X)\right) \cr
    \sigma^{2}(X)=\gamma _ {0}+X^{2} \gamma _ {1} \cr
    Y=\max \left(Y^{\ast}, 0\right) .
    \end{gathered}
$$

where $X$ is scalar. Assume $\gamma _ {0}\gt0$ and $\gamma _ {1}\gt0$. The parameters are $\beta, \gamma _ {0}, \gamma _ {1}$. Find the log-likelihood function for the conditional distribution of $Y$ given $X$.

**Note (addendum).** Mathematical completion (problem hypotheses): Write $\beta = (\beta _ {0}, \beta _ {1})' \in ℝ^{2}$ and assume an i.i.d. sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ (or conditional independence of $Y _ {1}, \dots, Y _ {n}$ given $X _ {1}, \dots, X _ {n}$); the restriction $\gamma _ {0} \gt 0$ and $\gamma _ {1} \gt 0$ (more generally $\gamma _ {1} \ge 0$) ensures $\sigma^{2}(x) = \gamma _ {0} + x^{2}\gamma _ {1} \ge \gamma _ {0} \gt 0$ for all $x \in ℝ$, and the conditional density of $Y _ {i} \mid X _ {i}$ is taken with respect to the mixed dominating measure $\delta _ {0} + \lambda\vert _ {(0, \infty)}$ on $[0, \infty)$ as in `Definition (27.5 Tobit maximum likelihood estimator)`.

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 610-621; manuscript p. 868.

---

### Exercise 27.7

**Depends on:** Definition (27.3 inverse Mills ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.7 Take the model

$$
    \begin{aligned}
    S & =\mathbb{1}\left\lbrace X^{\prime} \gamma+u\gt0\right\rbrace \cr
    Y & =\left\lbrace\begin{array}{cc}
    X^{\prime} \beta+e & \text { if } S=1 \cr
    \text { missing } & \text { if } S=0
    \end{array}\right. \cr
    \binom{e}{u} & \sim \mathrm{\nobreakspace N}\left(0,\left(\begin{array}{cc}
    \sigma^{2} & \sigma _ {21} \cr
    \sigma _ {21} & 1
    \end{array}\right)\right)
    \end{aligned}
$$

Show $𝔼[Y \mid X, S=1]=X^{\prime} \beta+\sigma _ {21} \lambda\left(X^{\prime} \gamma\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): The displayed bivariate normal error distribution must hold conditionally on $X$,

$$
    (e, u)' \mid X \sim \mathrm{N}\bigl(0, \begin{pmatrix} \sigma^{2} & \sigma _ {21} \cr \sigma _ {21} & 1 \end{pmatrix}\bigr)
$$

(i.e., $(e, u)$ independent of $X$, omitted in the display), together with the covariance positive-semidefiniteness constraint $\sigma^{2} \ge \sigma _ {21}^{2}$.

**Note.** Establishes the normal-selection conditional expectation cited in Result (27.9 sample selection CEF under normal selection error). Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 623-639; manuscript p. 868.

---

### Exercise 27.8

**Depends on:** Definition (27.3 inverse Mills ratio), Definition (27.10 Heckman sample selection model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.8 Show (27.7).

**Referenced equations:**

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+\sigma _ {21} \lambda\left(Z^{\prime} \gamma\right) \qquad (27.7)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Inheriting `Definition (27.10 Heckman sample selection model)`, assume that the bivariate normal error specification holds conditionally on $(X, Z)$, namely

$$
    (e, u)' \mid (X, Z) \sim \mathrm{N}\bigl(0, \begin{pmatrix} \sigma^{2} & \sigma _ {21} \cr \sigma _ {21} & 1 \end{pmatrix}\bigr)
$$

(equivalently $(e, u) \perp (X, Z){}$), with $\sigma^{2} \ge \sigma _ {21}^{2}$.

**Note.** Asks for a proof of equation (27.7) in Result (27.10 selected sample CEF in Heckman model). Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 641-641; manuscript p. 868.

---

### Exercise 27.9

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.2 truncated distribution), Definition (27.5 Tobit maximum likelihood estimator), Definition (27.7 censored least absolute deviations estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.9 Take the `CHJ2004` dataset. The variables *tinkind* and *income* are household transfers received in-kind and household income, respectively. Divide both variables by 1000 to standardize. Create the regressor *Dincome*=(*income*$\text{-1)}\times \mathbb{1}\lbrace\mathit{income}\gt1\rbrace$.

(a) Estimate a linear regression of *tinkind* on *income* and *Dincome*. Interpret the results.
(b) Calculate the percentage of censored observations (the percentage for which *tinkind* $=0$. Do you expect censoring bias to be a problem in this example?
(c) Suppose you try and fix the problem by omitting the censored observations. Estimate the regression on the subsample of observations for which *tinkind* ${\gt 0}$.
(d) Estimate a Tobit regression of of *tinkind* on *income* and *Dincome*.
(e) Estimate the same regression using CLAD.
(f) Interpret and explain the differences between your results in (a)-(e).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 643-650; manuscript p. 868.

---

### Exercise 27.10

**Depends on:** Definition (27.5 Tobit maximum likelihood estimator), Definition (27.7 censored least absolute deviations estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.10 Take the `cps09mar` dataset and the subsample of individuals with at least 12 years of education. Create *wage*=*earnings*/(*hours*$\times$*weeks*) and *lwage*=log(*wage*).

(a) Estimate a linear regression of *lwage* on *education* and *education*^2. Interpret the results.
(b) Suppose the wage data had been capped about &#8203;\$30/hour. Create a variable *cwage* which is *lwage* capped at 3.4. Estimate a linear regression of *cwage* on *education* and *education*^2. How would you interpret these results if you were unaware that the dependent variable was capped?
(c) Suppose you try and fix the problem by omitting the capped observations. Estimate the regression on the subsample of observations for which *cwage* is less than 3.4.
(d) Estimate a Tobit regression of *cwage* on *education* and *education*^2 with upper censoring at 3.4.
(e) Estimate the same regression using CLAD. You may need to impose an upper censoring of 3.3.
(f) Interpret and explain the differences between your results in (a)-(e).

**Note (addendum).** Mathematical completion (problem hypotheses): Include an intercept alongside $\mathit{education}$ and $\mathit{education}^{2}$ in all specifications; in parts (d)–(e), upper censoring $Y = \min(Y^{\ast}, c)$ at $c = 3.4$ (or $c = 3.3$) maps to the lower-censored-at-zero estimators of `Definition (27.5 Tobit maximum likelihood estimator)` and `Definition (27.7 censored least absolute deviations estimator)` via the reflection $c - Y = \max(c - Y^{\ast}, 0)$, and CLAD identification in part (e) requires the uncensored regressor matrix $𝔼[\mathbb{1}\lbrace X'\beta \lt c\rbrace XX']$ to have full rank ${3}$ across observed education levels.

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 652-659; manuscript p. 868-869.

---

### Exercise 27.11

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.2 truncated distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.11 Take the `DDK2011` dataset. Create a variable *testscore* which is *totalscore* standardized to have mean zero and variance one. The variable *tracking* is a dummy indicating that the students were tracked (separated by initial test score). The varible *percentile* is the student's percentile in the initial distribution. For the following regressions cluster by school.

(a) Estimate a linear regression of *testscore* on *tracking*, *percentile*, and *percentile*^2. Interpret the results.
(b) Suppose the scores were censored from below. Create a variable *ctest* which is *testscore* censored at 0. Estimate a linear regression of *ctest* on *tracking*, *percentile*, and *percentile*^2. How would you interpret these results if you were unaware that the dependent variable was censored?
(c) Suppose you try and fix the problem by omitting the censored observations. Estimate the regression on the subsample of observations for which *ctest* is positive.
(d) Interpret and explain the differences between your results in (a), (b), and (c).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 661-666; manuscript p. 869.
