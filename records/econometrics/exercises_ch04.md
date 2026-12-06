<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch04.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 26 entries (26 Exercise); 26 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 4.1

**Depends on:** Definition 4.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.1** For some integer $k$, set $\mu _ {k}=𝔼\left[Y^{k}\right]$.

(a) Construct an estimator $\widehat{\mu} _ {k}$ for $\mu _ {k}$.

(b) Show that $\widehat{\mu} _ {k}$ is unbiased for $\mu _ {k}$.

(c) Calculate the variance of $\widehat{\mu} _ {k}$, say $\mathop{\mathrm{var}}\nolimits\left[\widehat{\mu} _ {k}\right]$. What assumption is needed for $\mathop{\mathrm{var}}\nolimits\left[\widehat{\mu} _ {k}\right]$ to be finite?

(d) Propose an estimator of $\mathop{\mathrm{var}}\nolimits\left[\widehat{\mu} _ {k}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. random sample $Y _ {1}, \dots, Y _ {n}$ (`Assumption 4.1`) with $n \ge 1$ ($n \ge 2$ for an unbiased variance estimator in part (d)), positive integer $k \ge 1$, and $𝔼\vert Y\vert^{k} \lt \infty$ so that $\mu _ {k} = 𝔼[Y^{k}] \in ℝ$ is finite in parts (a)–(b).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1748-1756; manuscript p. 134.

---

### Exercise 4.2

**Depends on:** Assumption 4.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.2** Calculate $𝔼\left[(\bar{Y}-\mu)^{3}\right]$, the skewness of $\bar{Y}$. Under what condition is it zero?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge 1$ and $𝔼\vert Y\vert^{3} \lt \infty$ under `Assumption 4.1` so that $\mu = 𝔼[Y]$ and the third central moment $𝔼[(\bar{Y} - \mu)^{3}]$ exist and are finite (note the exercise calls the unstandardized third central moment $𝔼[(\bar{Y} - \mu)^{3}]$ 'skewness', whereas standardized skewness divides by $(\mathop{\mathrm{var}}\nolimits[\bar{Y}])^{3/2}$ and additionally requires $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1758-1758; manuscript p. 134.

---

### Exercise 4.3

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.3** Explain the difference between $\bar{Y}$ and $\mu$. Explain the difference between $n^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}$ and $𝔼\left[X _ {i} X _ {i}^{\prime}\right]$.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1760-1760; manuscript p. 134.

---

### Exercise 4.4

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.4** True or False. If $Y=X^{\prime} \beta+e, X \in ℝ, 𝔼[e \mid X]=0$, and $\widehat{e} _ {i}$ is the OLS residual from the regression of $Y _ {i}$ on $X _ {i}$, then $\sum _ {i=1}^{n} X _ {i}^{2} \widehat{e} _ {i}=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of the OLS residuals $\widehat{e} _ {i}$ from regressing $Y _ {i}$ on scalar $X _ {i}$ ($i = 1, \dots, n$) requires $\sum _ {i=1}^{n}X _ {i}^{2} \gt 0$ ($n \ge 1$, or $\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{2} \gt 0$ with $n \ge 2$ if an intercept is included).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1762-1762; manuscript p. 134.

---

### Exercise 4.5

**Depends on:** Definition (4.9 generalized linear regression covariance model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.5** Prove (4.20) and (4.21).

**Referenced equations:**

$$
    \begin{gathered}
    𝔼[\widehat{\beta} \mid 𝑿]=\beta  \qquad (4.20)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} \Sigma 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.21)
    \end{gathered}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event (so $(𝑿'𝑿)^{-1}$ exists), together with (4.17)–(4.19) for $0 \le \sigma^{2} \lt \infty$ and $\sigma(𝑿)$-measurable symmetric $\Sigma \ge 𝟎$ satisfying $\mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$ a.s.

**Note.** Asks for a proof of the two OLS moment formulas (4.20) and (4.21). Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1764-1764; manuscript p. 134.

---

### Exercise 4.6

**Depends on:** Definition (4.8 linear estimator), Definition (4.9 generalized linear regression covariance model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.6** Prove Theorem 4.5 under the restriction to linear estimators.

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $0 \le \sigma^{2} \lt \infty$, and $\sigma(𝑿)$-measurable symmetric positive definite $\Sigma \gt 𝟎$ in (4.17)–(4.19), with linear estimators $\widetilde{\beta} = 𝑨(𝑿)'𝒀$ ($𝑨(𝑿) \in ℝ^{n \times k}$ $\sigma(𝑿)$-measurable) required to satisfy $𝔼[\widetilde{\beta} \mid 𝑿] = \beta$ for all $\beta \in ℝ^{k}$.

**Note.** Asks for a proof of Theorem 4.5 for linear estimators. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1766-1766; manuscript p. 134.

---

### Exercise 4.7

**Depends on:** Definition (4.9 generalized least squares estimator), Definition (4.9 generalized linear regression covariance model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.7** Let $\widetilde{\beta}$ be the GLS estimator (4.22) under the assumptions (4.18) and (4.19). Assume that $\Sigma$ is known and $\sigma^{2}$ is fdunknown. Define the residual vector $\widetilde{𝒆}=𝒀-𝑿 \widetilde{\beta}$, and an estimator for $\sigma^{2}$

$$
    \widetilde{\sigma}^{2}=\frac{1}{n-k} \widetilde{𝒆}^{\prime} \Sigma^{-1} \widetilde{𝒆} .
$$

(a) Show (4.23).

(b) Show (4.24).

(c) Prove that $\widetilde{𝒆}=𝑴 _ {1} 𝒆$, where $𝑴 _ {1}=𝑰-𝑿\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1}$.

(d) Prove that $𝑴 _ {1}^{\prime} \Sigma^{-1} 𝑴 _ {1}=\Sigma^{-1}-\Sigma^{-1} 𝑿\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1}$.

(e) Find $𝔼\left[\widetilde{\sigma}^{2} \mid 𝑿\right]$.

(f) Is $\widetilde{\sigma}^{2}$ a reasonable estimator for $\sigma^{2}$ ?

**Referenced equations:**

$$
    \begin{aligned}
    \widetilde{\beta} _ {\text {gls }} & =\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}\right)^{-1} \widetilde{𝑿}^{\prime} \widetilde{𝒀} \cr
    & =\left(\left(\Sigma^{-1 / 2} 𝑿\right)^{\prime}\left(\Sigma^{-1 / 2} 𝑿\right)\right)^{-1}\left(\Sigma^{-1 / 2} 𝑿\right)^{\prime}\left(\Sigma^{-1 / 2} 𝒀\right) \cr
    & =\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1} 𝒀 . \qquad (4.22)
    \end{aligned}
$$

$$
    \begin{gathered}
    𝔼[𝒆 \mid 𝑿]=0  \qquad (4.18)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]=\Sigma \sigma^{2} \qquad (4.19)
    \end{gathered}
$$

$$
    \begin{gathered}
    𝔼\left[\widetilde{\beta} _ {\text {gls }} \mid 𝑿\right]=\beta  \qquad (4.23)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {gls }} \mid 𝑿\right]=\sigma^{2}\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} . \qquad (4.24)
    \end{gathered}
$$

**Note (printed slip).** The exercise prints “σ² is fdunknown”. Read “σ² is unknown”.

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $\widetilde{\beta} _ {\mathrm{gls}}$ and $\widetilde{\sigma}^{2} = (n - k)^{-1}\widetilde{𝒆}'\Sigma^{-1}\widetilde{𝒆}$ requires **strict** degrees-of-freedom inequality $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $\sigma^{2} \in (0, \infty)$, and known $\sigma(𝑿)$-measurable symmetric positive definite $\Sigma \gt 𝟎$.

**Note.** Parts (a) and (b) ask for a proof of the two GLS moment formulas. Parts (c)–(f) concern the residuals and the scale estimator. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1768-1784; manuscript p. 134-135.

---

### Exercise 4.8

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.8** Let $\left(Y _ {i}, X _ {i}\right)$ be a random sample with $𝔼[Y \mid X]=X^{\prime} \beta$. Consider the **Weighted Least Squares** (WLS) estimator $\widetilde{\beta} _ {\text {wls }}=\left(𝑿^{\prime} 𝑾 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑾 𝒀\right)$ where $𝑾=\mathop{\mathrm{diag}}\nolimits\left(w _ {1}, \ldots, w _ {n}\right)$ and $w _ {i}=X _ {j i}^{-2}$, where $X _ {j i}$ is one of the $X _ {i}$.

(a) In which contexts would $\widetilde{\beta} _ {\text {wls }}$ be a good estimator?

(b) Using your intuition, in which situations do you expect $\widetilde{\beta} _ {\text {wls }}$ to perform better than OLS?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $w _ {i} = X _ {j i}^{-2}$ and $\widetilde{\beta} _ {\mathrm{wls}} = (𝑿'𝑾𝑿)^{-1}(𝑿'𝑾𝒀)$ requires $n \ge k \ge 1$, $ℙ(X _ {ji} \ne 0) = 1$ (preventing division by zero in $w _ {i}$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event (which ensures $𝑿'𝑾𝑿 \gt 𝟎$ since $w _ {i} \gt 0$), and $𝔼[Y^{2} \mid X] \lt \infty$ a.s.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1786-1790; manuscript p. 135.

---

### Exercise 4.9

**Depends on:** Assumption 4.3, Definition (4.10 standardized residuals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.9** Show (4.32) in the homoskedastic regression model.

**Referenced equations:**

$$
    𝔼\left[\bar{\sigma}^{2} \mid 𝑿\right]=\sigma^{2} \qquad (4.32)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3`, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event so that $\bar{e} _ {i} = (1 - h _ {ii})^{-1/2}\widehat{e} _ {i}$ and $\bar{\sigma}^{2}$ are well-defined.

**Note.** Asks for a proof of (4.32), the statement of Result (4.11 unbiasedness of standardized residual variance estimator), in the homoskedastic regression model. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1792-1792; manuscript p. 135.

---

### Exercise 4.10

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.10** Prove (4.40).

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}\lt\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2}\lt\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} . \qquad (4.40)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $\mathrm{HC0}$, $\mathrm{HC2}$, and $\mathrm{HC3}$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\max _ {1 \le i \le n} h _ {ii} \lt 1$; furthermore, while weak positive semidefiniteness ($\le$) holds for all outcome vectors $𝒀 \in ℝ^{n}$, strict positive definiteness ($\lt$ as printed in (4.40)) additionally requires $\mathop{\mathrm{span}}\nolimits\lbrace X _ {i} : h _ {ii} \gt 0 \text{ and } \widehat{e} _ {i} \ne 0\rbrace = ℝ^{k}$ (for instance $\widehat{e} _ {i} \ne 0$ for all $i = 1, \dots, n$).

**Note.** Asks for a proof of (4.40). Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1794-1794; manuscript p. 135.

---

### Exercise 4.11

**Depends on:** Assumption 4.3, Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.11** Show (4.41) in the homoskedastic regression model.

**Referenced equations:**

$$
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} . \qquad (4.41)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3`, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event so that $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}}$ exists.

**Note.** Asks for a proof of (4.41), the statement of Result (4.14 unbiasedness of HC2), in the homoskedastic regression model. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1796-1796; manuscript p. 135.

---

### Exercise 4.12

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.12** Let $\mu=𝔼[Y], \sigma^{2}=𝔼\left[(Y-\mu)^{2}\right]$ and $\mu _ {3}=𝔼\left[(Y-\mu)^{3}\right]$ and consider the sample mean $\bar{Y}=$ $\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}$. Find $𝔼\left[(\bar{Y}-\mu)^{3}\right]$ as a function of $\mu, \sigma^{2}, \mu _ {3}$ and $n$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {1}, \dots, Y _ {n}$ is an i.i.d. random sample (`Assumption 4.1`, omitted from the printed statement) with $n \ge 1$ and $𝔼\vert Y\vert^{3} \lt \infty$ so that $\mu, \sigma^{2}, \mu _ {3}$, and $𝔼[(\bar{Y} - \mu)^{3}]$ are finite.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1798-1798; manuscript p. 135.

---

### Exercise 4.13

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.13** Take the simple regression model $Y=X \beta+e, X \in ℝ, 𝔼[e \mid X]=0$. Define $\sigma _ {i}^{2}=𝔼\left[e _ {i}^{2} \mid X _ {i}\right]$ and $\mu _ {3 i}=𝔼\left[e _ {i}^{3} \mid X _ {i}\right]$ and consider the OLS coefficient $\widehat{\beta}$. Find $𝔼\left[(\widehat{\beta}-\beta)^{3} \mid 𝑿\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ are i.i.d. (`Assumption 4.1`, omitted from the printed statement) with $n \ge 1$, $\sum _ {i=1}^{n}X _ {i}^{2} \gt 0$ on the conditioning event, and $𝔼[\vert e _ {i}\vert^{3} \mid X _ {i}] \lt \infty$ a.s. so $\sigma _ {i}^{2}, \mu _ {3i}$, and $𝔼[(\widehat{\beta} - \beta)^{3} \mid 𝑿]$ exist and are finite.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1800-1800; manuscript p. 135.

---

### Exercise 4.14

**Depends on:** Theorem 4.1, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.14** Take a regression model $Y=X \beta+e$ with $𝔼[e \mid X]=0$ and i.i.d. observations ( $Y _ {i}, X _ {i}$ ) and scalar $X$. The parameter of interest is $\theta=\beta^{2}$. Consider the OLS estimators $\widehat{\beta}$ and $\widehat{\theta}=\widehat{\beta}^{2}$.

(a) Find $𝔼[\widehat{\theta} \mid 𝑿]$ using our knowledge of $𝔼[\widehat{\beta} \mid 𝑿]$ and $V _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$. Is $\widehat{\theta}$ biased for $\theta$ ?

(b) Suggest an (approximate) biased-corrected estimator $\widehat{\theta}^{\ast}$ using an estimator $\widehat{V} _ {\widehat{\beta}}$ for $V _ {\widehat{\beta}}$.

(c) For $\widehat{\theta}^{\ast}$ to be potentially unbiased, which estimator of $V _ {\widehat{\beta}}$ is most appropriate?

Under which conditions is $\widehat{\theta}^{\ast}$ unbiased?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \gt 1$, $\sum _ {i=1}^{n}X _ {i}^{2} \gt 0$ on the conditioning event (plus $\max _ {1 \le i \le n} h _ {ii} \lt 1$ when considering leverage-rescaled variance estimators in part (c)), and $𝔼[e _ {i}^{2} \mid X _ {i}] \lt \infty$ a.s.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1802-1810; manuscript p. 135.

---

### Exercise 4.15

**Depends on:** Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.15** Consider an i.i.d. sample $\left\lbrace Y _ {i}, X _ {i}\right\rbrace i=1, \ldots, n$ where $X$ is $k \times 1$. Assume the linear conditional expectation model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$. Assume that $n^{-1} 𝑿^{\prime} 𝑿=𝑰 _ {k}$ (orthonormal regressors). Consider the OLS estimator $\widehat{\beta}$.

(a) Find $𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta}]$

(b) In general, are $\widehat{\beta} _ {j}$ and $\widehat{\beta} _ {\ell}$ for $j \neq \ell$ correlated or uncorrelated?

(c) Find a sufficient condition so that $\widehat{\beta} _ {j}$ and $\widehat{\beta} _ {\ell}$ for $j \neq \ell$ are uncorrelated.

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$ and $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i}) \in (0, \infty)$ a.s.; note also that because $n^{-1}𝑿'𝑿 = 𝑰 _ {k}$ is a sample realization constraint (which cannot hold unconditionally for i.i.d. draws $X _ {i}$ when $k \ge 2$), $𝑽 _ {\widehat{\beta}} = \mathop{\mathrm{var}}\nolimits[\widehat{\beta}]$ in part (a) and correlations in parts (b)–(c) are evaluated **conditionally on $𝑿$** (`Theorem 4.2`).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1812-1818; manuscript p. 135.

---

### Exercise 4.16

**Depends on:** Assumption 4.3, Definition 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.16** Take the linear homoskedastic CEF

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e  \qquad (4.63)\cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}
    \end{aligned}
$$

and suppose that $Y^{\ast}$ is measured with error. Instead of $Y^{\ast}$, we observe $Y=Y^{\ast}+u$ where $u$ is measurement error. Suppose that $e$ and $u$ are independent and

$$
    \begin{aligned}
    𝔼[u \mid X] & =0 \cr
    𝔼\left[u^{2} \mid X\right] & =\sigma _ {u}^{2}(X)
    \end{aligned}
$$

(a) Derive an equation for $Y$ as a function of $X$. Be explicit to write the error term as a function of the structural errors $e$ and $u$. What is the effect of this measurement error on the model (4.63)?

(b) Describe the effect of this measurement error on OLS estimation of $\beta$ in the feasible regression of the observed $Y$ on $X$.

(c) Describe the effect (if any) of this measurement error on standard error calculation for $\widehat{\beta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ (`Assumption 4.1`) with $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼[\sigma _ {u}^{2}(X)] \lt \infty$, and **conditional** independence $e \perp u \mid X$ (or $𝔼[eu \mid X] = 0$ a.s., since unconditional independence $e \perp u$ alone does not guarantee $𝔼[eu \mid X] = 0$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1820-1843; manuscript p. 135-136.

---

### Exercise 4.17

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.17** Suppose that for the random variables $(Y, X)$ with $X\gt0$ an economic model implies

$$
    𝔼[Y \mid X]=(\gamma+\theta X)^{1 / 2} . \qquad (4.64)
$$

A friend suggests that you estimate $\gamma$ and $\theta$ by the linear regression of $Y^{2}$ on $X$, that is, to estimate the equation

$$
    Y^{2}=\alpha+\beta X+e . \qquad (4.65)
$$

(a) Investigate your friend's suggestion. Define $u=Y-(\gamma+\theta X)^{1 / 2}$. Show that $𝔼[u \mid X]=0$ is implied by (4.64).

(b) Use $Y=(\gamma+\theta X)^{1 / 2}+u$ to calculate $𝔼\left[Y^{2} \mid X\right]$. What does this tell you about the implied equation (4.65)?

(c) Can you recover either $\gamma$ and/or $\theta$ from estimation of (4.65)? Are additional assumptions required?

(d) Is this a reasonable suggestion?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $(\gamma + \theta X)^{1/2} \in ℝ$ in (4.64) requires $ℙ(\gamma + \theta X \ge 0) = 1$ on the support of $X \gt 0$, together with $𝔼[Y^{2}] \lt \infty$, $𝔼[X^{2}] \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ so that $𝔼[Y^{2} \mid X]$ exists and the linear regression (4.65) is identified.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1845-1863; manuscript p. 136.

---

### Exercise 4.18

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.18** Take the model

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}
    \end{aligned}
$$

where $X=\left(X _ {1}, X _ {2}\right)$, with $X _ {1} k _ {1} \times 1$ and $X _ {2} k _ {2} \times 1$. Consider the short regression $Y _ {i}=X _ {1 i}^{\prime} \widehat{\beta} _ {1}+\widehat{e} _ {i}$ and define the error variance estimator $s^{2}=\left(n-k _ {1}\right)^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$. Find $𝔼\left[s^{2} \mid 𝑿\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, X _ {1i}, X _ {2i}) _ {i=1}^{n}$ (`Assumption 4.1`, omitted from the printed statement) with $n \gt k _ {1} \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ on the conditioning event so that $\widehat{\beta} _ {1} = (𝑿 _ {1}'𝑿 _ {1})^{-1}𝑿 _ {1}'𝒀$ and $s^{2} = (n - k _ {1})^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$ are well-defined.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1865-1875; manuscript p. 136.

---

### Exercise 4.19

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.19** Let $𝒀$ be $n \times 1, 𝑿$ be $n \times k$, and $𝑿^{\ast}=𝑿 𝑪$ where $𝑪$ is $k \times k$ and full-rank. Let $\widehat{\beta}$ be the least squares estimator from the regression of $𝒀$ on $𝑿$, and let $\widehat{𝑽}$ be the estimate of its asymptotic covariance matrix. Let $\widehat{\beta}^{\ast}$ and $\widehat{𝑽}^{\ast}$ be those from the regression of $𝒀$ on $𝑿^{\ast}$. Derive an expression for $\widehat{𝑽}^{\ast}$ as a function of $\widehat{𝑽}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \gt k \ge 1$ ($n \ge k$ suffices for $\mathrm{HC0}$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (which together with $\mathop{\mathrm{rank}}\nolimits(𝑪) = k$ implies $\mathop{\mathrm{rank}}\nolimits(𝑿^{\ast}) = k$), $\max _ {1 \le i \le n} h _ {ii} \lt 1$ if $\mathrm{HC2}$ or $\mathrm{HC3}$ is used, and that $\widehat{𝑽}$ denotes any of the Chapter 4 covariance matrix estimators ($\widehat{𝑽}^{0}$, $\mathrm{HC0}\text{–}\mathrm{HC3}$, or cluster-robust $\widehat{𝑽} _ {\mathrm{CR}}$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1877-1877; manuscript p. 136.

---

### Exercise 4.20

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.20** Take the model in vector notation

$$
    \begin{aligned}
    𝒀 & =𝑿 \beta+𝒆 \cr
    𝔼[𝒆 \mid 𝑿] & =0 \cr
    𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right] & =\Sigma .
    \end{aligned}
$$

Assume for simplicity that $\Sigma$ is known. Consider the OLS and GLS estimators $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$ and $\widetilde{\beta}=\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1}\left(𝑿^{\prime} \Sigma^{-1} 𝒀\right)$. Compute the (conditional) covariance between $\widehat{\beta}$ and $\widetilde{\beta}$ :

$$
    𝔼\left[(\widehat{\beta}-\beta)(\widetilde{\beta}-\beta)^{\prime} \mid 𝑿\right]
$$

Find the (conditional) covariance matrix for $\widehat{\beta}-\widetilde{\beta}$ :

$$
    𝔼\left[(\widehat{\beta}-\widetilde{\beta})(\widehat{\beta}-\beta)^{\prime} \mid 𝑿\right] .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and symmetric positive definite $\Sigma \gt 𝟎$ so both $(𝑿'𝑿)^{-1}$ and $(𝑿'\Sigma^{-1}𝑿)^{-1}$ exist. Note also a printed discrepancy in the second display: the prose asks for the conditional covariance matrix of $\widehat{\beta} - \widetilde{\beta}$, which by `Definition (4.6 conditional covariance matrix)` (since $𝔼[\widehat{\beta} - \widetilde{\beta} \mid 𝑿] = 𝟎$) is $𝔼[(\widehat{\beta} - \widetilde{\beta})(\widehat{\beta} - \widetilde{\beta})' \mid 𝑿]$, whereas the display prints $𝔼[(\widehat{\beta} - \widetilde{\beta})(\widehat{\beta} - \beta)' \mid 𝑿]$ (the two expressions turn out to be equal, which is part of what the calculation reveals!).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1879-1899; manuscript p. 136-137.

---

### Exercise 4.21

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.21** The model is

$$
    \begin{aligned}
    Y _ {i} & =X _ {i}^{\prime} \beta+e _ {i} \cr
    𝔼\left[e _ {i} \mid X _ {i}\right] & =0 \cr
    𝔼\left[e _ {i}^{2} \mid X _ {i}\right] & =\sigma _ {i}^{2} \cr
    \Sigma & =\mathop{\mathrm{diag}}\nolimits\left\lbrace\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right\rbrace .
    \end{aligned}
$$

The parameter $\beta$ is estimated by OLS $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀$ and GLS $\widetilde{\beta}=\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1} 𝒀$. Let $\widehat{𝒆}=𝒀-𝑿 \widehat{\beta}$ and $\widetilde{𝒆}=𝒀-𝑿 \widetilde{\beta}$ denote the residuals. Let $\widehat{R}^{2}=1-\widehat{𝒆}^{\prime} \widehat{𝒆} /\left(𝒀^{\ast \prime} 𝒀^{\ast}\right)$ and $\widetilde{R}^{2}=1-\widetilde{𝒆}^{\prime} \widetilde{𝒆} /\left(𝒀^{\ast \prime} 𝒀^{\ast}\right)$ denote the equation $R^{2}$ where $𝒀^{\ast}=𝒀-\bar{Y}$. If the error $e _ {i}$ is truly heteroskedastic will $\widehat{R}^{2}$ or $\widetilde{R}^{2}$ be smaller?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\sigma _ {i}^{2} \gt 0$ for all $i = 1, \dots, n$ (so $\Sigma = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2}) \gt 𝟎$ is invertible), and $𝒀^{\ast\prime}𝒀^{\ast} = \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$; note also that strict inequality versus weak inequality between $\widehat{R}^{2}$ and $\widetilde{R}^{2}$ depends on whether $\widehat{\beta} \ne \widetilde{\beta}$ on the realized sample.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1901-1912; manuscript p. 137.

---

### Exercise 4.22

**Depends on:** Assumption 4.1, Assumption 4.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.22** An economist friend tells you that the assumption that the observations $\left(Y _ {i}, X _ {i}\right)$ are i.i.d. implies that the regression $Y=X^{\prime} \beta+e$ is homoskedastic. Do you agree with your friend? How would you explain your position?

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1914-1914; manuscript p. 137.

---

### Exercise 4.23

**Depends on:** Definition 4.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.23** Take the linear regression model with $𝔼[𝒀 \mid 𝑿]=𝑿 \beta$. Define the **ridge regression** estimator

$$
    \widehat{\beta}=\left(𝑿^{\prime} 𝑿+𝑰 _ {k} \lambda\right)^{-1} 𝑿^{\prime} 𝒀
$$

where ${\lambda\gt0}$ is a fixed constant. Find $E[\widehat{\beta} \mid 𝑿]$. Is $\widehat{\beta}$ biased for $\beta$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge 1$, $k \ge 1$, and $𝔼[\Vert 𝒀\Vert \mid 𝑿] \lt \infty$ a.s.; note that because $𝑿'𝑿 \ge 𝟎$ and ${\lambda \gt 0}$, $𝑿'𝑿 + \lambda 𝑰 _ {k} \gt 𝟎$ is strictly positive definite and invertible even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ (for unbiasedness across $\beta \in ℝ^{k}$, consider $\beta \ne 𝟎$ and $𝑿 \ne 𝟎$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1916-1922; manuscript p. 137.

---

### Exercise 4.24

**Depends on:** Definition 4.2, Definition (4.13 homoskedastic covariance matrix estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Exercise 3.24

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.24** Continue the empirical analysis in Exercise 3.24.

(a) Calculate standard errors using the homoskedasticity formula and using the four covariance matrices from Section 4.14.

(b) Repeat in a second programming language. Are they identical?

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1924-1928; manuscript p. 137.

---

### Exercise 4.25

**Depends on:** Definition 4.2, Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Exercise 3.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.25** Continue the empirical analysis in Exercise 3.26. Calculate standard errors using the HC3 method. Repeat in your second programming language. Are they identical?

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1930-1930; manuscript p. 137.

---

### Exercise 4.26

**Depends on:** Definition (4.21 cluster-robust covariance estimator), Example (4.21 clustered school standard errors), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.26** Extend the empirical analysis reported in Section 4.21 using the `DDK2011` dataset on the textbook website.. Do a regression of standardized test score (*totalscore* normalized to have zero mean and variance 1) on tracking, age, gender, being assigned to the contract teacher, and student's percentile in the initial distribution. (The sample size will be smaller as some observations have missing variables.) Calculate standard errors using both the conventional robust formula, and clustering based on the school.

(a) Compare the two sets of standard errors. Which standard error changes the most by clustering? Which changes the least?

(b) How does the coefficient on *tracking* change by inclusion of the individual controls (in comparison to the results from (4.60))?

**Referenced equations:**

$$
    \begin{array}{rcccl}\mathit{TestScore} _ {i g}=- & 0.071 & + & 0.138 & \mathit{Tracking} _ {g}+e _ {i g}. \cr & (0.019) & & (0.026) & \cr & [0.054] & & [0.078] & \end{array} \qquad (4.60)
$$

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1932-1936; manuscript p. 137.
