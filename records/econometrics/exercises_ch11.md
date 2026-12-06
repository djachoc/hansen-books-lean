<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch11.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 15 entries (15 Exercise); 15 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 11.1

**Depends on:** Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.5 projection condition and asymptotic score covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.1** Show (11.10) when the errors are conditionally homoskedastic (11.8).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

$$
    \Omega=𝔼\left[\bar{X} _ {i}^{\prime} \Sigma \bar{X} _ {i}\right] \qquad (11.10)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ {i}, X _ {1i}, \dots, X _ {mi})$ are identically distributed with $𝔼\Vert e _ {i}\Vert^{2} \lt \infty$ and $\max _ {1 \le j \le m}𝔼\Vert X _ {ji}\Vert^{2} \lt \infty$ (or fourth moments $\max _ {j}𝔼[e _ {ji}^{4}] \lt \infty$ and $\max _ {j}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$ so $\Omega = 𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}]$ is finite prior to simplification), and take $X$ in (11.8) to be the joint union $(X _ {1}, \dots, X _ {m})$ of all regressors across the $m$ equations so $\bar{X} _ {i}$ is $\sigma(X _ {i})$-measurable.

**Note.** Asks for a derivation of (11.10) in Result (11.5 simplifications of asymptotic score covariance). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1164-1164; manuscript p. 330.

---

### Exercise 11.2

**Depends on:** Definition (11.2 multivariate regression with common regressors), Definition (11.5 projection condition and asymptotic score covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.2** Show (11.11) when the regressors are common across equations $X _ {j}=X$.

**Referenced equations:**

$$
    \Omega=𝔼\left[e e^{\prime} \otimes X X^{\prime}\right] \qquad (11.11)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ {i}, X _ {i})$ are identically distributed with common regressor vector $X _ {j} = X \in ℝ^{k}$ across $j = 1, \dots, m$ and $𝔼[\Vert X\Vert^{2}\Vert e\Vert^{2}] \lt \infty$ (for instance $𝔼\Vert X\Vert^{4} \lt \infty$ and $𝔼\Vert e\Vert^{4} \lt \infty$) so both $\Omega = 𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}]$ and $𝔼[ee^{\prime} \otimes XX^{\prime}]$ are finite.

**Note.** Asks for a derivation of (11.11) in Result (11.5 simplifications of asymptotic score covariance). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1166-1166; manuscript p. 330.

---

### Exercise 11.3

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.5 projection condition and asymptotic score covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.3** Show (11.12) when the regressors are common across equations $X _ {j}=X$ and the errors are conditionally homoskedastic (11.8).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

$$
    \Omega=\Sigma \otimes 𝔼\left[X X^{\prime}\right] \qquad (11.12)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ {i}, X _ {i})$ are identically distributed with common regressor vector $X _ {j} = X \in ℝ^{k}$ across $j = 1, \dots, m$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝔼\Vert e\Vert^{2} \lt \infty$ (together with $𝔼[\Vert X\Vert^{2}\Vert e\Vert^{2}] \lt \infty$ if starting from unconditioned $\Omega = 𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}]$) so $\Sigma$, $𝔼[XX^{\prime}]$, and $\Omega$ are finite.

**Note.** Asks for a derivation of (11.12) in Result (11.5 simplifications of asymptotic score covariance). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1168-1168; manuscript p. 330.

---

### Exercise 11.4

**Depends on:** Definition (11.2 multivariate regression system), Result (11.3 matrix representation of systems least squares), Definition (11.5 projection condition and asymptotic score covariance), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.4** Prove Theorem 11.1.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret `Assumption 7.2` in its $m$-equation multivariate form: $(Y _ {i}, X _ {1i}, \dots, X _ {mi}) _ {i=1}^{n}$ are i.i.d. Borel-measurable tuples satisfying $\max _ {1 \le j \le m}𝔼[Y _ {ji}^{4}] \lt \infty$, $\max _ {1 \le j \le m}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$, $𝔼[X _ {ji}X _ {ji}^{\prime}] \gt 0$ for every $j = 1, \dots, m$, and the equation-by-equation projection condition $𝔼[X _ {j i}e _ {j i}] = 0$ (11.9).

**Note.** Asks for a proof of Theorem 11.1. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1170-1170; manuscript p. 330.

---

### Exercise 11.5

**Depends on:** Definition (11.2 multivariate regression with common regressors), Theorem 11.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.5** Show (11.13) when the regressors are common across equations $X _ {j}=X$.

**Referenced equations:**

$$
    𝑸=𝑰 _ {m} \otimes 𝔼\left[X X^{\prime}\right] \qquad (11.13)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\Vert X\Vert^{2} \lt \infty$ with common regressor vector $X _ {j} = X \in ℝ^{k}$ across all $m$ equations so both $𝔼[XX^{\prime}]$ and $𝑸 = 𝔼[\bar{X}^{\prime}\bar{X}]$ exist and are finite.

**Note.** Asks for a derivation of (11.13) in Result (11.5 asymptotic variance simplifications with common regressors). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1172-1172; manuscript p. 330.

---

### Exercise 11.6

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.4 finite-sample expectation and variance of systems least squares), Theorem 11.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.6** Show (11.14) when the regressors are common across equations $X _ {j}=X$ and the errors are conditionally homoskedastic (11.8).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

$$
    𝑽 _ {\beta}=\Sigma \otimes\left(𝔼\left[X X^{\prime}\right]\right)^{-1} \qquad (11.14)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume common-regressor `Assumption 7.2` ($𝔼\Vert X\Vert^{4} \lt \infty$, $\max _ {1 \le j \le m}𝔼[Y _ {j}^{4}] \lt \infty$, and positive definiteness $𝔼[XX^{\prime}] \gt 0$ so $(𝔼[XX^{\prime}])^{-1}$ exists) together with conditional homoskedasticity (11.8).

**Note.** Asks for a derivation of (11.14) in Result (11.5 asymptotic variance simplifications with common regressors). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1174-1174; manuscript p. 330.

---

### Exercise 11.7

**Depends on:** Theorem 11.1, Definition (11.5 plug-in estimator of cross-equation parameter function), Assumption 7.2, Assumption 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.7** Prove Theorem 11.2.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret `Assumption 7.2` in its $m$-equation system form (as in `Exercise 11.4`) and `Assumption 7.3` on the stacked parameter space $ℝ^{\bar{k}}$ ($\bar{k} = \sum _ {j=1}^{m}k _ {j}$), with $r : U \to ℝ^{q}$ continuously differentiable on an open neighborhood $U \subseteq ℝ^{\bar{k}}$ of the true parameter $\beta$.

**Note.** Asks for a proof of Theorem 11.2. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1176-1176; manuscript p. 330.

---

### Exercise 11.8

**Depends on:** Theorem 11.1, Definition (11.6 covariance matrix estimators for systems least squares), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.8** Prove Theorem 11.3.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret `Assumption 7.2` in its $m$-equation system form (with equation-by-equation projection (11.9)) and define the target matrix $𝑽 _ {\beta}^{0} := 𝑸^{-1}𝔼[\bar{X} _ {i}^{\prime}\Sigma\bar{X} _ {i}]𝑸^{-1}$ with $\Sigma := 𝔼[e _ {i}e _ {i}^{\prime}]$ (conditional homoskedasticity (11.8) is not required for convergence of $n\widehat{𝑽} _ {\widehat{\beta}}^{0}$ to $𝑽 _ {\beta}^{0}$).

**Note.** Asks for a proof of Theorem 11.3. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1178-1178; manuscript p. 330.

---

### Exercise 11.9

**Depends on:** Definition (11.7 systems GLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.9** Show that (11.16) follows from the steps described.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =\bar{X} \beta+e  \qquad (11.15)\cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e e^{\prime} \mid X\right] & =\Sigma .
    \end{aligned}
$$

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} Y _ {i}\right) . \qquad (11.16)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Sigma \in ℝ^{m \times m}$ is symmetric positive definite (${\Sigma \gt 0}$, so $\Sigma^{-1/2} \gt 0$ exists) and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}$ is nonsingular (equivalently $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$).

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1180-1180; manuscript p. 330.

---

### Exercise 11.10

**Depends on:** Definition (11.7 systems GLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.10** Show that (11.17) follows from the steps described.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) 𝒀\right) \qquad (11.17)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume mutually independent observations $(Y _ {i}, X _ {1i}, \dots, X _ {mi}) _ {i=1}^{n}$ satisfying (11.15) (so $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝑰 _ {n} \otimes \Sigma$), ${\Sigma \gt 0}$, and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ so $\overline{𝑿}^{\prime}(𝑰 _ {n} \otimes \Sigma^{-1})\overline{𝑿}$ is nonsingular.

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1182-1182; manuscript p. 330.

---

### Exercise 11.11

**Depends on:** Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.7 SUR and iterated SUR estimators), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.11** Prove Theorem 11.4.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to $m$-equation `Assumption 7.2` and conditional homoskedasticity (11.8) given the union $X _ {i} = (X _ {1i}, \dots, X _ {mi})$, assume ${\Sigma \gt 0}$ (so $\Sigma^{-1}$ and $𝑽 _ {\beta}^{\ast}$ exist) and system exogeneity $𝔼[e _ {i} \mid X _ {i}] = 0$ from (11.15)—or at minimum cross-equation orthogonality $𝔼[X _ {ji}e _ {\ell i}] = 0$ for all $j, \ell \in \lbrace1, \dots, m\rbrace$, since equation-by-equation projection (11.9) alone does not ensure consistency of $\widehat{\beta} _ {\mathrm{sur}}$.

**Note.** Asks for a proof of Theorem 11.4. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1184-1184; manuscript p. 330.

---

### Exercise 11.12

**Depends on:** Theorem 11.1, Theorem 11.4, Assumption 7.2, Result (Matrix Cauchy-Schwarz Inequality B.33)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.12** Prove Theorem 11.5.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

$$
    𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-} 𝔼\left[X Y^{\prime}\right] \leq 𝔼\left[Y Y^{\prime}\right] . \qquad (\text{B.33})
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: First, show that it is sufficient to show that

$$
    𝔼\left[\bar{X}^{\prime} \bar{X}\right]\left(𝔼\left[\bar{X}^{\prime} \Sigma^{-1} \bar{X}\right]\right)^{-1} 𝔼\left[\bar{X}^{\prime} \bar{X}\right] \leq 𝔼\left[\bar{X}^{\prime} \Sigma \bar{X}\right] .
$$

Second, rewrite this equation using the transformations $U=\Sigma^{1 / 2} \bar{X}$ and $V=\Sigma^{1 / 2} \bar{X}$, and then apply the matrix Cauchy-Schwarz inequality (B.33).

**Note (printed slip).** In the hint, both transformations use a positive exponent $U=\Sigma^{1/2}\bar{X}$ and $V=\Sigma^{1/2}\bar{X}$; one exponent must be negative (read $U=\Sigma^{-1/2}\bar{X}$ and $V=\Sigma^{1/2}\bar{X}$) so that $𝔼[U^{\prime}V]=𝔼[\bar{X}^{\prime}\bar{X}]$ and $𝔼[U^{\prime}U]=𝔼[\bar{X}^{\prime}\Sigma^{-1}\bar{X}]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\Sigma \gt 0}$, $𝔼\Vert\bar{X}\Vert _ {F}^{2} \lt \infty$, and $𝑸 = 𝔼[\bar{X}^{\prime}\bar{X}] \gt 0$ (along with $m$-equation `Assumption 7.2`, $𝔼[e \mid X] = 0$, and (11.8) for the asymptotic efficiency conclusion), and use the printed-slip-corrected transformation $U = \Sigma^{-1/2}\bar{X}$ and $V = \Sigma^{1/2}\bar{X}$ in the hint.

**Note.** Asks for a proof of Theorem 11.5. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1186-1186; manuscript p. 331.

---

### Exercise 11.13

**Depends on:** Theorem 11.4, Definition (11.7 SUR covariance matrix estimator), Assumption 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.13** Prove Theorem 11.6.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Note (addendum).** Theorem 11.6 prints the limit of $n\widehat{𝑽} _ {\widehat{\beta}}$ as $𝑽 _ {\beta}$ rather than $𝑽 _ {\beta}^{\ast}=\left(𝔼\left[\bar{X}^{\prime}\Sigma^{-1}\bar{X}\right]\right)^{-1}$; under Assumption 7.2 and (11.8), the exercise establishes $n\widehat{𝑽} _ {\widehat{\beta}}\underset{p}{\longrightarrow}𝑽 _ {\beta}^{\ast}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $m$-equation `Assumption 7.2` and $\Sigma = 𝔼[e _ {i}e _ {i}^{\prime}] \gt 0$ (together with $𝔼[e _ {i} \mid X _ {i}] = 0$ and (11.8)), and read the probability limit in `Theorem 11.6` as $𝑽 _ {\beta}^{\ast} = (𝔼[\bar{X}^{\prime}\Sigma^{-1}\bar{X}])^{-1}$.

**Note.** Asks for a proof of Theorem 11.6. Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1196-1196; manuscript p. 331.

---

### Exercise 11.14

**Depends on:** Definition (11.3 matrix least squares estimator with common regressors), Theorem 11.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.14** Take the model

$$
    \begin{aligned}
    Y & =\pi^{\prime} \beta+e \cr
    \pi & =𝔼[X \mid Z]=\Gamma^{\prime} Z \cr
    𝔼[e \mid Z] & =0
    \end{aligned}
$$

where $Y$ is scalar, $X$ is a $k$ vector and $Z$ is an $\ell$ vector. $\beta$ and $\pi$ are $k \times 1$ and $\Gamma$ is $\ell \times k$. The sample is $\left(Y _ {i}, X _ {i}, Z _ {i}: i=1, \ldots, n\right)$ with $\pi _ {i}$ unobserved.

Consider the estimator $\widehat{\beta}$ for $\beta$ by OLS of $Y$ on $\widehat{\pi}=\widehat{\Gamma}^{\prime} Z$ where $\widehat{\Gamma}$ is the OLS coefficient from the multivariate regression of $X$ on $Z$.

(a) Show that $\widehat{\beta}$ is consistent for $\beta$.

(b) Find the asymptotic distribution $\sqrt{n}(\widehat{\beta}-\beta)$ as $n \rightarrow \infty$ assuming that $\beta=0$.

(c) Why is the assumption $\beta=0$ an important simplifying condition in part (b)?

(d) Using the result in (c) construct an appropriate asymptotic test for the hypothesis $ℍ _ {0}: \beta=0$.

**Note (printed slip).** Part (d) prints 'Using the result in (c)'; read 'Using the result in (b)', which derives the null asymptotic distribution under $\beta=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. Borel-measurable tuples satisfying $𝔼[Y _ {i}^{4}] \lt \infty$, $𝔼\Vert X _ {i}\Vert^{4} \lt \infty$, $𝔼\Vert Z _ {i}\Vert^{4} \lt \infty$, $𝔼[Z _ {i}Z _ {i}^{\prime}] \gt 0$ ($\ell \times \ell$ positive definite), and $\mathop{\mathrm{rank}}\nolimits(\Gamma) = k \le \ell$ (so $𝔼[\pi _ {i}\pi _ {i}^{\prime}] = \Gamma^{\prime}𝔼[Z _ {i}Z _ {i}^{\prime}]\Gamma \gt 0$ identifies $\beta$ in part (a)), together with positive definiteness of the null score covariance $𝔼[e _ {i}^{2}\pi _ {i}\pi _ {i}^{\prime}] \gt 0$ (or conditional homoskedasticity $𝔼[e _ {i}^{2} \mid Z _ {i}] = \sigma _ {e}^{2} \gt 0$) in part (d) so the asymptotic test statistic is nonsingular.

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1198-1218; manuscript p. 331.

---

### Exercise 11.15

**Depends on:** Definition (11.3 systems least squares estimator), Theorem 11.1, Theorem 11.2, Definition (11.6 covariance matrix estimators for systems least squares), Definition (11.6 delta-method covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.15** The observations are i.i.d., $\left(Y _ {1 i}, Y _ {2 i}, X _ {i}: i=1, \ldots, n\right)$. The dependent variables $Y _ {1}$ and $Y _ {2}$ are real-valued. The regressor $X$ is a $k$-vector. The model is the two-equation system

$$
    \begin{aligned}
    Y _ {1} & =X^{\prime} \beta _ {1}+e _ {1} \cr
    𝔼\left[X e _ {1}\right] & =0 \cr
    Y _ {2} & =X^{\prime} \beta _ {2}+e _ {2} \cr
    𝔼\left[X e _ {2}\right] & =0 .
    \end{aligned}
$$

(a) What are the appropriate estimators $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ for $\beta _ {1}$ and $\beta _ {2}$ ?

(b) Find the joint asymptotic distribution of $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$.

(c) Describe a test for $ℍ _ {0}: \beta _ {1}=\beta _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y _ {1}^{4}] \lt \infty$, $𝔼[Y _ {2}^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼[XX^{\prime}] \gt 0$, and in part (c) positive definiteness $𝔼[(e _ {1} - e _ {2})^{2}XX^{\prime}] \gt 0$ (ruling out $e _ {1} = e _ {2}$ $ℙ$-a.s.) so the asymptotic variance of $\widehat{\beta} _ {1} - \widehat{\beta} _ {2}$ is invertible.

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1220-1235; manuscript p. 331.
