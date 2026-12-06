[Econometrics: records](../README.md) / [`ch11`](../ch11.md) / part 3 of 6

### Theorem 11.4

**Depends on:** Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.7 SUR and iterated SUR estimators), Exercise 11.11, Assumption 7.2

**Regime.** i.i.d. observations; conditional homoskedasticity E[ee' &#124; X] = Sigma (11.8), finite fourth moments, and positive definite Sigma and E[X_bar' Sigma^{-1} X_bar]; inherited: Assumption 7.2.

**Delivers.** Asymptotic normality sqrt(n)(beta_hat_sur - beta) ->\_d N(0, V_beta^\*) with V_beta^\* = (E[X_bar' Sigma^{-1} X_bar])^{-1}.

**Statement.**
**Theorem 11.4** Under Assumption 7.2 and (11.8)

$$
    \sqrt{n}\left(\widehat{\beta} _ {\text {sur }}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}^{\ast}\right)
$$

where $𝑽 _ {\beta}^{\ast}=\left(𝔼\left[\bar{X}^{\prime} \Sigma^{-1} \bar{X}\right]\right)^{-1}$.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.11."

**Note (addendum).** Mathematical completion (essential cross-equation exogeneity hypothesis, counterexample, and omitted proof): Beyond the $m$-equation `Assumption 7.2` of `Theorem 11.1` and conditional homoskedasticity (11.8) $𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}] = \Sigma$ (where $X _ {i}$ is the union of $(X _ {1i}, \dots, X _ {mi}){}$), `Theorem 11.4` implicitly requires ${\Sigma \gt 0}$ (so $\Sigma^{-1}$ exists) AND **system exogeneity** $𝔼[e _ {i} \mid X _ {i}] = 0$ from (11.15)—or at minimum **cross-equation orthogonality** $𝔼[X _ {ji}e _ {\ell i}] = 0$ for all $j, \ell \in \lbrace1, \dots, m\rbrace$! Equation-by-equation projection $𝔼[X _ {j i}e _ {j i}] = 0$ (11.9) plus (11.8) is *false* for `Theorem 11.4`: take $m = 2$, $X _ {1i} \sim \mathrm{Rademacher}(\pm 1)$ ($X _ {1i}^{2} \equiv 1$), $X _ {2i} \equiv 1$, $\eta _ {i} \sim \mathrm{N}(0, 1)$ independent of $X _ {1i}$, $e _ {1i} = \eta _ {i}$, and $e _ {2i} = \eta _ {i} + X _ {1i}$; then `Assumption 7.2`, $𝔼[X _ {1i}e _ {1i}] = 0$, $𝔼[X _ {2i}e _ {2i}] = 0$, and exact conditional homoskedasticity $𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}] = \bigl[\substack{1\cr 1}\mkern4mu \substack{1\cr 2}\bigr] = \Sigma \gt 0$ all hold, yet $𝔼[X _ {1i}e _ {2i}] = 1 \ne 0$ and $(\Sigma^{-1}) _ {12} = -1$ give $(𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}e _ {i}]) _ {1} = -1 \ne 0$, so $\widehat{\beta} _ {\mathrm{sur},1} \xrightarrow{p} \beta _ {1} - 1/2 \ne \beta _ {1}$ is inconsistent! *Proof* (under $m$-equation `Assumption 7.2`, ${\Sigma \gt 0}$, $𝔼[X _ {ji}e _ {\ell i}] = 0$ $\forall j, \ell$, and (11.8); cf. Lutkepohl (2005, Proposition 5.1)): (1) Since ${\Sigma \gt 0}$, $\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \ge \lambda _ {\max}(\Sigma)^{-1}\bar{X} _ {i}^{\prime}\bar{X} _ {i}$, so $𝑴 _ {\Sigma} := 𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}] \ge \lambda _ {\max}(\Sigma)^{-1}𝑸 \gt 0$ is nonsingular with inverse $𝑽 _ {\beta}^{\ast} = 𝑴 _ {\Sigma}^{-1}$. (2) For the infeasible GLS score $u _ {i} := \bar{X} _ {i}^{\prime}\Sigma^{-1}e _ {i}$, block $j$ equals $\sum _ {\ell=1}^{m}(\Sigma^{-1}) _ {j\ell}X _ {ji}e _ {\ell i}$, so cross-equation orthogonality gives $𝔼[u _ {i}] = 0$, Cauchy–Schwarz (`Result (Cauchy-Schwarz Inequality B.32)`) gives $𝔼\Vert u _ {i}\Vert^{2} \le \Vert\Sigma^{-1}\Vert^{2}(𝔼\Vert\bar{X} _ {i}\Vert _ {F}^{4})^{1/2}(𝔼\Vert e _ {i}\Vert^{4})^{1/2} \lt \infty$, and `Theorem 2.3` under (11.8) gives $\mathop{\mathrm{var}}\nolimits[u _ {i}] = 𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}]\Sigma^{-1}\bar{X} _ {i}] = 𝑴 _ {\Sigma}$; thus `Theorem 6.3` gives $\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}u _ {i} \xrightarrow{d} \mathrm{N}(0, 𝑴 _ {\Sigma})$. (3) By step (1) of the proof of `Theorem 11.3`, $\widehat{\Sigma} \xrightarrow{p} \Sigma \gt 0$, so $ℙ(\widehat{\Sigma} \gt 0) \to 1$ and $\widehat{\Sigma}^{-1} - \Sigma^{-1} = o _ {p}(1)$ by `Theorem 6.6`. Sub-multiplicativity gives $\Vert\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\widehat{\Sigma}^{-1} - \Sigma^{-1})\bar{X} _ {i}\Vert \le \Vert\widehat{\Sigma}^{-1} - \Sigma^{-1}\Vert\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert\bar{X} _ {i}\Vert^{2}\bigr) = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$, while `Theorem 6.2` gives $\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \xrightarrow{p} 𝑴 _ {\Sigma} \gt 0$, whence $\widehat{𝑴} _ {\widehat{\Sigma}}^{-1} := (\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})^{-1} \xrightarrow{p} 𝑴 _ {\Sigma}^{-1}$. Crucially, block $j$ of $\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\widehat{\Sigma}^{-1} - \Sigma^{-1})e _ {i}$ expands as $\sum _ {\ell=1}^{m}((\widehat{\Sigma}^{-1}) _ {j\ell} - (\Sigma^{-1}) _ {j\ell})\bigl(\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}X _ {ji}e _ {\ell i}\bigr) = \sum _ {\ell=1}^{m}o _ {p}(1)O _ {p}(1) = o _ {p}(1)$ because `Theorem 6.3` ensures $\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}X _ {ji}e _ {\ell i} = O _ {p}(1)$ under $𝔼[X _ {ji}e _ {\ell i}] = 0$ and fourth moments. Hence $\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \beta) = \widehat{𝑴} _ {\widehat{\Sigma}}^{-1}\bigl(\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}u _ {i} + o _ {p}(1)\bigr) = \sqrt{n}(\widehat{\beta} _ {\mathrm{gls}} - \beta) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta}^{\ast})$ by `Theorem 6.7`. (Note that $\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \widehat{\beta} _ {\mathrm{gls}}) = o _ {p}(1)$ holds even *without* conditional homoskedasticity (11.8), yielding asymptotic variance $𝑴 _ {\Sigma}^{-1}𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}e _ {i}e _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}]𝑴 _ {\Sigma}^{-1}$, which under conditional heteroskedasticity $𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}] = \Sigma(X _ {i})$ is no more efficient than (and in general strictly less efficient than; under common regressors all three reduce to OLS) optimal linear system GMM on $e _ {i} \otimes X _ {i}$ with weight $(𝔼[e _ {i}e _ {i}^{\prime} \otimes X _ {i}X _ {i}^{\prime}])^{-1}$.)

**Note.** The book defers the proof to Exercise 11.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 510-516; manuscript p. 314.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L3632-L3810)

---

### Theorem 11.5

**Depends on:** Theorem 11.1, Theorem 11.4, Exercise 11.12, Assumption 7.2

**Regime.** i.i.d. observations under Assumption 7.2 and conditional homoskedasticity (11.8); inherited: Assumption 7.2.

**Delivers.** Positive semi-definite matrix inequality V_beta^* <= V_beta establishing asymptotic efficiency of SUR over systems OLS.

**Statement.**
**Theorem 11.5** Under Assumption 7.2 and (11.8)

$$
    𝑽 _ {\beta}^{\ast}=\left(𝔼\left[\bar{X}^{\prime} \Sigma^{-1} \bar{X}\right]\right)^{-1} \leq\left(𝔼\left[\bar{X}^{\prime} \bar{X}\right]\right)^{-1} 𝔼\left[\bar{X}^{\prime} \Sigma \bar{X}\right]\left(𝔼\left[\bar{X}^{\prime} \bar{X}\right]\right)^{-1}=𝑽 _ {\beta}
$$

and thus $\widehat{\beta} _ {\text {sur }}$ is asymptotically more efficient than $\widehat{\beta} _ {\text {ols }}$.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.12."

**Note (addendum).** Mathematical completion (hypotheses, omitted proof, and exact equality condition): The matrix Loewner inequality $𝑽 _ {\beta}^{\ast} \le 𝑽 _ {\beta}$ requires ${\Sigma \gt 0}$, $𝔼\Vert\bar{X}\Vert _ {F}^{2} \lt \infty$, and $𝑸 = 𝔼[\bar{X}^{\prime}\bar{X}] \gt 0$ (which implies $𝑴 _ {\Sigma} := 𝔼[\bar{X}^{\prime}\Sigma^{-1}\bar{X}] \ge \lambda _ {\max}(\Sigma)^{-1}𝑸 \gt 0$), while interpreting $𝑽 _ {\beta}^{\ast}$ and $𝑽 _ {\beta}$ as the asymptotic variances of $\widehat{\beta} _ {\mathrm{sur}}$ and $\widehat{\beta} _ {\mathrm{ols}}$ additionally requires $m$-equation `Assumption 7.2`, $𝔼[e \mid X] = 0$, and conditional homoskedasticity (11.8) (if (11.8) fails, the ordering $𝑽 _ {\beta}^{\ast} \le 𝑽 _ {\beta}$ is no longer guaranteed, so $\widehat{\beta} _ {\mathrm{sur}}$ need not dominate $\widehat{\beta} _ {\mathrm{ols}}$). *Proof* (completing the corrected hint of `Exercise 11.12` and `Result (Matrix Cauchy-Schwarz Inequality B.33)` of Tripathi (1999)): Define the random $m \times \bar{k}$ residual matrix $\boldsymbol{\Xi} := \Sigma^{1/2}\bar{X} - \Sigma^{-1/2}\bar{X}𝑴 _ {\Sigma}^{-1}𝑸$ (corresponding to $V - U(𝔼[U^{\prime}U])^{-1}𝔼[U^{\prime}V]$ with $U = \Sigma^{-1/2}\bar{X}$ and $V = \Sigma^{1/2}\bar{X}$). For every $c \in ℝ^{\bar{k}}$, $c^{\prime}𝔼[\boldsymbol{\Xi}^{\prime}\boldsymbol{\Xi}]c = 𝔼[\Vert\boldsymbol{\Xi}c\Vert^{2}] \ge 0$, so $0 \le 𝔼[\boldsymbol{\Xi}^{\prime}\boldsymbol{\Xi}] = 𝔼[\bar{X}^{\prime}\Sigma\bar{X}] - 𝑸𝑴 _ {\Sigma}^{-1}𝑸 - 𝑸𝑴 _ {\Sigma}^{-1}𝑸 + 𝑸𝑴 _ {\Sigma}^{-1}𝑴 _ {\Sigma}𝑴 _ {\Sigma}^{-1}𝑸 = 𝔼[\bar{X}^{\prime}\Sigma\bar{X}] - 𝑸𝑴 _ {\Sigma}^{-1}𝑸$. Pre- and post-multiplying this positive semidefinite matrix by the symmetric matrix $𝑸^{-1}$ preserves positive semidefiniteness and yields $0 \le 𝑸^{-1}𝔼[\bar{X}^{\prime}\Sigma\bar{X}]𝑸^{-1} - 𝑴 _ {\Sigma}^{-1} = 𝑽 _ {\beta} - 𝑽 _ {\beta}^{\ast}$, with equality $𝑽 _ {\beta}^{\ast} = 𝑽 _ {\beta}$ if and only if $\boldsymbol{\Xi} = 0$ $ℙ$-a.s., i.e., $\Sigma\bar{X} = \bar{X}𝑴 _ {\Sigma}^{-1}𝑸$ $ℙ$-a.s. (the population Zyskind (1967, Theorem 1) subspace-invariance condition).

**Note.** The book defers the proof to Exercise 11.12, while Theorem 11.1 and Theorem 11.4 defer their proofs to Exercise 11.4 and Exercise 11.11; Exercise 11.4, Exercise 11.11, and Exercise 11.12 are marked UNVERIFIED (exercises posed without solutions). Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 522-528; manuscript p. 314.

**Note (references).** (1) Tripathi, Gautam (1999): “A matrix extension of the Cauchy-Schwarz inequality,” *Economics Letters*, 63, 1-3. · [DOI 10.1016/s0165-1765(99)00014-2](https://doi.org/10.1016/s0165-1765%2899%2900014-2) (2) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L3814-L3958). Also: [`theorem_11_5_of_posDef`](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4064-L4076), [`theorem_11_5_quad_eq`](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4078-L4189), [`theorem_11_5_eq_iff`](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4191-L4271)

---

### Definition (11.7 SUR covariance matrix estimator)

**Depends on:** Definition (11.7 SUR and iterated SUR estimators)

**Statement.**
An appropriate estimator of the variance of $\widehat{\beta} _ {\text {sur }}$ is

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} \bar{X} _ {i}\right)^{-1} .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\widehat{\Sigma} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$, under which $\widehat{𝑽} _ {\widehat{\beta}} = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})^{-1} \gt 0$ is symmetric positive definite. Note that $n\widehat{𝑽} _ {\widehat{\beta}}$ consistently estimates the asymptotic variance of $\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \beta)$ *only* under conditional homoskedasticity (11.8); when $𝔼[e _ {i} \mid X _ {i}] = 0$ holds with conditional heteroskedasticity, valid SUR inference requires the heteroskedasticity-robust sandwich estimator $(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})^{-1}$.

**Note.** Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 532-536; manuscript p. 315.

---

### Theorem 11.6

**Depends on:** Theorem 11.4, Definition (11.7 SUR covariance matrix estimator), Exercise 11.13, Assumption 7.2

**Regime.** i.i.d. observations under Assumption 7.2 and conditional homoskedasticity (11.8); inherited: Assumption 7.2.

**Delivers.** Consistency in probability of the scaled SUR variance estimator n V_hat\_{beta_hat}.

**Statement.**
**Theorem 11.6** Under Assumption 7.2 and (11.8) $n \widehat{𝑽} _ {\widehat{\beta}} \underset{p}{\longrightarrow} 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.13."

**Note (printed slip).** The probability limit is printed as $𝑽 _ {\beta}$; read $𝑽 _ {\beta}^{\ast}=\left(𝔼\left[\bar{X}^{\prime}\Sigma^{-1}\bar{X}\right]\right)^{-1}$, the asymptotic variance of $\widehat{\beta} _ {\text{sur}}$ in Theorem 11.4 (since $n\widehat{𝑽} _ {\widehat{\beta}}=\left(\frac{1}{n}\sum _ {i=1}^{n}\mkern0mu \bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i}\right)^{-1}$).

**Note (addendum).** Mathematical completion (omitted proof of $n\widehat{𝑽} _ {\widehat{\beta}} \xrightarrow{p} 𝑽 _ {\beta}^{\ast}$): Assume the $m$-equation `Assumption 7.2` of `Theorem 11.1` together with $\Sigma = 𝔼[e _ {i}e _ {i}^{\prime}] \gt 0$ (which already suffices for the probability limit $n\widehat{𝑽} _ {\widehat{\beta}} \xrightarrow{p} 𝑽 _ {\beta}^{\ast} = (𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}])^{-1}$, correcting the printed $𝑽 _ {\beta}$, while $𝔼[e _ {i} \mid X _ {i}] = 0$ and (11.8) identify $𝑽 _ {\beta}^{\ast}$ as $\mathop{\mathrm{avar}}\nolimits(\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \beta))$ via `Theorem 11.4`). *Proof*: By step (1) of the proof of `Theorem 11.3`, $\widehat{\Sigma} \xrightarrow{p} \Sigma \gt 0$, so $ℙ(\widehat{\Sigma} \gt 0) \to 1$ and $\widehat{\Sigma}^{-1} \xrightarrow{p} \Sigma^{-1}$ by `Theorem 6.6`. By sub-multiplicativity (`Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`), $\Vert\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\widehat{\Sigma}^{-1} - \Sigma^{-1})\bar{X} _ {i}\Vert \le \Vert\widehat{\Sigma}^{-1} - \Sigma^{-1}\Vert\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert\bar{X} _ {i}\Vert^{2}\bigr) = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$, and `Theorem 6.2` gives $\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \xrightarrow{p} 𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}] \ge \lambda _ {\max}(\Sigma)^{-1}𝑸 \gt 0$. Hence $\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i} \xrightarrow{p} (𝑽 _ {\beta}^{\ast})^{-1} \gt 0$, and `Theorem 6.6` yields $n\widehat{𝑽} _ {\widehat{\beta}} = \bigl(\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i}\bigr)^{-1} \xrightarrow{p} 𝑽 _ {\beta}^{\ast}$ (the same proof applies when $\widehat{\Sigma}$ is recomputed from consistent iterated-SUR residuals under `Theorem 11.4`).

**Note.** The book defers the proof to Exercise 11.13, and Theorem 11.4 defers its proof to Exercise 11.11; both Exercise 11.11 and Exercise 11.13 are marked UNVERIFIED (exercises posed without solutions). Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 538-538; manuscript p. 315.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2924-L3042)

---

### Result (11.8 equivalence of SUR and OLS with common regressors)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.3 matrix representation of systems least squares), Definition (11.7 SUR and iterated SUR estimators), Theorem A.7

**Regime.** Deterministic sample algebra with common regressors X_j = X across equations and invertible Sigma_hat and sum\_{i=1}^n X_bar_i' X_bar_i; no moment condition.

**Delivers.** Exact finite-sample equality beta_hat_sur = beta_hat_ols when regressors are common across equations.

**Statement.**
When the regressors are common across equations $X _ {j}=X$ it turns out that the SUR estimator simplifies to least squares.

**Proof.**
To see this, recall that when regressors are common this implies that $\bar{X}=𝑰 _ {m} \otimes X^{\prime}$. Then

$$
    \begin{aligned}
    \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} & =\left(𝑰 _ {m} \otimes X _ {i}\right) \widehat{\Sigma}^{-1} \cr
    & =\widehat{\Sigma}^{-1} \otimes X _ {i} \cr
    & =\left(\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}\right)\left(𝑰 _ {m} \otimes X _ {i}\right) \cr
    & =\left(\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}\right) \bar{X} _ {i}^{\prime} .
    \end{aligned}
$$

Thus

$$
    \begin{aligned}
    \widehat{\beta} _ {\text {sur }} & =\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} Y _ {i}\right) \cr
    & =\left(\left(\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}\right) \sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\left(\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}\right) \sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right)=\widehat{\beta} _ {\mathrm{ols}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume deterministically that $\widehat{\Sigma} \in ℝ^{m \times m}$ and $𝑿^{\prime}𝑿 = \sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \in ℝ^{k \times k}$ are nonsingular (so both $\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}$ and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} = 𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)$ are nonsingular by `Theorem A.7` part 7; Magnus and Neudecker (2019, Theorem 2.1)). Each step of the proof invokes `Theorem A.7` part 2: $(𝑰 _ {m} \otimes X _ {i})\widehat{\Sigma}^{-1} = (𝑰 _ {m} \otimes X _ {i})(\widehat{\Sigma}^{-1} \otimes 1) = \widehat{\Sigma}^{-1} \otimes X _ {i} = (\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k})(𝑰 _ {m} \otimes X _ {i})$, and the penultimate step uses $(𝑪𝑫)^{-1}𝑪 = 𝑫^{-1}𝑪^{-1}𝑪 = 𝑫^{-1}$ (`Result (A.6 basic properties of matrix inverses)`) with $𝑪 = \widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}$ and $𝑫 = \sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i}$ (Zellner (1962)). More generally, by the necessary and sufficient invariant-subspace theorem of Zyskind (1967, Theorem 1) and Zyskind (1967, Theorem 2) (see also Kruskal (1968)), for any $\widehat{\Sigma} \gt 0$ and full-column-rank $\overline{𝑿}$, $\widehat{\beta} _ {\mathrm{sur}} = \widehat{\beta} _ {\mathrm{ols}}$ holds identically for all $𝒀 \in ℝ^{nm}$ if and only if $\mathop{\mathrm{col}}\nolimits(\overline{𝑿})$ is an $(𝑰 _ {n} \otimes \widehat{\Sigma})$-invariant subspace, i.e., $(𝑰 _ {n} \otimes \widehat{\Sigma})\overline{𝑿} = \overline{𝑿}𝑭$ for some $\bar{k} \times \bar{k}$ matrix $𝑭$—so exact finite-sample equality $\widehat{\beta} _ {\mathrm{sur}} = \widehat{\beta} _ {\mathrm{ols}}$ also holds whenever $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) = \dots = \mathop{\mathrm{col}}\nolimits(𝑿 _ {m})$ (each $𝑿 _ {j} = 𝑿𝑻 _ {j}$ for nonsingular $k \times k$ matrices $𝑻 _ {j}$).

**Note.** Section 11.8 proves the reduction immediately after stating it using the Kronecker-product factorization X_bar = I_m otimes X'. Section 11.8 Equivalence of SUR and Least Squares. Source passage: Ch_11/Ch_11.md, lines 550-550; proof lines 552-571; manuscript p. 315.

**Note (references).** (1) Kruskal, William (1968): “When are Gauss-Markov and least squares estimators identical? A coordinate-free approach,” *The Annals of Mathematical Statistics*, 39, 70-75. · [DOI 10.1214/aoms/1177698505](https://doi.org/10.1214/aoms/1177698505) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Zellner, Arnold (1962): “An efficient method of estimating seemingly unrelated regressions, and tests for aggregation bias,” *Journal of the American Statistical Association*, 57, 348-368. · [DOI 10.1080/01621459.1962.10480664](https://doi.org/10.1080/01621459.1962.10480664) (4) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4275-L4335)

---

### Result (11.8 equivalence of SUR and OLS with diagonal error covariance)

**Depends on:** Result (11.3 matrix representation of systems least squares), Definition (11.7 systems GLS estimator), Definition (11.7 SUR and iterated SUR estimators)

**Regime.** Deterministic sample algebra with diagonal covariance matrix Sigma = diag{sigma_1^2, ..., sigma_m^2} (positive diagonal entries); no moment condition.

**Delivers.** Exact equality beta_hat_sur = beta_hat_ols (and GLS = OLS) when error covariances across equations are zero.

**Statement.**
Another context where SUR=OLS is when the variance matrix is diagonal, $\Sigma=\mathop{\mathrm{diag}}\nolimits\left\lbrace\sigma _ {1}^{2}, \ldots, \sigma _ {m}^{2}\right\rbrace$.

**Proof.**
In this case $\Sigma^{-1 / 2} \bar{X} _ {i}=\bar{X} _ {i} \mathop{\mathrm{diag}}\nolimits\left\lbrace 𝑰 _ {k _ {1}} \sigma _ {1}^{-1 / 2}, \ldots, 𝑰 _ {k _ {m}} \sigma _ {m}^{-1 / 2}\right\rbrace$ from which you can calculate that $\widehat{\beta} _ {\text {sur }}=\widehat{\beta} _ {\text {ols }}$. The intuition is that there is no difference in systems estimation when the equations are uncorrelated, which occurs when $\Sigma$ is diagonal.

**Note (addendum).** Mathematical completion: Two mathematical clarifications are needed for the statement and one-sentence proof: (1) *Infeasible GLS vs unrestricted feasible SUR*: When the *population* covariance $\Sigma = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {m}^{2})$ ($\sigma _ {j} \gt 0$) is diagonal and regressor matrices $𝑿 _ {j}$ differ across equations, exact finite-sample equality holds for *infeasible* GLS ($\widehat{\beta} _ {\mathrm{gls}} = \widehat{\beta} _ {\mathrm{ols}}$) and for restricted $\text{diagonal-}\widehat{\Sigma}$ FGLS, whereas unrestricted $\widehat{\beta} _ {\mathrm{sur}}$ in (11.18) plugs in $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}$ whose sample off-diagonal covariances $\widehat{\sigma} _ {j\ell}$ ($j \ne \ell$) are $O _ {p}(n^{-1/2}) \ne 0$ a.s., so unrestricted $\widehat{\beta} _ {\mathrm{sur}} \ne \widehat{\beta} _ {\mathrm{ols}}$ in finite samples and equality holds only asymptotically, and only under the cross-equation orthogonality $𝔼[X _ {ji}e _ {\ell i}] = 0$ for all $j, \ell$ of `Theorem 11.4` ($\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \widehat{\beta} _ {\mathrm{ols}}) = o _ {p}(1)$ and $𝑽 _ {\beta}^{\ast} = 𝑽 _ {\beta}$; without it, for $m = 2$, $X _ {1i} = U _ {i}S _ {i}$, $X _ {2i} = 1$, $e _ {1i} = \eta _ {i}$ and $e _ {2i} = S _ {i}$ with independent $U _ {i}$ uniform on ${\lbrace1, 2\rbrace}$ and Rademacher $S _ {i}, \eta _ {i}$, $\Sigma = 𝑰 _ {2}$ is diagonal and (11.8) holds, yet $𝔼[X _ {1i}e _ {2i}] = 3/2$ and $\sqrt{n}(\widehat{\beta} _ {\mathrm{sur},1} - \widehat{\beta} _ {\mathrm{ols},1}) \xrightarrow{d} \mathrm{N}(0, 0.036){}$). (2) *Exponent correction and skipped algebra*: Because $\Sigma = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {m}^{2})$ has variances $\sigma _ {j}^{2}$ on its diagonal, $\Sigma^{-1/2} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{-1}, \dots, \sigma _ {m}^{-1})$, so the right-hand factor in the proof should read $𝑫 _ {1} := \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{-1}𝑰 _ {k _ {1}}, \dots, \sigma _ {m}^{-1}𝑰 _ {k _ {m}})$ rather than $\sigma _ {j}^{-1/2}$: then $\Sigma^{-1/2}\bar{X} _ {i} = \bar{X} _ {i}𝑫 _ {1}$, $\bar{X} _ {i}^{\prime}\Sigma^{-1} = 𝑫 _ {1}^{2}\bar{X} _ {i}^{\prime}$, and assuming $\sum _ {i=1}^{n}X _ {ji}X _ {ji}^{\prime} \gt 0$ for all $j = 1, \dots, m$, $(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}Y _ {i}) = (𝑫 _ {1}^{2}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i})^{-1}(𝑫 _ {1}^{2}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}Y _ {i}) = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i})^{-1}𝑫 _ {1}^{-2}𝑫 _ {1}^{2}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}Y _ {i}) = \widehat{\beta} _ {\mathrm{ols}}$ (likewise, by Zyskind (1967, Theorem 1), GLS equals OLS whenever $\Sigma$ is block-diagonal and equations within each correlated block share the same column space $\mathop{\mathrm{col}}\nolimits(𝑿 _ {j}){}$).

**Note.** The next sentence factors Sigma^{-1/2} X_bar_i = X_bar_i diag{I\_{k_1} sigma_1^{-1/2}, ..., I\_{k_m} sigma_m^{-1/2}}, which cancels out of the GLS/SUR normal equations. Section 11.8 Equivalence of SUR and Least Squares. Source passage: Ch_11/Ch_11.md, lines 575-575; proof lines 576-576; manuscript p. 316.

**Note (references).** (1) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4339-L4502)

---

### Definition (11.9 Gaussian maximum likelihood estimator)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
Take the linear model under the assumption that the error is independent of the regressors and multivariate normally distributed. Thus $Y=\bar{X} \beta+e$ with $e \sim \mathrm{\nobreakspace N}(0, \Sigma)$. In this case we can consider the maximum likelihood estimator (MLE) of the coefficients.

It is convenient to reparameterize the covariance matrix in terms of its inverse $𝑺=\Sigma^{-1}$. With this reparameterization the conditional density of $Y$ given $X=x$ equals

$$
    f(y \mid x)=\frac{\mathop{\mathrm{det}}\nolimits(𝑺)^{1 / 2}}{(2 \pi)^{m / 2}} \exp \left(-\frac{1}{2}(y-x \beta)^{\prime} 𝑺(y-x \beta)\right) .
$$

The log-likelihood function for the sample is

$$
    \ell _ {n}(\beta, 𝑺)=-\frac{n m}{2} \log (2 \pi)+\frac{n}{2} \log (\mathop{\mathrm{det}}\nolimits(𝑺))-\frac{1}{2} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i} \beta\right)^{\prime} 𝑺\left(Y _ {i}-\bar{X} _ {i} \beta\right) .
$$

The maximum likelihood estimator ( $\widehat{\beta} _ {\mathrm{mle}}, \widehat{𝑺} _ {\mathrm{mle}}$ ) maximizes the log-likelihood function.

**Note (addendum).** Mathematical completion: The natural parameter domain of $\ell _ {n}(\beta, 𝑺)$ is $ℝ^{\bar{k}} \times 𝒮 _ {++}^{m}$, where $𝒮 _ {++}^{m} := \lbrace 𝑺 \in ℝ^{m \times m} : 𝑺^{\prime} = 𝑺,\thinspace 𝑺 \gt 0\rbrace$ is the open cone of symmetric positive definite precision matrices, under mutually independent observations $(Y _ {i}, X _ {1i}, \dots, X _ {mi}) _ {i=1}^{n}$ with $e _ {i} \mid X _ {i} \sim \mathrm{N} _ {m}(0, 𝑺^{-1})$. Crucially, a global maximizer of $\ell _ {n}(\beta, 𝑺)$ over $ℝ^{\bar{k}} \times 𝒮 _ {++}^{m}$ fails to exist whenever $\widehat{\Sigma}(\beta) := \frac{1}{n}\sum _ {i=1}^{n}(Y _ {i} - \bar{X} _ {i}\beta)(Y _ {i} - \bar{X} _ {i}\beta)^{\prime}$ is singular for some $\beta \in ℝ^{\bar{k}}$ (for instance whenever $n \le \max _ {1 \le j \le m} k _ {j}$ so equation $j$ can be fit with zero residuals, or whenever $n \lt m$): if $v \in \ker\widehat{\Sigma}(\beta)$ with $\Vert v\Vert = 1$, setting $𝑺 _ {t} := 𝑰 _ {m} + tvv^{\prime} \in 𝒮 _ {++}^{m}$ yields $\ell _ {n}(\beta, 𝑺 _ {t}) = -\frac{nm}{2}\log(2\pi) + \frac{n}{2}\log(1 + t) - \frac{n}{2}\mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}(\beta)) \to +\infty$ as $t \to +\infty$! Conversely, when $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ and $\inf _ {\beta \in ℝ^{\bar{k}}}\det\widehat{\Sigma}(\beta) \gt 0$ (which holds with probability ${1}$ under continuous error densities when $n \ge m + \bar{k}$, or when $n \ge m + k$ under common regressors with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; Magnus and Neudecker (2019, Theorem 15.4)), $\ell _ {n}$ is bounded above and attains its global maximum in $ℝ^{\bar{k}} \times 𝒮 _ {++}^{m}$.

**Note.** In the conditional density f(y &#124; x), x denotes the m x k_bar regressor array corresponding to X_bar_i in the sample log-likelihood. Section 11.9 Maximum Likelihood Estimator. Source passage: Ch_11/Ch_11.md, lines 580-594; manuscript p. 316.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (11.9 Gaussian MLE first-order equations and equivalence to iterated SUR)

**Depends on:** Definition (11.7 SUR and iterated SUR estimators), Result (11.8 equivalence of SUR and OLS with common regressors), Definition (11.9 Gaussian maximum likelihood estimator), Theorem A.6

**Regime.** i.i.d. observations; Y = X_bar beta + e with e independent of regressors and e ~ N(0, Sigma), Sigma > 0.

**Delivers.** Coupled normal equations for (beta_hat_mle, Sigma_hat_mle), exact equivalence of Gaussian MLE and iterated SUR, and reduction to OLS under common regressors.

**Statement.**
Solving and making the substitution $\widehat{\Sigma}=\widehat{𝑺}^{-1}$ we obtain

$$
    \begin{gathered}
    \widehat{\beta} _ {\mathrm{mle}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} Y _ {i}\right) \cr
    \widehat{\Sigma} _ {\mathrm{mle}}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)^{\prime} .
    \end{gathered}
$$

Notice that each equation refers to the other. Hence these are not closed-form expressions but can be solved via iteration. The solution is identical to the iterated SUR estimator. Thus the iterated SUR estimator is identical to MLE under normality.

Recall that the SUR estimator simplifies to OLS when the regressors are common across equations. The same occurs for the MLE. Thus when $\bar{X} _ {i}=𝑰 _ {m} \otimes X _ {i}^{\prime}$ we find that $\widehat{\beta} _ {\mathrm{mle}}=\widehat{\beta} _ {\mathrm{ols}}$ and $\widehat{\Sigma} _ {\mathrm{mle}}=\widehat{\Sigma} _ {\mathrm{ols}}$.

**Proof.**
The first order conditions are

$$
    0=\left.\frac{\partial}{\partial \beta} \ell _ {n}(\beta, 𝑺)\right\vert _ {\beta=\widehat{\beta}, 𝑺=\widehat{𝑺}}=\sum _ {i=1}^{n} \bar{X} _ {i} \widehat{𝑺}\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)
$$

and

$$
    0=\left.\frac{\partial}{\partial 𝑺} \ell _ {n}(\beta, \Sigma)\right\vert _ {\beta=\widehat{\beta}, 𝑺=\widehat{𝑺}}=\frac{n}{2} \widehat{𝑺}^{-1}-\frac{1}{2} \mathop{\mathrm{tr}}\nolimits\left(\sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)^{\prime}\right) .
$$

The second equation uses the matrix results $\frac{\partial}{\partial 𝑺} \log (\mathop{\mathrm{det}}\nolimits(𝑺))=𝑺^{-1}$ and $\frac{\partial}{\partial 𝑩} \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩)=𝑨^{\prime}$ from Appendix A.20.

**Note (printed slip).** In the first-order condition with respect to $\beta$, the right-hand side is printed as $\sum _ {i=1}^{n}\bar{X} _ {i}\widehat{𝑺}\left(Y _ {i}-\bar{X} _ {i}\widehat{\beta}\right)$; read $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{𝑺}\left(Y _ {i}-\bar{X} _ {i}\widehat{\beta}\right)$.

**Note (printed slip).** In the first-order condition with respect to $𝑺$, the argument is printed as $\ell _ {n}(\beta,\Sigma)$ and the matrix sum is wrapped inside $\mathop{\mathrm{tr}}\nolimits(\cdot)$; read $\ell _ {n}(\beta,𝑺)$ and $-\frac{1}{2}\sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i}\widehat{\beta}\right)\left(Y _ {i}-\bar{X} _ {i}\widehat{\beta}\right)^{\prime}$ without $\mathop{\mathrm{tr}}\nolimits(\cdot)$ (differentiating $\mathop{\mathrm{tr}}\nolimits(𝑺\sum _ {i=1}^{n}e _ {i}e _ {i}^{\prime})$ with respect to $𝑺$ removes the trace).

**Note (addendum).** Mathematical completion (rigorous matrix differentials, global concentration over $𝑺 \gt 0$, and uniqueness analysis): Assume $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ and $\widehat{\Sigma}(\beta) := \frac{1}{n}\sum _ {i=1}^{n}(Y _ {i} - \bar{X} _ {i}\beta)(Y _ {i} - \bar{X} _ {i}\beta)^{\prime} \gt 0$ for all $\beta \in ℝ^{\bar{k}}$. (1) *Symmetric matrix differentials*: Writing $\ell _ {n}(\beta, 𝑺) = -\frac{nm}{2}\log(2\pi) + \frac{n}{2}\log\det 𝑺 - \frac{n}{2}\mathop{\mathrm{tr}}\nolimits(𝑺\widehat{\Sigma}(\beta))$ on $ℝ^{\bar{k}} \times 𝒮 _ {++}^{m}$ and taking differentials for $(\mathrm{d}\beta, \mathrm{d}𝑺) \in ℝ^{\bar{k}} \times 𝒮^{m}$ ($\mathrm{d}𝑺^{\prime} = \mathrm{d}𝑺$) via $\mathrm{d}\log\det 𝑺 = \mathop{\mathrm{tr}}\nolimits(𝑺^{-1}\mathrm{d}𝑺)$ (Magnus and Neudecker (2019, Theorem 8.2); avoiding the off-diagonal symmetry $\text{factor-of-}{2}$ ambiguity in naive elementwise $\partial/\partial 𝑺$) gives $\mathrm{d}\ell _ {n}(\beta, 𝑺) = (\mathrm{d}\beta)^{\prime}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}𝑺(Y _ {i} - \bar{X} _ {i}\beta) + \frac{n}{2}\mathop{\mathrm{tr}}\nolimits((𝑺^{-1} - \widehat{\Sigma}(\beta))\mathrm{d}𝑺)$ (Magnus and Neudecker (2019, Theorem 15.1)). Because both $𝑺^{-1}$ and $\widehat{\Sigma}(\beta)$ are symmetric, $\mathop{\mathrm{tr}}\nolimits((𝑺^{-1} - \widehat{\Sigma}(\beta))\mathrm{d}𝑺) = 0$ for all $\mathrm{d}𝑺 \in 𝒮^{m}$ iff $𝑺^{-1} = \widehat{\Sigma}(\beta)$. (2) *Global maximization over* $𝑺 \in 𝒮 _ {++}^{m}$: For any fixed $\beta$ and any $𝑺 \in 𝒮 _ {++}^{m}$, let $\mu _ {1}, \dots, \mu _ {m} \gt 0$ be the eigenvalues of $\widehat{\Sigma}(\beta)^{1/2}𝑺\widehat{\Sigma}(\beta)^{1/2} \gt 0$; using $\log\mu _ {j} \le \mu _ {j} - 1$ with equality iff $\mu _ {j} = 1$ (an elementary consequence of the concavity of $\log$; Magnus and Neudecker (2019, Theorem 17.10)), $\ell _ {n}(\beta, 𝑺) - \ell _ {n}(\beta, \widehat{\Sigma}(\beta)^{-1}) = \frac{n}{2}\sum _ {j=1}^{m}(\log\mu _ {j} - \mu _ {j} + 1) \le 0$ with strict equality iff $𝑺 = \widehat{\Sigma}(\beta)^{-1}$, yielding the concentrated log-likelihood $\ell _ {n}^{c}(\beta) = -\frac{nm}{2}(\log(2\pi) + 1) - \frac{n}{2}\log\det\widehat{\Sigma}(\beta)$. (3) *Iterated SUR vs global MLE*: For each fixed $𝑺 \gt 0$, $\beta \mapsto \ell _ {n}(\beta, 𝑺)$ is strictly concave quadratic with unique maximizer $\widehat{\beta}(𝑺) = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}𝑺\bar{X} _ {i})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}𝑺Y _ {i})$, so alternating maximization (iterated SUR) satisfies $\ell _ {n}(\beta^{(t+1)}, 𝑺^{(t+1)}) \ge \ell _ {n}(\beta^{(t+1)}, 𝑺^{(t)}) \ge \ell _ {n}(\beta^{(t)}, 𝑺^{(t)})$ and its fixed points coincide with the stationary points of $\ell _ {n}^{c}(\beta)$ (Oberhofer and Kmenta (1974, Theorem 1); note that with distinct regressors across equations $\beta \mapsto \log\det\widehat{\Sigma}(\beta)$ can have multiple finite-sample local extrema, whereas under common regressors $\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$ with $𝑿^{\prime}𝑿 \gt 0$ and $\widehat{\Sigma} _ {\mathrm{ols}} \gt 0$, $\widehat{\Sigma}(\beta) = \widehat{\Sigma} _ {\mathrm{ols}} + \frac{1}{n}(𝑩 - \widehat{𝑩} _ {\mathrm{ols}})^{\prime}𝑿^{\prime}𝑿(𝑩 - \widehat{𝑩} _ {\mathrm{ols}}) \ge \widehat{\Sigma} _ {\mathrm{ols}}$ in Loewner order implies $\det\widehat{\Sigma}(\beta) \ge \det\widehat{\Sigma} _ {\mathrm{ols}}$ with equality iff $𝑩 = \widehat{𝑩} _ {\mathrm{ols}}$, proving $(\widehat{\beta} _ {\mathrm{ols}}, \widehat{\Sigma} _ {\mathrm{ols}})$ is the *unique global* Gaussian MLE).

**Note.** Section 11.9 differentiates the parameterized Gaussian log-likelihood with respect to beta and S = Sigma^{-1} immediately before solving for (beta_hat_mle, Sigma_hat_mle). Section 11.9 Maximum Likelihood Estimator. Source passage: Ch_11/Ch_11.md, lines 609-620; proof lines 595-607; manuscript p. 316.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Oberhofer, Walter and Jan Kmenta (1974): “A general procedure for obtaining maximum likelihood estimates in generalized regression models,” *Econometrica*, 42, 579-590. · [DOI 10.2307/1911792](https://doi.org/10.2307/1911792)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4780-L4926)

---

[Previous part](part_02.md) · [Next part](part_04.md)
