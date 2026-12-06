[Econometrics: records](../README.md) / [`ch11`](../ch11.md) / part 2 of 6

### Theorem 11.1

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.3 systems least squares estimator), Definition (11.5 projection condition and asymptotic score covariance), Exercise 11.4, Assumption 7.2

**Regime.** i.i.d. observations; equation-by-equation projection E[X_j e_j] = 0; finite fourth moments and positive definite regressor second-moment blocks; inherited: Assumption 7.2.

**Delivers.** Joint asymptotic normality sqrt(n)(beta_hat - beta) ->\_d N(0, V_beta) with sandwich covariance V_beta = Q^{-1} Omega Q^{-1}.

**Statement.**
**Theorem 11.1** Under Assumption 7.2, $\sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}=$ $𝑸^{-1} \Omega 𝑸^{-1}$ and

$$
    𝑸=𝔼\left[\bar{X}^{\prime} \bar{X}\right]=\left(\begin{array}{cccc}
    𝔼\left[X _ {1} X _ {1}^{\prime}\right] & 0 & \cdots & 0 \cr
    \vdots & \ddots & & \vdots \cr
    0 & 0 & \cdots & 𝔼\left[X _ {m} X _ {m}^{\prime}\right]
    \end{array}\right) .
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.4."

**Note (addendum).** Mathematical completion (multivariate hypotheses and omitted proof): Interpret `Assumption 7.2` for the $m$-equation system (11.1)–(11.2) as: $(Y _ {i}, X _ {1i}, \dots, X _ {mi}) _ {i=1}^{n}$ are i.i.d. Borel-measurable tuples satisfying $\max _ {1 \le j \le m}𝔼[Y _ {ji}^{4}] \lt \infty$, $\max _ {1 \le j \le m}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$, $𝑸 _ {jj} := 𝔼[X _ {ji}X _ {ji}^{\prime}] \gt 0$ for every $j = 1, \dots, m$, and equation-by-equation projection $\beta _ {j} = 𝑸 _ {jj}^{-1}𝔼[X _ {ji}Y _ {ji}]$ so $𝔼[X _ {j i}e _ {j i}] = 0$ (11.9) (moment conditions cannot be dropped altogether, although the limit needs only $𝔼[Y _ {ji}^{2}] \lt \infty$, $𝔼\Vert X _ {ji}\Vert^{2} \lt \infty$ and $𝔼[\Vert X _ {ji}\Vert^{2}e _ {ji}^{2}] \lt \infty$, which already make $\Omega$ finite in step (1) below: for $X _ {1i} \equiv 1$ and heavy-tailed centered Pareto($\alpha$) errors $e _ {1i}$ with $\alpha \in (1, 2)$, $𝔼[e _ {1i}^{2}] = \infty$ and $n^{1-1/\alpha}(\widehat{\beta} _ {1} - \beta _ {1})$ converges to a non-Gaussian $\alpha$-stable law). *Proof*: (1) By `Result (Loève's cr Inequality B.5)` and Cauchy–Schwarz, $𝔼[e _ {ji}^{4}] = 𝔼[(Y _ {ji} - X _ {ji}^{\prime}\beta _ {j})^{4}] \le 8(𝔼[Y _ {ji}^{4}] + \Vert\beta _ {j}\Vert^{4}𝔼\Vert X _ {ji}\Vert^{4}) \lt \infty$ for all $j = 1, \dots, m$. Hence the i.i.d. stacked score vectors $s _ {i} := \bar{X} _ {i}^{\prime}e _ {i} = (X _ {1i}^{\prime}e _ {1i}, \dots, X _ {mi}^{\prime}e _ {mi})^{\prime} \in ℝ^{\bar{k}}$ satisfy $𝔼[s _ {i}] = 0$ by (11.9) and $𝔼\Vert s _ {i}\Vert^{2} = \sum _ {j=1}^{m}𝔼[\Vert X _ {ji}\Vert^{2}e _ {ji}^{2}] \le \sum _ {j=1}^{m}(𝔼\Vert X _ {ji}\Vert^{4})^{1/2}(𝔼[e _ {ji}^{4}])^{1/2} \lt \infty$ by `Result (Cauchy-Schwarz Inequality B.32)`, so $\Omega = 𝔼[s _ {i}s _ {i}^{\prime}] \ge 0$ is finite and `Theorem 6.3` (with `Result (6.4 singular covariance in the CLT)` when $\Omega$ is singular) yields $\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}e _ {i} \xrightarrow{d} Z \sim \mathrm{N}(0, \Omega)$. (2) Since $𝔼\Vert\bar{X} _ {i}^{\prime}\bar{X} _ {i}\Vert _ {F} \le \sum _ {j=1}^{m}𝔼\Vert X _ {ji}\Vert^{2} \lt \infty$, `Theorem 6.2` gives $\widehat{𝑸} := \frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} \xrightarrow{p} 𝑸 = \mathop{\mathrm{diag}}\nolimits(𝑸 _ {11}, \dots, 𝑸 _ {mm})$. Because each $𝑸 _ {jj} \gt 0$, $\det(𝑸) = \prod _ {j=1}^{m}\det(𝑸 _ {jj}) \gt 0$ (`Theorem A.1` part 6), so $𝑸 \gt 0$, $ℙ(\det(\widehat{𝑸}) \gt 0) \to 1$, and `Theorem 6.6` gives $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$. (3) On $\lbrace\det(\widehat{𝑸}) \gt 0\rbrace$, `Result (11.3 matrix representation of systems least squares)` gives $\sqrt{n}(\widehat{\beta} - \beta) = \widehat{𝑸}^{-1}\bigl(\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}e _ {i}\bigr)$, so `Theorem 6.7` and `Theorem 5.2` yield $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} 𝑸^{-1}Z \sim \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1}) = \mathrm{N}(0, 𝑽 _ {\beta})$.

**Note.** The book defers the proof to Exercise 11.4, which is marked UNVERIFIED (an exercise posed without a solution). Section 11.5 precedes the box with the central limit theorem for the stacked score vector n^{-1/2} sum\_{i=1}^n X_bar_i' e_i ->\_d N(0, Omega). Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 351-359; manuscript p. 312.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L1591-L2010)

---

### Result (11.5 asymptotic variance simplifications with common regressors)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.5 simplifications of asymptotic score covariance), Theorem 11.1, Exercise 11.5, Exercise 11.6, Assumption 7.2

**Regime.** i.i.d. common-regressor system X_j = X under Assumption 7.2, without or with conditional homoskedasticity (11.8); inherited: Assumption 7.2.

**Delivers.** Kronecker-product simplifications Q = I_m otimes E[XX'] (11.13) and V_beta = Sigma otimes (E[XX'])^{-1} (11.14).

**Statement.**
When the regressors are common the matrix $𝑸$ simplifies as

$$
    𝑸=𝑰 _ {m} \otimes 𝔼\left[X X^{\prime}\right] \qquad (11.13)
$$

(See Exercise 11.5).

If both the regressors are common and the errors are conditionally homoskedastic (11.8) then we have the simplification

$$
    𝑽 _ {\beta}=\Sigma \otimes\left(𝔼\left[X X^{\prime}\right]\right)^{-1} \qquad (11.14)
$$

(see Exercise 11.6).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "(See Exercise 11.5)" and "(see Exercise 11.6)".

**Note (addendum).** Mathematical completion (omitted proofs of (11.13) and (11.14)): Assume common regressors $X _ {ji} = X _ {i} \in ℝ^{k}$ under `Assumption 7.2`, so $𝑸 _ {XX} := 𝔼[XX^{\prime}] \gt 0$ is finite and nonsingular. (1) *Proof of (11.13)*: Substituting $\bar{X} = 𝑰 _ {m} \otimes X^{\prime}$ and applying `Theorem A.7` parts 4 and 2 gives $\bar{X}^{\prime}\bar{X} = (𝑰 _ {m} \otimes X)(𝑰 _ {m} \otimes X^{\prime}) = 𝑰 _ {m} \otimes (XX^{\prime})$; taking expectations entrywise yields $𝑸 = 𝔼[𝑰 _ {m} \otimes XX^{\prime}] = 𝑰 _ {m} \otimes 𝔼[XX^{\prime}]$. Note also that even without conditional homoskedasticity (11.8), combining (11.13) and (11.11) via `Theorem A.7` part 7 ($𝑸^{-1} = 𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1}$; Magnus and Neudecker (2019, eq. (2.8))) simplifies the sandwich variance to $𝑽 _ {\beta} = (𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1})𝔼[ee^{\prime} \otimes XX^{\prime}] (𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1})$. (2) *Proof of (11.14)*: When conditional homoskedasticity (11.8) $𝔼[ee^{\prime} \mid X] = \Sigma$ also holds, substituting (11.12) $\Omega = \Sigma \otimes 𝑸 _ {XX}$ into $𝑽 _ {\beta} = 𝑸^{-1}\Omega 𝑸^{-1}$ and applying `Theorem A.7` part 2 twice gives $𝑽 _ {\beta} = (𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1})(\Sigma \otimes 𝑸 _ {XX})(𝑰 _ {m} \otimes 𝑸 _ {XX}^{-1}) = (𝑰 _ {m}\Sigma 𝑰 _ {m}) \otimes (𝑸 _ {XX}^{-1}𝑸 _ {XX}𝑸 _ {XX}^{-1}) = \Sigma \otimes (𝔼[XX^{\prime}])^{-1}$.

**Note.** The book defers the derivations to Exercise 11.5 and Exercise 11.6, and Theorem 11.1 defers its proof to Exercise 11.4; Exercise 11.4, Exercise 11.5, and Exercise 11.6 are marked UNVERIFIED (exercises posed without solutions). Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 363-377; manuscript p. 312.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2014-L2076)

---

### Definition (11.5 plug-in estimator of cross-equation parameter function)

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.3 systems least squares estimator)

**Statement.**
Sometimes we are interested in parameters $\theta=r\left(\beta _ {1}, \ldots, \beta _ {m}\right)=r(\beta)$ which are functions of the coefficients from multiple equations. In this case the least squares estimator of $\theta$ is $\widehat{\theta}=r(\widehat{\beta})$.

**Note (addendum).** Mathematical completion: When $r : U \to ℝ^{q}$ is defined only on an open subset $U \subseteq ℝ^{\bar{k}}$ containing the true parameter $\beta$ (for example, cross-equation ratios $\beta _ {1\ell}/\beta _ {2\ell}$ where $\beta _ {2\ell} \ne 0$), extend $r$ Borel-measurably to all of $ℝ^{\bar{k}}$ in `Mathlib` / `StatLean` so that $\widehat{\theta} = r(\widehat{\beta})$ is a well-defined measurable random vector at every finite $n$, with $ℙ(\widehat{\beta} \in U) \to 1$ whenever $\widehat{\beta} \xrightarrow{p} \beta \in U$.

**Note.** Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 379-379; manuscript p. 312.

---

### Theorem 11.2

**Depends on:** Theorem 11.1, Definition (11.5 plug-in estimator of cross-equation parameter function), Exercise 11.7, Assumption 7.2, Assumption 7.3

**Regime.** i.i.d. observations; finite fourth moments, positive definite regressor second-moment blocks, and continuously differentiable parameter transformation r(beta); inherited: Assumption 7.2, Assumption 7.3.

**Delivers.** Delta-method asymptotic normality sqrt(n)(theta_hat - theta) ->\_d N(0, R' V_beta R) for functions of coefficients across multiple equations.

**Statement.**
**Theorem 11.2** Under Assumptions 7.2 and 7.3, $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\theta}\right)$ where $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹$ and $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$.

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.7."

**Note (addendum).** Mathematical completion (omitted proof and rank clarification): Assume the $m$-equation `Assumption 7.2` of `Theorem 11.1` and `Assumption 7.3` on $ℝ^{\bar{k}}$, meaning $r : U \to ℝ^{q}$ is continuously differentiable on an open neighborhood $U \subseteq ℝ^{\bar{k}}$ of $\beta$ with $\bar{k} \times q$ transposed Jacobian $𝑹(b) := \frac{\partial}{\partial b}r(b)^{\prime}$ and $𝑹 := 𝑹(\beta)$ (differentiability at $\beta$ is indispensable: for $r(b) = \vert b _ {1} - b _ {2}\vert$ when $\beta _ {1} = \beta _ {2}$ and $\mathop{\mathrm{var}}\nolimits(\widehat{\beta} _ {1} - \widehat{\beta} _ {2}) \gt 0$, $\sqrt{n}(\widehat{\theta} - \theta)$ converges to a folded normal $\vert\mathrm{N}(0, \sigma^{2})\vert$ rather than $\mathrm{N}(0, 𝑽 _ {\theta})$; note also that the distributional limit $\mathrm{N}(0, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$ holds without requiring $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, whereas $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ together with ${\Omega \gt 0}$ ensures $𝑽 _ {\theta} \gt 0$ for Wald inference). *Proof* (cf. van der Vaart (1998, Theorem 3.1)): By `Theorem 11.1`, $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\beta})$, so $\Vert\widehat{\beta} - \beta\Vert = O _ {p}(n^{-1/2}) = o _ {p}(1)$. Fix a convex open ball $B(\beta, \delta) \subseteq U$, so $ℙ(\widehat{\beta} \in B(\beta, \delta)) \to 1$. On $\lbrace\widehat{\beta} \in B(\beta, \delta)\rbrace$, applying the scalar Mean Value Theorem to each coordinate $r _ {\ell}$ ($\ell = 1, \dots, q$) gives $r _ {\ell}(\widehat{\beta}) - r _ {\ell}(\beta) = \nabla r _ {\ell}(\widetilde{\beta} _ {n,\ell})^{\prime}(\widehat{\beta} - \beta)$ for $\widetilde{\beta} _ {n,\ell}$ on the line segment between $\beta$ and $\widehat{\beta}$. Since $\Vert\widetilde{\beta} _ {n,\ell} - \beta\Vert \le \Vert\widehat{\beta} - \beta\Vert \xrightarrow{p} 0$ and $\nabla r _ {\ell}$ is continuous at $\beta$, stacking $\widetilde{𝑹} _ {n} := [\nabla r _ {1}(\widetilde{\beta} _ {n,1}), \dots, \nabla r _ {q}(\widetilde{\beta} _ {n,q})]$ yields $\widetilde{𝑹} _ {n} \xrightarrow{p} 𝑹$ by `Theorem 6.6` and $\sqrt{n}(\widehat{\theta} - \theta) = \widetilde{𝑹} _ {n}^{\prime}\sqrt{n}(\widehat{\beta} - \beta) + o _ {p}(1) \xrightarrow{d} 𝑹^{\prime}Z \sim \mathrm{N}(0, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$ by `Theorem 6.7` and `Theorem 5.2` (equivalently via `Theorem 6.8`).

**Note.** The book defers the proof to Exercise 11.7, and Theorem 11.1 (which supplies V_beta) defers its proof to Exercise 11.4; both Exercise 11.4 and Exercise 11.7 are marked UNVERIFIED (exercises posed without solutions). Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 382-382; manuscript p. 312.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2080-L2203)

---

### Definition (11.6 covariance matrix estimators for systems least squares)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Definition (11.3 systems residual vector and error covariance estimator)

**Statement.**
From the finite sample and asymptotic theory we can construct appropriate estimators for the variance of $\widehat{\beta}$. In the general case we have

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} \bar{X} _ {i}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} .
$$

Under conditional homoskedasticity (11.8) an appropriate estimator is

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma} \bar{X} _ {i}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} .
$$

When the regressors are common then these estimators equal

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(𝑰 _ {m} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(\sum _ {i=1}^{n}\left(\widehat{e} _ {i} \widehat{e} _ {i}^{\prime} \otimes X _ {i} X _ {i}^{\prime}\right)\right)\left(𝑰 _ {m} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right)
$$

and $\widehat{𝑽} _ {\widehat{\beta}}^{0}=\widehat{\Sigma} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}$, respectively.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} . \qquad (11.5)
$$

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Note (addendum).** Mathematical completion: On the nonsingular-design event $\lbrace\overline{𝑿}^{\prime}\overline{𝑿} \gt 0\rbrace$, both $\widehat{𝑽} _ {\widehat{\beta}} \ge 0$ and $\widehat{𝑽} _ {\widehat{\beta}}^{0} \ge 0$ are symmetric positive semidefinite because $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i} \ge 0$ and $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime} \ge 0$. Under common regressors ($\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$, $𝑿^{\prime}𝑿 \gt 0$), `Theorem A.7` parts 2, 4, and 7 yield $\overline{𝑿}^{\prime}\overline{𝑿} = 𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)$, $\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i} = \widehat{e} _ {i}\widehat{e} _ {i}^{\prime} \otimes X _ {i}X _ {i}^{\prime}$, and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}\bar{X} _ {i} = \widehat{\Sigma} \otimes (𝑿^{\prime}𝑿)$, so $(𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1})(\widehat{\Sigma} \otimes 𝑿^{\prime}𝑿)(𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1}) = \widehat{\Sigma} \otimes (𝑿^{\prime}𝑿)^{-1}$. Following `Definition (7.8 exact and asymptotic covariance notation)`, $\widehat{𝑽} _ {\widehat{\beta}}$ estimates the finite-sample covariance $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ ($O _ {p}(n^{-1}){}$), whereas $n\widehat{𝑽} _ {\widehat{\beta}}$ estimates the asymptotic covariance $𝑽 _ {\beta}$.

**Note.** Section 11.6 Covariance Matrix Estimation. Source passage: Ch_11/Ch_11.md, lines 390-408; manuscript p. 312-313.

---

### Definition (11.6 delta-method covariance matrix estimators)

**Depends on:** Definition (11.5 plug-in estimator of cross-equation parameter function), Definition (11.6 covariance matrix estimators for systems least squares)

**Statement.**
Covariance matrix estimators for $\widehat{\theta}$ are found as

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}} & =\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹} \cr
    \widehat{𝑽} _ {\widehat{\theta}}^{0} & =\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}}^{0} \widehat{𝑹} \cr
    \widehat{𝑹} & =\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $r$ is continuously differentiable on an open neighborhood $U \subseteq ℝ^{\bar{k}}$ of $\beta$ (with Borel-measurable extension outside $U$), $\widehat{𝑽} _ {\widehat{\theta}} \ge 0$ and $\widehat{𝑽} _ {\widehat{\theta}}^{0} \ge 0$ inherit symmetry and positive semidefiniteness from $\widehat{𝑽} _ {\widehat{\beta}}$ and $\widehat{𝑽} _ {\widehat{\beta}}^{0}$. Moreover, under `Theorem 11.2` and `Theorem 11.3`, $\widehat{\beta} \xrightarrow{p} \beta$ and continuity of $b \mapsto \frac{\partial}{\partial b}r(b)^{\prime}$ at $\beta$ imply $\widehat{𝑹} \xrightarrow{p} 𝑹$ by `Theorem 6.6`, so $n\widehat{𝑽} _ {\widehat{\theta}} = \widehat{𝑹}^{\prime}(n\widehat{𝑽} _ {\widehat{\beta}})\widehat{𝑹} \xrightarrow{p} 𝑹^{\prime}𝑽 _ {\beta}𝑹 = 𝑽 _ {\theta}$ and $n\widehat{𝑽} _ {\widehat{\theta}}^{0} \xrightarrow{p} 𝑹^{\prime}𝑽 _ {\beta}^{0}𝑹$ (with $n\widehat{𝑽} _ {\widehat{\theta}} \gt 0$ w.p.a. 1 whenever $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ and ${\Omega \gt 0}$).

**Note.** Section 11.6 Covariance Matrix Estimation. Source passage: Ch_11/Ch_11.md, lines 410-418; manuscript p. 313.

---

### Theorem 11.3

**Depends on:** Theorem 11.1, Definition (11.6 covariance matrix estimators for systems least squares), Exercise 11.8, Assumption 7.2

**Regime.** i.i.d. observations; finite fourth moments and positive definite regressor second-moment blocks; inherited: Assumption 7.2.

**Delivers.** Consistency in probability of scaled robust and homoskedastic covariance estimators n V_hat\_{beta_hat} ->\_p V_beta and n V_hat\_{beta_hat}^0 ->\_p V_beta^0.

**Statement.**
**Theorem 11.3** Under Assumption 7.2, $n \widehat{𝑽} _ {\widehat{\beta}} \underset{p}{\longrightarrow} 𝑽 _ {\beta}$ and $n \widehat{𝑽} _ {\widehat{\beta}}^{0} \xrightarrow[p]{ } 𝑽 _ {\beta}^{0}$.

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.8."

**Note (addendum).** Mathematical completion (omitted proof of consistency of $n\widehat{𝑽} _ {\widehat{\beta}}$ and $n\widehat{𝑽} _ {\widehat{\beta}}^{0}$): Under the $m$-equation `Assumption 7.2` of `Theorem 11.1` (note that conditional homoskedasticity (11.8) is *not* needed for $n\widehat{𝑽} _ {\widehat{\beta}}^{0} \xrightarrow{p} 𝑽 _ {\beta}^{0} := 𝑸^{-1}𝔼[\bar{X} _ {i}^{\prime}\Sigma\bar{X} _ {i}]𝑸^{-1}$ with $\Sigma := 𝔼[e _ {i}e _ {i}^{\prime}]$, though $𝑽 _ {\beta}^{0} = 𝑽 _ {\beta}$ holds under (11.8); fourth moments cannot be dropped altogether for $n\widehat{𝑽} _ {\widehat{\beta}}$ since $𝔼[\Vert X _ {1i}\Vert^{2}e _ {1i}^{2}] = \infty$ destroys finiteness of $\Omega$, although this example only shows that $𝔼[\Vert X _ {ji}\Vert^{2}e _ {ji}^{2}] \lt \infty$ is necessary), set $\Delta _ {n} := \widehat{\beta} - \beta = O _ {p}(n^{-1/2}) = o _ {p}(1)$ (`Theorem 11.1`) so $\widehat{e} _ {i} = e _ {i} - \bar{X} _ {i}\Delta _ {n}$ and $\widehat{𝑸} := \frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} \xrightarrow{p} 𝑸 \gt 0$ with $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$. (1) *Consistency of* $\widehat{\Sigma}$ *and* $n\widehat{𝑽} _ {\widehat{\beta}}^{0}$: Expanding $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}e _ {i}e _ {i}^{\prime} - \frac{1}{n}\sum _ {i=1}^{n}e _ {i}(\bar{X} _ {i}\Delta _ {n})^{\prime} - \frac{1}{n}\sum _ {i=1}^{n}(\bar{X} _ {i}\Delta _ {n})e _ {i}^{\prime} + \frac{1}{n}\sum _ {i=1}^{n}(\bar{X} _ {i}\Delta _ {n})(\bar{X} _ {i}\Delta _ {n})^{\prime}$, `Theorem 6.2` gives $\frac{1}{n}\sum _ {i=1}^{n}e _ {i}e _ {i}^{\prime} \xrightarrow{p} \Sigma$, while $\Vert\frac{1}{n}\sum _ {i=1}^{n}e _ {i}(\bar{X} _ {i}\Delta _ {n})^{\prime}\Vert _ {F} \le \Vert\Delta _ {n}\Vert\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert e _ {i}\Vert\thinspace\Vert\bar{X} _ {i}\Vert _ {F}\bigr) = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$ and $\Vert\frac{1}{n}\sum _ {i=1}^{n}(\bar{X} _ {i}\Delta _ {n})(\bar{X} _ {i}\Delta _ {n})^{\prime}\Vert _ {F} \le \Vert\Delta _ {n}\Vert^{2}\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert\bar{X} _ {i}\Vert _ {F}^{2}\bigr) = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$ by `Result (Cauchy-Schwarz Inequality B.32)`, so $\widehat{\Sigma} \xrightarrow{p} \Sigma$. Next, $\widehat{\Omega}^{0} := \frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}\bar{X} _ {i}$ satisfies $\Vert\widehat{\Omega}^{0} - \frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma\bar{X} _ {i}\Vert \le \Vert\widehat{\Sigma} - \Sigma\Vert\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert\bar{X} _ {i}\Vert^{2}\bigr) = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$ by sub-multiplicativity (`Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`), while $\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma\bar{X} _ {i} \xrightarrow{p} 𝔼[\bar{X} _ {i}^{\prime}\Sigma\bar{X} _ {i}]$ by `Theorem 6.2`, so `Theorem 6.6` gives $n\widehat{𝑽} _ {\widehat{\beta}}^{0} = \widehat{𝑸}^{-1}\widehat{\Omega}^{0}\widehat{𝑸}^{-1} \xrightarrow{p} 𝑽 _ {\beta}^{0}$. (2) *Consistency of* $n\widehat{𝑽} _ {\widehat{\beta}}$: Let $\widehat{\Omega} := \frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i}$ and $\widetilde{\Omega} := \frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i} \xrightarrow{p} \Omega$ (`Theorem 6.2`, since $𝔼\Vert\bar{X} _ {i}^{\prime}e _ {i}\Vert^{2} \lt \infty$). Using $\Vert\bar{X} _ {i}\Vert \le \Vert\bar{X} _ {i}\Vert _ {F}$, the triangle inequality and sub-multiplicativity yield $\Vert\widehat{\Omega} - \widetilde{\Omega}\Vert \le 2\Vert\Delta _ {n}\Vert\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert\bar{X} _ {i}\Vert _ {F}^{3}\Vert e _ {i}\Vert\bigr) + \Vert\Delta _ {n}\Vert^{2}\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert\bar{X} _ {i}\Vert _ {F}^{4}\bigr)$. By `Result (Hölder's Inequality B.31)` with exponents $(4/3, 4)$, $𝔼[\Vert\bar{X} _ {i}\Vert _ {F}^{3}\Vert e _ {i}\Vert] \le (𝔼\Vert\bar{X} _ {i}\Vert _ {F}^{4})^{3/4}(𝔼\Vert e _ {i}\Vert^{4})^{1/4} \lt \infty$, where $𝔼\Vert\bar{X} _ {i}\Vert _ {F}^{4} = 𝔼[(\sum _ {j=1}^{m}\Vert X _ {ji}\Vert^{2})^{2}] \le m\sum _ {j=1}^{m}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$ and $𝔼\Vert e _ {i}\Vert^{4} \le m\sum _ {j=1}^{m}𝔼[e _ {ji}^{4}] \lt \infty$. Thus both sample averages are $O _ {p}(1)$ by `Theorem 6.2`, giving $\widehat{\Omega} \xrightarrow{p} \Omega$ and $n\widehat{𝑽} _ {\widehat{\beta}} = \widehat{𝑸}^{-1}\widehat{\Omega}\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}\Omega 𝑸^{-1} = 𝑽 _ {\beta}$ by `Theorem 6.6`.

**Note.** The book defers the proof to Exercise 11.8, and Theorem 11.1 defers its proof to Exercise 11.4; both Exercise 11.4 and Exercise 11.8 are marked UNVERIFIED (exercises posed without solutions). Here V_beta^0 = Q^{-1} E[X_bar_i' Sigma X_bar_i] Q^{-1} denotes the homoskedastic asymptotic variance matrix obtained by substituting (11.10) into V_beta = Q^{-1} Omega Q^{-1}. Section 11.6 Covariance Matrix Estimation. Source passage: Ch_11/Ch_11.md, lines 420-420; manuscript p. 313.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2207-L2698)

---

### Definition (11.7 systems GLS estimator)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
Consider the systems regression model under the conditional expectation and homoskedasticity assumptions

$$
    \begin{aligned}
    Y & =\bar{X} \beta+e  \qquad (11.15)\cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e e^{\prime} \mid X\right] & =\Sigma .
    \end{aligned}
$$

Since the errors are correlated across equations we consider estimation by Generalized Least Squares (GLS). To derive the estimator, premultiply (11.15) by $\Sigma^{-1 / 2}$ so that the transformed error vector is i.i.d. with covariance matrix $𝑰 _ {m}$. Then apply least squares and rearrange to find

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} Y _ {i}\right) . \qquad (11.16)
$$

(see Exercise 11.9). Another approach is to take the vector representation

$$
    𝒀=\overline{𝑿} \beta+𝒆
$$

and calculate that the equation error $𝒆$ has variance $𝔼\left[𝒆 𝒆^{\prime}\right]=𝑰 _ {n} \otimes \Sigma$. Premultiply the equation by $𝑰 _ {n} \otimes$ $\Sigma^{-1 / 2}$ so that the transformed error has covariance matrix $𝑰 _ {n m}$ and then apply least squares to find

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) 𝒀\right) \qquad (11.17)
$$

(see Exercise 11.10).

**Note (addendum).** Mathematical completion: Well-posedness of (11.16) and (11.17) requires $\Sigma \in ℝ^{m \times m}$ to be symmetric positive definite (${\Sigma \gt 0}$, so the symmetric square root $\Sigma^{-1/2} \gt 0$ exists by `Definition (A.13 matrix square root)` and $𝑰 _ {n} \otimes \Sigma \gt 0$ with $(𝑰 _ {n} \otimes \Sigma)^{-1/2} = 𝑰 _ {n} \otimes \Sigma^{-1/2}$ by `Theorem A.7` parts 2, 7, and 8; Horn and Johnson (1991, Theorem 4.2.12)) and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {j}) = k _ {j}$ for all $j = 1, \dots, m$, which suffices for $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \gt 0$ because $c^{\prime}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i})c = \Vert(𝑰 _ {n} \otimes \Sigma^{-1/2})\overline{𝑿}c\Vert^{2} \ge \lambda _ {\max}(\Sigma)^{-1}\Vert\overline{𝑿}c\Vert^{2} \gt 0$ for every $c \in ℝ^{\bar{k}} \setminus \lbrace0\rbrace$). Note two precision points in the text: under (11.15) and mutual independence across $i = 1, \dots, n$, the transformed errors $\tilde{e} _ {i} := \Sigma^{-1/2}e _ {i}$ satisfy $𝔼[\tilde{e} _ {i} \mid X _ {i}] = 0$ and $𝔼[\tilde{e} _ {i}\tilde{e} _ {i}^{\prime} \mid X _ {i}] = 𝑰 _ {m}$ (conditionally homoskedastic and uncorrelated across $i$, though not necessarily identically distributed beyond second moments unless $(e _ {i} \mid X _ {i})$ is), and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿 _ {\mathrm{all}}] = 𝑰 _ {n} \otimes \Sigma$ implies by the Gauss–Markov theorem (`Theorem 4.4` applied to $(𝑰 _ {n} \otimes \Sigma^{-1/2})𝒀 = (𝑰 _ {n} \otimes \Sigma^{-1/2})\overline{𝑿}\beta + (𝑰 _ {n} \otimes \Sigma^{-1/2})𝒆$) that $\widehat{\beta} _ {\mathrm{gls}}$ is the exact finite-sample BLUE conditional on $𝑿 _ {\mathrm{all}}$ with $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{gls}} \mid 𝑿 _ {\mathrm{all}}] = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i})^{-1}$.

**Note.** Exercises 11.9 and 11.10 ask the reader to verify that premultiplying by Sigma^{-1/2} and I_n otimes Sigma^{-1/2} yields (11.16) and (11.17). Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 426-454; manuscript p. 313.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (1991). Topics in Matrix Analysis. Cambridge University Press. · [DOI 10.1017/CBO9780511840371](https://doi.org/10.1017/CBO9780511840371) · ISBN 0-521-30587-X

---

### Result (11.7 equivalence of sum and matrix GLS expressions)

**Depends on:** Definition (11.7 systems GLS estimator), Theorem A.7

**Regime.** Deterministic sample matrix algebra with invertible m x m covariance matrix Sigma; no moment condition.

**Delivers.** Exact algebraic equality between the observation-sum GLS formula (11.16) and stacked Kronecker GLS formula (11.17).

**Statement.**
Expressions (11.16) and (11.17) are algebraically equivalent.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} Y _ {i}\right) . \qquad (11.16)
$$

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) 𝒀\right) \qquad (11.17)
$$

**Proof.**
To see the equivalence, observe that

$$
    \begin{aligned}
    \overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) \overline{𝑿} & =\left(\begin{array}{lll}
    \bar{X} _ {1}^{\prime} & \cdots & \bar{X} _ {n}^{\prime}
    \end{array}\right)\left(\begin{array}{cccc}
    \Sigma^{-1} & 0 & \cdots & 0 \cr
    \vdots & \Sigma^{-1} & & \vdots \cr
    0 & 0 & \cdots & \Sigma^{-1}
    \end{array}\right)\left(\begin{array}{c}
    \bar{X} _ {1} \cr
    \vdots \cr
    \bar{X} _ {n}
    \end{array}\right) \cr
    & =\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \Sigma^{-1} \bar{X} _ {i}
    \end{aligned}
$$

and

$$
    \begin{aligned}
    \overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) 𝒀 & =\left(\begin{array}{ccc}
    \bar{X} _ {1}^{\prime} & \cdots & \bar{X} _ {n}^{\prime}
    \end{array}\right)\left(\begin{array}{cccc}
    \Sigma^{-1} & 0 & \cdots & 0 \cr
    \vdots & \Sigma^{-1} & & \vdots \cr
    0 & 0 & \cdots & 0^{-1}
    \end{array}\right)\left(\begin{array}{c}
    Y _ {1} \cr
    \vdots \cr
    Y _ {n}
    \end{array}\right) \cr
    & =\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \Sigma^{-1} Y _ {i} .
    \end{aligned}
$$

**Note (printed slip).** In the second block-diagonal matrix of the derivation, the lower-right block is printed as $0^{-1}$; read $\Sigma^{-1}$.

**Note (addendum).** Mathematical completion: Assume deterministically that $\Sigma \in ℝ^{m \times m}$ is nonsingular and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \in ℝ^{\bar{k} \times \bar{k}}$ is nonsingular (when ${\Sigma \gt 0}$ is symmetric positive definite, nonsingularity of $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}$ is equivalent to $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$; for an indefinite nonsingular $\Sigma$, however, $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}$ can be singular even when $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$). By `Definition (A.21 Kronecker product)`, $𝑰 _ {n} \otimes \Sigma^{-1} = \mathop{\mathrm{diag}}\nolimits(\Sigma^{-1}, \dots, \Sigma^{-1})$ consists of $n$ diagonal $m \times m$ blocks equal to $\Sigma^{-1}$ (correcting $0^{-1}$ to $\Sigma^{-1}$ in the second display), so partitioned multiplication of $\overline{𝑿}^{\prime} = [\bar{X} _ {1}^{\prime}, \dots, \bar{X} _ {n}^{\prime}]$ with $𝑰 _ {n} \otimes \Sigma^{-1}$ yields $[\bar{X} _ {1}^{\prime}\Sigma^{-1}, \dots, \bar{X} _ {n}^{\prime}\Sigma^{-1}]$, whose right-multiplications by $\overline{𝑿}$ and $𝒀$ equal $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}$ and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}Y _ {i}$, respectively.

**Note.** Section 11.7 expands both Kronecker quadratic forms immediately after asserting the equivalence. Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 456-456; proof lines 457-493; manuscript p. 314.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2702-L2741)

---

### Definition (11.7 SUR and iterated SUR estimators)

**Depends on:** Definition (11.3 systems residual vector and error covariance estimator), Definition (11.7 systems GLS estimator)

**Statement.**
Since $\Sigma$ is unknown it must be replaced by an estimator. Using $\widehat{\Sigma}$ from (11.5) we obtain a feasible GLS estimator.

$$
    \begin{aligned}
    \widehat{\beta} _ {\text {sur }} & =\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} Y _ {i}\right) \cr
    & =\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \widehat{\Sigma}^{-1}\right) \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \widehat{\Sigma}^{-1}\right) 𝒀\right) . \qquad (11.18)
    \end{aligned}
$$

This is the **Seemingly Unrelated Regression (SUR)** estimator as introduced by Zellner (1962).

The estimator $\widehat{\Sigma}$ can be updated by calculating the SUR residuals $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\text {sur }}$ and the covariance matrix estimator $\widehat{\Sigma}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime}$. Substituted into (11.18) we obtain an iterated SUR estimator. This can be iterated until convergence.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} . \qquad (11.5)
$$

**Note (printed slip).** In the iterated SUR update, the residual vector is printed as $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i}^{\prime}\widehat{\beta} _ {\text{sur}}$; read $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i}\widehat{\beta} _ {\text{sur}}$.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of (11.18) requires both $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime} \gt 0$ (which requires $n \ge m + \mathop{\mathrm{dim}}\nolimits\bigcap _ {j=1}^{m}\mathop{\mathrm{col}}\nolimits(𝑿 _ {j})$, hence $n \ge m + k$ under common regressors, and linearly independent OLS residual columns across the $m$ equations) and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ (which then ensures $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i} \gt 0$); in `Mathlib` / `StatLean`, Borel-measurable total-inverse conventions define $\widehat{\beta} _ {\mathrm{sur}}$ everywhere on $\Omega$ while agreeing with (11.18) on $\lbrace\widehat{\Sigma} \gt 0\rbrace \cap \lbrace\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}\rbrace$ (whose probability approaches ${1}$ whenever $\widehat{\Sigma} \xrightarrow{p} \Sigma \gt 0$ and $\widehat{𝑸} \xrightarrow{p} 𝑸 \gt 0$). For iterated SUR ($\beta^{(0)} = \widehat{\beta} _ {\mathrm{ols}}$, $\Sigma^{(t)} = \frac{1}{n}\sum _ {i=1}^{n}(Y _ {i} - \bar{X} _ {i}\beta^{(t-1)})(Y _ {i} - \bar{X} _ {i}\beta^{(t-1)})^{\prime}$, $\beta^{(t)} = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\Sigma^{(t)})^{-1}\bar{X} _ {i})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\Sigma^{(t)})^{-1}Y _ {i}){}$), every $\text{fixed-}T$ iterate $\beta^{(T)}$ satisfies $\sqrt{n}(\beta^{(T)} - \widehat{\beta} _ {\mathrm{gls}}) = o _ {p}(1)$ under the conditions of `Theorem 11.4`, and when $\inf _ {\beta}\det\widehat{\Sigma}(\beta) \gt 0$ each step monotonically increases the Gaussian log-likelihood (Oberhofer and Kmenta (1974, Theorem 1)).

**Note.** In Stata, the seemingly unrelated regressions estimator is implemented using the sureg command. Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 495-506; manuscript p. 314.

**Note (references).** (1) Oberhofer, Walter and Jan Kmenta (1974): “A general procedure for obtaining maximum likelihood estimates in generalized regression models,” *Econometrica*, 42, 579-590. · [DOI 10.2307/1911792](https://doi.org/10.2307/1911792) (2) Zellner, Arnold (1962): “An efficient method of estimating seemingly unrelated regressions, and tests for aggregation bias,” *Journal of the American Statistical Association*, 57, 348-368. · [DOI 10.1080/01621459.1962.10480664](https://doi.org/10.1080/01621459.1962.10480664)

---

[Previous part](part_01.md) · [Next part](part_03.md)
