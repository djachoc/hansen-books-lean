<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch13.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 28 entries (28 Exercise); 28 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 13.1

**Depends on:** Definition (13.3 method of moments estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.1** Take the model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \cr
    e^{2} & =Z^{\prime} \gamma+\eta \cr
    𝔼[Z \eta] & =0 .
    \end{aligned}
$$

Find the method of moments estimators $(\widehat{\beta}, \widehat{\gamma})$ for $(\beta, \gamma)$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the population moments to be finite and the sample method-of-moments estimators $(\widehat{\beta}, \widehat{\gamma})$ on an $n$-observation sample $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ ($X _ {i} \in ℝ^{k}$, $Z _ {i} \in ℝ^{\ell}$) to exist uniquely in closed form, assume $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, $𝔼[\vert\eta\vert\Vert Z\Vert] \lt \infty$, and sample design nonsingularity $\det(\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}) \ne 0$ and $\det(\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}) \ne 0$ ($n \ge \max(k, \ell)$, with $𝔼[XX^{\prime}] \gt 0$ and $𝔼[ZZ^{\prime}] \gt 0$ in the population).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1007-1018; manuscript p. 437.

---

### Exercise 13.2

**Depends on:** Definition 13.1, Theorem 13.1, Theorem 13.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.2** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid Z]=0$. Let $\widehat{\beta} _ {\text {gmm }}$ be the GMM estimator using the weight matrix $𝑾 _ {n}=\left(𝒁^{\prime} 𝒁\right)^{-1}$. Under the assumption $𝔼\left[e^{2} \mid Z\right]=\sigma^{2}$ show that

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \sigma^{2}\left(𝑸^{\prime} 𝑴^{-1} 𝑸\right)^{-1}\right)
$$

where $𝑸=𝔼\left[Z X^{\prime}\right]$ and $𝑴=𝔼\left[Z Z^{\prime}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Reading $\widehat{\beta}$ in the display as $\widehat{\beta} _ {\mathrm{gmm}}$, assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ ($Y _ {i} \in ℝ$, $X _ {i} \in ℝ^{k}$, $Z _ {i} \in ℝ^{\ell}$ with $\ell \ge k$) are i.i.d. with $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$ (because $𝔼[e^{2} \mid Z] = \sigma^{2}$ is constant, $𝔼[\Vert Z\Vert^{2}e^{2}] = \sigma^{2}𝔼\Vert Z\Vert^{2} \lt \infty$ holds under finite second moments without requiring fourth moments!), $\sigma^{2} \gt 0$, $𝑴 = 𝔼[ZZ^{\prime}] \gt 0$, and full rank $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1020-1026; manuscript p. 437.

---

### Exercise 13.3

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.3** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$. Let $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}$ where $\widetilde{\beta}$ is consistent for $\beta$ (e.g. a GMM estimator with some weight matrix). An estimator of the optimal GMM weight matrix is

$$
    \widehat{𝑾}=\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)^{-1} .
$$

Show that $\widehat{𝑾} \underset{p}{\longrightarrow} \Omega^{-1}$ where $\Omega=𝔼\left[Z Z^{\prime} e^{2}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. ($Y _ {i} \in ℝ$, $X _ {i} \in ℝ^{k}$, $Z _ {i} \in ℝ^{\ell}$) with finite fourth moments $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, and $𝔼\Vert Z\Vert^{4} \lt \infty$ (ensuring $\Omega = 𝔼[ZZ^{\prime}e^{2}]$ is finite and residual estimation error is controlled), together with strict positive definiteness ${\Omega \gt 0}$ so that $\Omega^{-1}$ exists and $\widehat{𝑾}$ is invertible w.p.a. 1.

**Note.** Used in the proof of Theorem 13.7 to establish consistency of the two-step optimal weight matrix estimator. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1028-1034; manuscript p. 437.

---

### Exercise 13.4

**Depends on:** Theorem 13.3, Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.4** In the linear model estimated by GMM with general weight matrix $𝑾$ the asymptotic variance of $\widehat{\beta} _ {\text {gmm }}$ is

$$
    𝑽=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
$$

(a) Let $𝑽 _ {0}$ be this matrix when $𝑾=\Omega^{-1}$. Show that $𝑽 _ {0}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}$.
(b) We want to show that for any $𝑾, 𝑽-𝑽 _ {0}$ is positive semi-definite (for then $𝑽 _ {0}$ is the smaller possible covariance matrix and $𝑾=\Omega^{-1}$ is the efficient weight matrix). To do this start by finding matrices $𝑨$ and $𝑩$ such that $𝑽=𝑨^{\prime} \Omega 𝑨$ and $𝑽 _ {0}=𝑩^{\prime} \Omega 𝑩$.
(c) Show that $𝑩^{\prime} \Omega 𝑨=𝑩^{\prime} \Omega 𝑩$ and therefore that $𝑩^{\prime} \Omega(𝑨-𝑩)=0$.
(d) Use the expressions $𝑽=𝑨^{\prime} \boldsymbol{\Omega} 𝑨, 𝑨=𝑩+(𝑨-𝑩)$, and $𝑩^{\prime} \boldsymbol{\Omega}(𝑨-𝑩)=0$ to show that $𝑽 \geq 𝑽 _ {0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Omega \in ℝ^{\ell \times \ell}$ is symmetric positive definite (${\Omega \gt 0}$), $𝑸 \in ℝ^{\ell \times k}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑸) = k \le \ell$ (so $𝑸^{\prime}\Omega^{-1}𝑸 \gt 0$ is invertible), and $𝑾 \in ℝ^{\ell \times \ell}$ is symmetric with $𝑸^{\prime}𝑾𝑸$ nonsingular (for example, any symmetric $𝑾 \gt 0$).

**Note.** Asks for a proof of Theorem 13.5 (and part (a) verifies the variance formula in Theorem 13.4). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1036-1045; manuscript p. 437.

---

### Exercise 13.5

**Depends on:** Definition (13.14 GMM Wald statistic), Theorem 13.3, Definition (13.12 GMM covariance matrix estimators and standard errors), Assumption 12.2, Assumption 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.5** Prove Theorem 13.8.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $1 \le q \le k$, $\alpha \in (0, 1)$, symmetric estimation weight $\widehat{𝑾}$ satisfying $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$, $\widehat{𝑽} _ {\beta}$ consistently estimating $𝑽 _ {\beta}$ via (13.10) or (13.11), and interpret $\widehat{𝑽} _ {\widehat{\theta}}^{-1}$ in Section 13.14's display $W = n(\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta} - \theta _ {0})$ as $\widehat{𝑽} _ {\theta}^{-1} = (\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})^{-1}$ at the $\sqrt{n}$-scaled asymptotic covariance level.

**Note.** Asks for a proof of Theorem 13.8. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1047-1047; manuscript p. 437.

---

### Exercise 13.6

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Theorem 13.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.6** Derive the constrained GMM estimator (13.16).

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the linear IV model (`Definition (13.5 overidentified linear IV moment model)`) with symmetric weight matrix $𝑾 \in ℝ^{\ell \times \ell}$ such that $𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿 \gt 0$ (e.g., $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$) and constraint matrix $𝑹 \in ℝ^{k \times q}$ ($1 \le q \le k$) satisfying $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$.

**Note.** Asks for a derivation of (13.16) in Result (13.15 closed-form linearly constrained GMM estimator). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1049-1049; manuscript p. 437.

---

### Exercise 13.7

**Depends on:** Result (13.15 closed-form linearly constrained GMM estimator), Definition (13.8 efficient GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.7** Show that the constrained GMM estimator (13.16) with the efficient weight matrix is (13.19).

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1}=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} . \qquad (13.11)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\widehat{\Omega} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$), with $\widehat{𝑽} _ {\beta} = (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1}$ defined by the efficient GMM covariance formula (13.11) where $\widehat{𝑸} = n^{-1}𝒁^{\prime}𝑿$.

**Note.** Asks for a derivation of (13.19) in Result (13.15 efficient linearly constrained GMM estimator). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1051-1051; manuscript p. 437.

---

### Exercise 13.8

**Depends on:** Result (13.15 closed-form linearly constrained GMM estimator), Theorem 13.3, Definition (13.7 linear GMM population matrices), Assumption 12.2, Assumption 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.8** Prove Theorem 13.9.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right)=\left(𝑰 _ {k}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) . \qquad (13.17)
$$

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cgmm}} & =𝑽 _ {\beta}-\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}  \qquad (13.18)\cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} \cr
    & +\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume symmetric $𝑾 \gt 0$ (or random symmetric $\widehat{𝑾}$ with $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$) alongside `Assumption 12.2`, and specialize `Assumption 8.3` to the linear constraint $r(\beta) = 𝑹^{\prime}\beta - 𝒄$ so that $𝑹^{\prime}\beta = 𝒄$ holds at the true $\beta$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$).

**Note.** Asks for a proof of Theorem 13.9. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1053-1053; manuscript p. 437.

---

### Exercise 13.9

**Depends on:** Result (13.15 efficient linearly constrained GMM estimator), Theorem 13.4, Theorem 13.9, Assumption 12.2, Assumption 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.9** Prove Theorem 13.10.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

$$
    𝑽 _ {\mathrm{cgmm}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (13.20)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 12.2` (including ${\Omega \gt 0}$), a consistent efficient covariance matrix estimator $\widehat{\Omega} \xrightarrow{p} \Omega$ (such as two-step or iterated GMM), and `Assumption 8.3` specialized to $𝑹^{\prime}\beta = 𝒄$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$).

**Note.** Asks for a proof of Theorem 13.10. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1055-1055; manuscript p. 437.

---

### Exercise 13.10

**Depends on:** Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.10** The equation of interest is $Y=m(X, \beta)+e$ with $𝔼[Z e]=0$ where $m(x, \beta)$ is a known function, $\beta$ is $k \times 1$ and $Z$ is ${\ell \times 1}$. Show how to construct an efficient GMM estimator for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d., $\ell \ge k \ge 1$, the parameter space $B \subset ℝ^{k}$ is compact with $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$ uniquely solving $𝔼[Z _ {i}(Y _ {i} - m(X _ {i}, \beta))] = 0$ on $B$, $\beta \mapsto m(X _ {i}, \beta)$ is continuously differentiable near $\beta _ {0}$ a.s. with integrable uniform moment/Jacobian envelopes (`Proposition 13.1`), $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}\frac{\partial}{\partial\beta^{\prime}}m(X _ {i}, \beta _ {0})]) = k$, and $\Omega = 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$ is finite.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1057-1057; manuscript p. 438.

---

### Exercise 13.11

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Theorem 13.2, Exercise 12.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.11** As a continuation of Exercise 12.7 derive the efficient GMM estimator using the instrument $Z=\left(X \quad X^{2}\right)^{\prime}$. Does this differ from 2SLS and/or OLS?

**Note (addendum).** Mathematical completion (problem hypotheses): Inheriting the scalar-regressor setup of `Exercise 12.7` ($Y = X\beta + e$, $k = 1$, $\ell = 2$), well-posedness of efficient GMM with $Z = (X, X^{2})^{\prime}$ requires i.i.d. $(Y _ {i}, X _ {i}) _ {i=1}^{n}$, $𝔼[e \mid X] = 0$ (or $𝔼[X e] = 𝔼[X^{2}e] = 0$), finite moments $𝔼[Y^{4}] \lt \infty$ and $𝔼[X^{8}] \lt \infty$ (since $𝔼\Vert Z\Vert^{4} \lt \infty$ requires $𝔼[X^{8}] \lt \infty$), and that the support of $X$ is not contained in $\lbrace0, c\rbrace$ for any single scalar $c \in ℝ$ (so $X$ and $X^{2}$ are linearly independent in $L^{2}$ and $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$ when $𝔼[e^{2} \mid X] \gt 0$ a.s.).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1059-1059; manuscript p. 438.

---

### Exercise 13.12

**Depends on:** Definition 13.1, Definition (13.16 nonlinearly constrained GMM estimator), Definition (13.19 GMM distance statistic), Definition (13.14 GMM Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.12** In the linear model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ the GMM criterion function for $\beta$ is

$$
    J(\beta)=\frac{1}{n}(𝒀-𝑿 \beta)^{\prime} 𝑿 \widehat{\Omega}^{-1} 𝑿^{\prime}(𝒀-𝑿 \beta) \qquad (13.29)
$$

where $\widehat{\Omega}=n^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2}, \widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}$ are the OLS residuals, and $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀$ is least squares. The GMM estimator of $\beta$ subject to the restriction $r(\beta)=0$ is

$$
    \widetilde{\beta}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} J _ {n}(\beta) .
$$

The GMM test statistic (the distance statistic) of the hypothesis $r(\beta)=0$ is

$$
    D=J(\widetilde{\beta})=\min _ {r(\beta)=0} J(\beta) . \qquad (13.30)
$$

(a) Show that you can rewrite $J(\beta)$ in (13.29) as

$$
    J(\beta)=n(\beta-\widehat{\beta})^{\prime} \widehat{𝑽} _ {\beta}^{-1}(\beta-\widehat{\beta})
$$

and thus $\widetilde{\beta}$ is the same as the minimum distance estimator.
(b) Show that under linear hypotheses the distance statistic $D$ in (13.30) equals the Wald statistic.

**Note (printed slip).** The display defining the constrained estimator $\widetilde{\beta}$ writes the criterion as $J _ {n}(\beta)$; read $J(\beta)$ as defined in (13.29).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($\widehat{𝑸} _ {XX} := n^{-1}𝑿^{\prime}𝑿 \gt 0$), $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widehat{e} _ {i}^{2} \gt 0$, and $\lbrace b \in ℝ^{k} : r(b) = 0\rbrace \ne \emptyset$; in part (a) take $\widehat{𝑽} _ {\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{\Omega}\widehat{𝑸} _ {XX}^{-1}$ (the HC0 estimator (7.19), equal here to (13.11)), and in part (b) assume $r(\beta) = 𝑹^{\prime}\beta - 𝒄$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ and evaluate the Wald statistic using the same $\widehat{𝑽} _ {\beta}$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1061-1084; manuscript p. 438.

---

### Exercise 13.13

**Depends on:** Definition (13.21 GMM overidentification statistic), Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.13** Take the linear model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$. Consider the GMM estimator $\widehat{\beta}$ of $\beta$. Let $J=n \bar{g} _ {n}(\widehat{\beta})^{\prime} \widehat{\Omega}^{-1} \bar{g} _ {n}(\widehat{\beta})$ denote the test of overidentifying restrictions. Show that $J \xrightarrow[d]{ } \chi _ {\ell-k}^{2}$ as $n \rightarrow \infty$ by demonstrating each of the following.

(a) Since ${\Omega\gt0}$, we can write $\Omega^{-1}=𝑪 𝑪^{\prime}$ and $\Omega=𝑪^{\prime-1} 𝑪^{-1}$ for some matrix $𝑪$.
(b) $J=n\left(𝑪^{\prime} \bar{g} _ {n}(\widehat{\beta})\right)^{\prime}\left(𝑪^{\prime} \widehat{\Omega} 𝑪\right)^{-1} 𝑪^{\prime} \bar{g} _ {n}(\widehat{\beta})$.
(c) $𝑪^{\prime} \bar{g} _ {n}(\widehat{\beta})=𝑫 _ {n} 𝑪^{\prime} \bar{g} _ {n}(\beta)$ where $\bar{g} _ {n}(\beta)=\frac{1}{n} 𝒁^{\prime} 𝒆$ and

$$
    𝑫 _ {n}=𝑰 _ {\ell}-𝑪^{\prime}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1} 𝑪^{\prime-1} .
$$

(d) $𝑫 _ {n} \underset{p}{\longrightarrow} 𝑰 _ {\ell}-𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}$ where $𝑹=𝑪^{\prime} 𝔼\left[Z X^{\prime}\right]$.
(e) $n^{1 / 2} 𝑪^{\prime} \bar{g} _ {n}(\beta) \xrightarrow[d]{ } u \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {\ell}\right)$.
(f) $J \underset{d}{\longrightarrow} u^{\prime}\left(𝑰 _ {\ell}-𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}\right) u$.
(g) $u^{\prime}\left(𝑰 _ {\ell}-𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}\right) u \sim \chi _ {\ell-k}^{2}$.

**Hint (unverified, from source exercise, not a proof):**
Hint: $𝑰 _ {\ell}-𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}$ is a projection matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfy `Assumption 12.2` (i.i.d., finite fourth moments, $𝔼[Z e] = 0$, $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$), strict overidentification $\ell \gt k$ (so $\ell - k \ge 1$ in part (g)), and that $\widehat{\beta}$ in part (c) is the efficient GMM estimator $\widehat{\beta} = (𝑿^{\prime}𝒁\widehat{\Omega}^{-1}𝒁^{\prime}𝑿)^{-1}(𝑿^{\prime}𝒁\widehat{\Omega}^{-1}𝒁^{\prime}𝒀)$ built with the *same* consistent matrix $\widehat{\Omega} \xrightarrow{p} \Omega$ used in $J$ (with nonsingular $𝑪 \in ℝ^{\ell \times \ell}$ in part (a)).

**Note.** Asks for a proof of Theorem 13.14. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1086-1097; manuscript p. 438.

---

### Exercise 13.14

**Depends on:** Definition (13.4 GMM criterion function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.14** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0, Y \in ℝ, X \in ℝ^{k}, Z \in ℝ^{\ell}, \ell \geq k$. Consider the statistic

$$
    \begin{aligned}
    J(\beta) & =n \bar{m} _ {n}(\beta)^{\prime} 𝑾 \bar{m} _ {n}(\beta) \cr
    \bar{m} _ {n}(\beta) & =\frac{1}{n} \sum _ {i=1}^{n} Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)
    \end{aligned}
$$

for some weight matrix $𝑾\gt0$.

(a) Take the hypothesis $ℍ _ {0}: \beta=\beta _ {0}$. Derive the asymptotic distribution of $J\left(\beta _ {0}\right)$ under $ℍ _ {0}$ as $n \rightarrow \infty$.
(b) What choice for $𝑾$ yields a known asymptotic distribution in part (a)? (Be specific about degrees of freedom.)
(c) Write down an appropriate estimator $\widehat{𝑾}$ for $𝑾$ which takes advantage of $ℍ _ {0}$. (You do not need to demonstrate consistency or unbiasedness.)
(d) Describe an asymptotic test of $ℍ _ {0}$ against $ℍ _ {1}: \beta \neq \beta _ {0}$ based on this statistic.
(e) Use the result in part (d) to construct a confidence region for $\beta$. What can you say about the form of this region? For example, does the confidence region take the form of an ellipse, similar to conventional confidence regions?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. with $𝔼[\Vert Z _ {i}\Vert^{2}(Y _ {i} - X _ {i}^{\prime}\beta _ {0})^{2}] \lt \infty$ and $\Omega(\beta _ {0}) := 𝔼[Z _ {i}Z _ {i}^{\prime}(Y _ {i} - X _ {i}^{\prime}\beta _ {0})^{2}] \gt 0$ (plus $𝔼[Y _ {i}^{4}], 𝔼\Vert X _ {i}\Vert^{4}, 𝔼\Vert Z _ {i}\Vert^{4} \lt \infty$ for consistent plug-in weight estimation in parts (c)–(e)), symmetric $𝑾 \gt 0$, and $\alpha \in (0, 1)$ (note that parts (a)–(d) do not require $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1100-1115; manuscript p. 439.

---

### Exercise 13.15

**Depends on:** Theorem 13.1, Definition (13.8 efficient GMM estimator), Result (13.15 efficient linearly constrained GMM estimator), Theorem 13.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.15** Consider the model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$ and

$$
    𝑹^{\prime} \beta=0 \qquad (13.31)
$$

with $Y \in ℝ, X \in ℝ^{k}, Z \in ℝ^{\ell}, \ell\gt k$. The matrix $𝑹$ is $k \times q$ with $1 \leq q\lt k$. You have a random sample $\left(Y _ {i}, X _ {i}, Z _ {i}: i=1, \ldots, n\right)$.

For simplicity, assume the efficient weight matrix $𝑾=\left(𝔼\left[Z Z^{\prime} e^{2}\right]\right)^{-1}$ is known.

(a) Write out the GMM estimator $\widehat{\beta}$ ignoring constraint (13.31).
(b) Write out the GMM estimator $\widetilde{\beta}$ adding the constraint (13.31).
(c) Find the asymptotic distribution of $\sqrt{n}(\widetilde{\beta}-\beta)$ as $n \rightarrow \infty$ under Assumption (13.31).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the random sample $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfies $𝔼\Vert X _ {i}\Vert^{2} \lt \infty$, $𝔼\Vert Z _ {i}\Vert^{2} \lt \infty$, $𝔼[\Vert Z _ {i}\Vert^{2}e _ {i}^{2}] \lt \infty$, $\Omega := 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$, and that the constraint matrix $𝑹 \in ℝ^{k \times q}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1117-1129; manuscript p. 439.

---

### Exercise 13.16

**Depends on:** Theorem 13.1, Theorem 13.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.16** The observed data is $\left\lbrace Y _ {i}, X _ {i}, Z _ {i}\right\rbrace \in ℝ \times ℝ^{k} \times ℝ^{\ell}, k\gt1$ and $\ell\gt k\gt1, i=1, \ldots, n$. The model is $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$.

(a) Given a weight matrix $𝑾\gt0$ write down the GMM estimator $\widehat{\beta}$ for $\beta$.
(b) Suppose the model is misspecified. Specifically, assume that for some ${\delta \neq 0}$,

$$
    \begin{aligned}
    e & =\delta n^{-1 / 2}+u  \qquad (13.32)\cr
    𝔼[u \mid Z] & =0
    \end{aligned}
$$

with $\mu _ {Z}=𝔼[Z] \neq 0$. Show that (13.32) implies that $𝔼[Z e] \neq 0$.
(c) Express $\sqrt{n}(\widehat{\beta}-\beta)$ as a function of $𝑾, n, \delta$, and the variables ( $X _ {i}, Z _ {i}, u _ {i}$ ).
(d) Find the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ under Assumption (13.32).

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), note that $\delta \in ℝ \setminus \lbrace0\rbrace$ is a nonzero scalar (since $e \in ℝ$ is scalar while $\mu _ {Z} \in ℝ^{\ell}$ is nonzero); for parts (b)–(d), interpret (13.32) as a triangular array $Y _ {ni} = X _ {i}^{\prime}\beta + \delta n^{-1/2} + u _ {i}$ where $(X _ {i}, Z _ {i}, u _ {i}) _ {i=1}^{n}$ are i.i.d. from a fixed law satisfying $𝔼\Vert X _ {i}\Vert^{2} \lt \infty$, $𝔼\Vert Z _ {i}\Vert^{2} \lt \infty$, $𝔼[\Vert Z _ {i}\Vert^{2}u _ {i}^{2}] \lt \infty$, $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$, and symmetric $𝑾 \gt 0$ (note also that under (13.32) the model equation $𝔼[Z e] = 0$ stated in the preamble is replaced by $e = \delta n^{-1/2} + u$ with $𝔼[u \mid Z] = 0$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1131-1143; manuscript p. 439.

---

### Exercise 13.17

**Depends on:** Definition 13.1, Definition (13.2 identification of moment equations), Theorem 13.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.17** The model is $Y=Z \beta+X \gamma+e$ with $𝔼[e \mid Z]=0, X \in ℝ$ and $Z \in ℝ . X$ is potentially endogenous and $Z$ is exogenous. Someone suggests estimating $(\beta, \gamma)$ by GMM using the pair $\left(Z, Z^{2}\right)$ as instruments. Is this feasible? Under what conditions is this a valid estimator?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. observations from the no-intercept model $Y = Z\beta + X\gamma + e$ ($k = 2$, $\ell = 2$) with finite moments ($𝔼[Y^{4}] \lt \infty$, $𝔼[X^{4}] \lt \infty$, $𝔼[Z^{8}] \lt \infty$ for `Assumption 12.2` asymptotics with instrument vector $(Z, Z^{2})^{\prime}$) and $𝔼[e^{2}(Z^{2} + Z^{4})] \lt \infty$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1145-1145; manuscript p. 440.

---

### Exercise 13.18

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.18** The observations are i.i.d., $\left(Y _ {i}, X _ {i}, Q _ {i}: i=1, \ldots, n\right)$, where $X$ is $k \times 1$ and $Q$ is $m \times 1$. The model is $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ and $𝔼[Q e]=0$. Find the efficient GMM estimator for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): For a well-defined two-step or iterated efficient GMM estimator with stacked instrument vector $Z _ {i} := (X _ {i}^{\prime}, Q _ {i}^{\prime})^{\prime} \in ℝ^{k + m}$ ($m \ge 1$), assume finite fourth moments $𝔼[Y _ {i}^{4}] \lt \infty$, $𝔼\Vert X _ {i}\Vert^{4} \lt \infty$, $𝔼\Vert Q _ {i}\Vert^{4} \lt \infty$, full regressor rank $𝔼[X _ {i}X _ {i}^{\prime}] \gt 0$, and positive definite joint moment covariance $\Omega = 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$ (requiring $Q _ {i}$ to have linearly independent variation not spanned by $X _ {i}$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1147-1147; manuscript p. 440.

---

### Exercise 13.19

**Depends on:** Definition (13.2 moment equation model), Definition (13.8 efficient GMM estimator), Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.19** You want to estimate $\mu=𝔼[Y]$ under the assumption that $𝔼[X]=0$, where $Y$ and $X$ are scalar and observed from a random sample. Find an efficient GMM estimator for $\mu$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. bivariate observations with finite second moments $𝔼[Y _ {i}^{2}] \lt \infty$, $𝔼[X _ {i}^{2}] \lt \infty$ (or fourth moments if using uncentered two-step residual moments) and positive definite covariance matrix $\Omega = \mathop{\mathrm{var}}\nolimits[(Y _ {i}, X _ {i})^{\prime}] \gt 0$ ($n \ge 3$ for sample covariance invertibility).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1149-1149; manuscript p. 440.

---

### Exercise 13.20

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Result (13.15 efficient linearly constrained GMM estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.20** Consider the model $Y=X^{\prime} \beta+e$ given $𝔼[Z e]=0$ and $𝑹^{\prime} \beta=0$. The dimensions are $X \in R^{k}$ and $Z \in R^{\ell}$ with $\ell\gt k$. The matrix $𝑹$ is $k \times q, 1 \leq q\lt k$. Derive an efficient GMM estimator for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. satisfying `Assumption 12.2` (finite fourth moments, $\Omega = 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$) and that $𝑹 \in ℝ^{k \times q}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1151-1151; manuscript p. 440.

---

### Exercise 13.21

**Depends on:** Theorem 13.1, Theorem 13.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.21** Take the linear equation $Y=X^{\prime} \beta+e$ and consider the following estimators of $\beta$.

1. $\widehat{\beta}: 2 \mathrm{SLS}$ using the instruments $Z _ {1}$.
2. $\widetilde{\beta}: 2 \mathrm{SLS}$ using the instruments $Z _ {2}$.
3. $\bar{\beta}$ : GMM using the instruments $Z=\left(Z _ {1}, Z _ {2}\right)$ and the weight matrix

$$
    𝑾=\left(\begin{array}{cc}
    \left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} \lambda & 0 \cr
    0 & \left(𝒁 _ {2}^{\prime} 𝒁 _ {2}\right)^{-1}(1-\lambda)
    \end{array}\right)
$$

for $\lambda \in(0,1)$.

Find an expression for $\bar{\beta}$ which shows that it is a specific weighted average of $\widehat{\beta}$ and $\widetilde{\beta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Z _ {1i} \in ℝ^{\ell _ {1}}$ and $Z _ {2i} \in ℝ^{\ell _ {2}}$ with $\ell _ {1} \ge k$ and $\ell _ {2} \ge k$, and assume finite-sample nonsingularity $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$, $𝒁 _ {2}^{\prime}𝒁 _ {2} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {1}^{\prime}𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {2}^{\prime}𝑿) = k$ so $\widehat{\beta}$, $\widetilde{\beta}$, and $\bar{\beta}$ are all uniquely defined.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1153-1166; manuscript p. 440.

---

### Exercise 13.22

**Depends on:** Definition (13.14 GMM Wald statistic), Definition (13.19 GMM distance statistic), Definition (13.21 GMM overidentification statistic), Theorem 13.8, Theorem 13.12, Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.22** Consider the just-identified model $Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e$ with $𝔼[Z e]=0$ where $X=\left(X _ {1}^{\prime}\nobreakspace X _ {2}^{\prime}\right)^{\prime} \in ℝ^{k}$ and $Z \in ℝ^{k}$. We want to test $ℍ _ {0}: \beta _ {1}=0$. Three econometricians are called for advice.

- Econometrician 1 proposes testing $ℍ _ {0}$ by a Wald statistic.
- Econometrician 2 suggests testing $ℍ _ {0}$ by the GMM Distance Statistic.
- Econometrician 3 suggests testing $ℍ _ {0}$ using the test of overidentifying restrictions.

You are asked to settle this dispute. Explain the advantages and/or disadvantages of the different procedures in this specific context.

**Note (addendum).** Mathematical completion (problem hypotheses): Partition $X _ {i} = (X _ {1i}^{\prime}, X _ {2i}^{\prime})^{\prime}$ with $X _ {1i} \in ℝ^{k _ {1}}$, $X _ {2i} \in ℝ^{k _ {2}}$ ($k _ {1} \ge 1$, $k _ {2} \ge 1$, $k _ {1} + k _ {2} = k$), and assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfy `Assumption 12.2` (i.i.d., finite fourth moments, $\Omega = 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$, and nonsingular $k \times k$ cross-moment $\det(𝔼[Z _ {i}X _ {i}^{\prime}]) \ne 0$, which automatically implies $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {2i}^{\prime}]) = k _ {2}$ under $ℍ _ {0} : \beta _ {1} = 0$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1168-1174; manuscript p. 440.

---

### Exercise 13.23

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.23** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ and $\beta=𝑸 \theta$, where $\beta$ is $k \times 1, 𝑸$ is $k \times m$ with $m\lt k, 𝑸$ is known, and $\theta$ is $m \times 1$. The observations ( $Y _ {i}, X _ {i}$ ) are i.i.d. across $i=1, \ldots, n$.

Under these assumptions what is the efficient estimator of $\theta$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $1 \le m \lt k$, $\mathop{\mathrm{rank}}\nolimits(𝑸) = m$, $𝔼[Y _ {i}^{4}] \lt \infty$, $𝔼\Vert X _ {i}\Vert^{4} \lt \infty$, $𝔼[X _ {i}X _ {i}^{\prime}] \gt 0$, and $\Omega = 𝔼[X _ {i}X _ {i}^{\prime}e _ {i}^{2}] \gt 0$, interpreting "efficient estimator" within the semiparametric GMM class defined by the $k$ unconditional projection moments $𝔼[X _ {i}(Y _ {i} - X _ {i}^{\prime}𝑸\theta)] = 0$ (since $𝔼[e _ {i} \mid X _ {i}] = 0$ is not assumed).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1176-1178; manuscript p. 440.

---

### Exercise 13.24

**Depends on:** Definition (13.2 identification of moment equations), Definition (13.8 efficient GMM estimator), Definition (13.21 GMM overidentification statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.24** Take the model $Y=\theta+e$ with $𝔼[X e]=0, Y \in ℝ, X \in ℝ^{k}$ and $\left(Y _ {i}, X _ {i}\right)$ a random sample.

(a) Find the efficient GMM estimator of $\theta$.
(b) Is this model over-identified or just-identified?
(c) Find the GMM test statistic for over-identification.

**Note (addendum).** Mathematical completion (problem hypotheses): Identification of the scalar intercept $\theta \in ℝ$ from $𝔼[X(Y - \theta)] = 0$ critically requires the omitted condition $𝔼[X] \ne 0$ (if $𝔼[X] = 0$, $𝔼[X(Y - \theta)] = 𝔼[Xe] = 0$ holds for *every* $\theta \in ℝ$ and $\theta$ is completely unidentified!); assume also $k \ge 1$, $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, and $\Omega = 𝔼[XX^{\prime}(Y - \theta)^{2}] \gt 0$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1180-1184; manuscript p. 440.

---

### Exercise 13.25

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.25** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ where $X$ contains an intercept so $𝔼[e]=0$. An enterprising econometrician notices that this implies the $n$ moment conditions

$$
    𝔼\left[e _ {i}\right]=0, i=1, \ldots, n .
$$

Given an $n \times n$ weight matrix $𝑾$, this implies a GMM criterion

$$
    J(\beta)=(𝒀-𝑿 \beta)^{\prime} 𝑾(𝒀-𝑿 \beta) .
$$

(a) Under i.i.d. sampling, show that the efficient weight matrix is $𝑾=\sigma^{-2} 𝑰 _ {n}$ where $\sigma^{2}=𝔼\left[e^{2}\right]$.
(b) Using the weight matrix $𝑾=\sigma^{-2} 𝑰 _ {n}$ find the GMM estimator $\widehat{\beta}$ that minimizes $J(\beta)$.
(c) Find a simple expression for the minimized criteria $J(\widehat{\beta})$.
(d) Theorem 13.14 says that criterion such as $J(\widehat{\beta})$ are asymptotically $\chi _ {\ell-k}^{2}$ where $\ell$ is the number of moments. While the assumptions of Theorem 13.14 do not apply to this context, what is $\ell$ here? That is, which $\chi^{2}$ distribution is the asserted asymptotic distribution?
(e) Does the answer in (d) make sense? Explain your reasoning.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $n \gt k$, full sample design rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $0 \lt \sigma^{2} = 𝔼[e _ {i}^{2}] \lt \infty$ (treating $𝑿$ as conditioned on when interpreting $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ in part (a), or unconditionally $𝔼[𝒆𝒆^{\prime}] = \sigma^{2}𝑰 _ {n}$ under i.i.d. zero-mean errors).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1186-1202; manuscript p. 441.

---

### Exercise 13.26

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.26** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$ and $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$. An econometrician more enterprising than the one in previous question notices that this implies the $n k$ moment conditions

$$
    𝔼\left[X _ {i} e _ {i}\right]=0, i=1, \ldots, n .
$$

We can write the moments using matrix notation as $𝔼\left[\overline{𝑿}^{\prime}(𝒀-𝑿 \beta)\right]$ where

$$
    \overline{𝑿}=\left(\begin{array}{cccc}
    X _ {1}^{\prime} & 0 & \cdots & 0 \cr
    0 & X _ {2}^{\prime} & & 0 \cr
    \vdots & \vdots & & \vdots \cr
    0 & 0 & \cdots & X _ {n}^{\prime}
    \end{array}\right) .
$$

Given an $n k \times n k$ weight matrix $𝑾$ this implies a GMM criterion

$$
    J(\beta)=(𝒀-𝑿 \beta)^{\prime} \overline{𝑿} 𝑾 \overline{𝑿}^{\prime}(𝒀-𝑿 \beta) .
$$

(a) Calculate $\Omega=𝔼\left[\overline{𝑿}^{\prime} 𝒆 𝒆^{\prime} \overline{𝑿}\right]$.
(b) The econometrician decides to set $𝑾=\Omega^{-}$, the Moore-Penrose generalized inverse of $\Omega$. (See Section A.6.) Note: A useful fact is that for a vector $𝒂,\left(𝒂 𝒂^{\prime}\right)^{-}=𝒂 𝒂^{\prime}\left(𝒂^{\prime} 𝒂\right)^{-2}$.
(c) Find the GMM estimator $\widehat{\beta}$ that minimizes $J(\beta)$.
(d) Find a simple expression for the minimized criterion $J(\widehat{\beta})$.
(e) Comment on whether the $\chi^{2}$ approximation from Theorem 13.14 is appropriate for $J(\widehat{\beta})$.

**Note (addendum).** Part (a) writes $\Omega = 𝔼[\overline{𝑿}^{\prime}𝒆𝒆^{\prime}\overline{𝑿}]$ unconditionally, which under i.i.d. sampling with $𝔼[e^{2} \mid X] = \sigma^{2}$ equals the full-rank block-diagonal matrix $\sigma^{2}(𝑰 _ {n} \otimes 𝔼[XX^{\prime}])$. Part (b)'s rank-one Moore-Penrose inverse identity $(𝒂𝒂^{\prime})^{-} = 𝒂𝒂^{\prime}(𝒂^{\prime}𝒂)^{-2}$ applies instead to the conditional variance $𝔼[\overline{𝑿}^{\prime}𝒆𝒆^{\prime}\overline{𝑿} \mid 𝑿] = \sigma^{2}\overline{𝑿}^{\prime}\overline{𝑿} = \sigma^{2}\mathop{\mathrm{diag}}\nolimits(X _ {1}X _ {1}^{\prime}, \ldots, X _ {n}X _ {n}^{\prime})$, treating $𝑿$ as conditioned on.

**Note (addendum).** Mathematical completion (problem hypotheses): Supplementing the addendum on conditional vs unconditional $\Omega$, assume $n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\sigma^{2} \gt 0$, and $X _ {i} \ne 0$ for every $i = 1, \dots, n$ (guaranteed when $X _ {i}$ includes an intercept, so $X _ {i}^{\prime}X _ {i} \gt 0$ and $(X _ {i}X _ {i}^{\prime})^{-} = X _ {i}X _ {i}^{\prime}(X _ {i}^{\prime}X _ {i})^{-2}$ is well-defined for every observation in part (b)).

**Note.** Section A.6 defines the Moore-Penrose generalized inverse. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1204-1231; manuscript p. 441.

---

### Exercise 13.27

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.12 GMM covariance matrix estimators and standard errors), Definition (13.21 GMM overidentification statistic), Exercise 12.22

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.27** Continuation of Exercise 12.22, based on the empirical work reported in Acemoglu, Johnson, and Robinson (2001).

(a) Re-estimate the model estimated in part (j) by efficient GMM. Use the 2SLS estimates as the first-step for the weight matrix and then calculate the GMM estimator using this weight matrix without further iteration. Report the estimates and standard errors.

(b) Calculate and report the $J$ statistic for overidentification.
(c) Compare the GMM and 2SLS estimates. Discuss your findings.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), "the model estimated in part (j)" refers to the overidentified structural specification of `Exercise 12.22` part (i) (instrumenting *risk* with both $\log(\mathit{mortality})$ and $[\log(\mathit{mortality})]^{2}$, evaluated for instrument strength in part (j)); specify whether the uncentered covariance estimator (13.8) (Stata's *ivregress gmm* default) or centered estimator (13.9) (*center* option) is used for the two-step weight matrix, covariance matrix (13.10)/(13.11), and $J$ statistic.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1233-1238; manuscript p. 441-442.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369)

---

### Exercise 13.28

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.21 GMM overidentification statistic), Exercise 12.24

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.28** Continuation of Exercise 12.24, which involved estimation of a wage equation by 2SLS.

(a) Re-estimate the model in part (a) by efficient GMM. Do the results change meaningfully?
(b) Re-estimate the model in part (d) by efficient GMM. Do the results change meaningfully?
(c) Report the $J$ statistic for overidentification.

**Note (addendum).** Mathematical completion (problem hypotheses): Both part (a) and part (d) of `Exercise 12.24` are overidentified (${2}$ and ${4}$ excluded instruments, respectively, for endogenous schooling; note that if experience $\mathit{age} - \mathit{edu} - 6$ and its square are treated as endogenous in the Card (1995) dataset, instrument counts adjust accordingly as in Table 12.1), so specify whether two-step or iterated GMM and uncentered (13.8) or centered (13.9) weight/covariance matrices are used, and report the overidentification $J$ statistic in part (c) for each overidentified specification.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1240-1244; manuscript p. 442.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)
