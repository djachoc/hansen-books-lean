[Econometrics: records](../README.md) / [`ch08`](../ch08.md) / part 3 of 5

### Theorem 8.6

**Depends on:** Assumption 8.1, Assumption 8.2, Definition (8.5 minimum distance estimator), Exercise 8.11, Assumption 7.1

**Regime.** i.i.d. observations, finite second moments of outcome and regressors, positive definite regressor second moment and limiting weight, valid full-rank restrictions, inherited: Assumptions 7.1, 8.1, 8.2

**Delivers.** Consistency of the minimum distance estimator for the population coefficient.

**Statement.**
**Theorem 8.6 Consistency**
Under Assumptions 7.1, 8.1, and 8.2, $\widetilde{\beta} _ {\mathrm{md}} \xrightarrow[p]{ } \beta$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.11."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.6` and necessity of $𝑾 \gt 0$): Assume `Assumption 7.1`, `Assumption 8.1`, and `Assumption 8.2` (with symmetric $\widehat{𝑾}$). Both `Assumption 8.1` and strict positive definiteness $𝑾 \gt 0$ are essential: if $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, $\widetilde{\beta} _ {\mathrm{md}}$ converges to $\beta _ {\mathrm{md}}^{\ast} \ne \beta$ in (8.38); and if $𝑾 \gt 0$ is weakened to $𝑾 \ge 0$, even when $\widehat{𝑾} _ {n} \gt 0$ holds for every finite $n$ and $𝑹^{\prime}\beta = 𝒄$ is true, consistency can fail—for $k = 2, q = 1$, $𝑹 = (1, 0)^{\prime}$ ($\beta _ {1} = c$), and $\widehat{𝑾} _ {n} = \bigl[\substack{1\cr n^{-3/4}}\mkern4mu \substack{n^{-3/4}\cr 2n^{-3/2}}\bigr] \gt 0$ ($\det\widehat{𝑾} _ {n} = n^{-3/2} \gt 0$, $\widehat{𝑾} _ {n} \to \mathop{\mathrm{diag}}\nolimits(1, 0) \ge 0$), (8.23) gives $\widetilde{\beta} _ {\mathrm{md},2} - \beta _ {2} = (\widehat{\beta} _ {2} - \beta _ {2}) + \frac{1}{2}n^{3/4}(\widehat{\beta} _ {1} - \beta _ {1})$, which diverges in probability whenever $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] \gt 0$. *Proof*: By `Theorem 7.1`, `Assumption 7.1` implies $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) \to 1$ and $\widehat{\beta} \xrightarrow{p} \beta$. By `Assumption 8.2` ($\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$) and `Assumption 8.1` ($\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$), $𝑾^{-1} \gt 0$ and $𝑹^{\prime}𝑾^{-1}𝑹 \gt 0$ are invertible (`Theorem A.4`), so $g(𝑴, b) := b - 𝑴^{-1}𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}(𝑹^{\prime}b - 𝒄)$ is defined and continuous on the open set $\lbrace 𝑴 = 𝑴^{\prime} \gt 0\rbrace \times ℝ^{k}$ containing $(𝑾, \beta)$. Applying the Continuous Mapping Theorem (`Theorem 6.6`) to (8.23) and using $𝑹^{\prime}\beta - 𝒄 = 0$ yields $\widetilde{\beta} _ {\mathrm{md}} = g(\widehat{𝑾}, \widehat{\beta}) \xrightarrow{p} g(𝑾, \beta) = \beta - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(0) = \beta$.

**Note.** The book defers the proof to Exercise 8.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 400-401; manuscript p. 204.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L493-L509)

---

### Theorem 8.7

**Depends on:** Assumption 8.1, Assumption 8.2, Definition (8.5 minimum distance estimator), Exercise 8.12, Assumption 7.2

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, positive definite limiting weight and valid full-rank restrictions, inherited: Assumptions 7.2, 8.1, 8.2

**Delivers.** Convergence in distribution of the centered, root-n-scaled minimum distance estimator to a normal law with covariance (8.24).

**Statement.**
**Theorem 8.7 Asymptotic Normality**
Under Assumptions 7.2, 8.1, and 8.2,

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{md}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}(𝑾)\right)
$$

as $n \rightarrow \infty$, where

$$
    \begin{gathered}
    𝑽 _ {\beta}(𝑾)=𝑽 _ {\beta}-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} \cr
    -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑾^{-1} \cr
    +𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑾^{-1} \qquad (8.24)
    \end{gathered}
$$

and $𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}$.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.12."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.7`): Under `Assumption 7.2`, `Theorem 7.2` and `Theorem 7.3` ensure $\Omega = 𝔼[XX^{\prime}e^{2}]$ is finite, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) \to 1$, and $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\beta})$ with $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}$ (fourth moments suffice for $\Omega \lt \infty$ by Cauchy–Schwarz but are not needed: `Assumption 7.1` with $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ already gives the Gaussian limit, e.g. $e$ bounded, mean zero and independent of $X$ with $𝔼\Vert X\Vert^{4} = \infty$; when $\Omega$ is infinite, $\sqrt{n}(\widehat{\beta} - \beta)$ need not converge to a Gaussian limit). By `Assumption 8.2` and `Assumption 8.1`, $ℙ(\widehat{𝑾} \gt 0) \to 1$ and $𝑹^{\prime}𝑾^{-1}𝑹 \gt 0$ (`Theorem A.4`). On the $\text{probability-}(1 - o(1))$ event $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace \widehat{𝑾} \gt 0\rbrace$, subtracting $\beta$ from (8.23) and substituting $𝒄 = 𝑹^{\prime}\beta$ (`Assumption 8.1`) gives $\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta) = \widehat{𝑮} _ {n}\sqrt{n}(\widehat{\beta} - \beta)$, where $\widehat{𝑮} _ {n} := 𝑰 _ {k} - \widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}𝑹^{\prime}$. By `Theorem 6.6`, $\widehat{𝑮} _ {n} \xrightarrow{p} 𝑮(𝑾) := 𝑰 _ {k} - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}𝑹^{\prime}$. Applying Slutsky's theorem via `Theorem 6.7` (`hansen_2022_probabilitystatistics :: Theorem 8.7`) and `Theorem 5.2` yields $\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta) \xrightarrow{d} 𝑮(𝑾)Z \sim \mathrm{N}(0, 𝑮(𝑾)𝑽 _ {\beta}𝑮(𝑾)^{\prime})$. Expanding $𝑮(𝑾)𝑽 _ {\beta}𝑮(𝑾)^{\prime} = (𝑰 _ {k} - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}𝑹^{\prime})𝑽 _ {\beta}(𝑰 _ {k} - 𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}𝑹^{\prime}𝑾^{-1})$ reproduces the four-term covariance (8.24) $𝑽 _ {\beta}(𝑾)$ (matching Newey and McFadden (1994, Theorem 3.2) under $\beta(\theta) = \beta _ {0} + 𝑹 _ {\perp}\theta$). Note that $𝑹^{\prime}𝑮(𝑾) = 0$ implies $𝑹^{\prime}𝑽 _ {\beta}(𝑾) = 0$, so $𝑽 _ {\beta}(𝑾) \ge 0$ is singular of rank at most $k - q$ whenever $q \ge 1$ (`Result (6.4 singular covariance in the CLT)`).

**Note.** The book defers the proof to Exercise 8.12, which is marked UNVERIFIED (an exercise posed without a solution). Section 7.3 defines Ω as the second moment of the product of the regressor vector and the projection error. The population regressor second-moment matrix is given in Assumption 7.1. Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 409-426; manuscript p. 204.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L513-L574)

---

### Theorem 8.8

**Depends on:** Definition (8.2 constrained least squares), Assumption 8.1, Theorem 8.7, Exercise 8.13, Assumption 7.2

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, valid full-rank restrictions, inherited: Assumptions 7.2, 8.1

**Delivers.** Asymptotic normality of the centered, root-n-scaled constrained least squares estimator with its stated covariance.

**Statement.**
**Theorem 8.8 Asymptotic Distribution of CLS Estimator**
Under Assumptions 7.2 and 8.1, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{cls}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\mathrm{cls}}\right)
$$

where

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cls}} & =𝑽 _ {\beta}-𝑸 _ {X X}^{-1} 𝑹\left(𝑹^{\prime} 𝑸 _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} \cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑸 _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑸 _ {X X}^{-1} \cr
    & +𝑸 _ {X X}^{-1} 𝑹\left(𝑹^{\prime} 𝑸 _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑸 _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑸 _ {X X}^{-1} .
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.13."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.8`): Under `Assumption 7.2`, Cauchy–Schwarz / Jensen gives $𝔼[Y^{2}] \le (𝔼[Y^{4}])^{1/2} \lt \infty$ and $𝔼\Vert X\Vert^{2} \le (𝔼\Vert X\Vert^{4})^{1/2} \lt \infty$, so `Assumption 7.1` holds and `Theorem 7.1` delivers $\widehat{𝑸} _ {XX} = n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \xrightarrow{p} 𝑸 _ {XX} \gt 0$. Thus $\widehat{𝑾} := \widehat{𝑸} _ {XX}$ satisfies `Assumption 8.2` with deterministic limit $𝑾 = 𝑸 _ {XX} \gt 0$. On the $\text{probability-}(1 - o(1))$ event $\lbrace\widehat{𝑸} _ {XX} \gt 0\rbrace$, `Result (8.5 CLS as minimum distance)` establishes $\widetilde{\beta} _ {\mathrm{cls}} = \widetilde{\beta} _ {\mathrm{md}}(\widehat{𝑸} _ {XX})$ identically, so $\sqrt{n}(\widetilde{\beta} _ {\mathrm{cls}} - \beta) = \sqrt{n}(\widetilde{\beta} _ {\mathrm{md}}(\widehat{𝑸} _ {XX}) - \beta) + o _ {p}(1)$. Specializing `Theorem 8.7` to $𝑾 = 𝑸 _ {X X}$ under `Assumption 7.2` and `Assumption 8.1` immediately yields $\sqrt{n}(\widetilde{\beta} _ {\mathrm{cls}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\mathrm{cls}})$ with $𝑽 _ {\mathrm{cls}} = 𝑽 _ {\beta}(𝑸 _ {XX})$. When $\mathop{\mathrm{cov}}\nolimits(XX^{\prime}, e^{2}) = 0$ so $\Omega = \sigma^{2}𝑸 _ {XX}$ and $𝑽 _ {\beta} = \sigma^{2}𝑸 _ {XX}^{-1}$ (`Result (7.3 covariance simplification)`), the last three terms of $𝑽 _ {\mathrm{cls}}$ collapse to $-\sigma^{2}𝑸 _ {XX}^{-1}𝑹(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1}𝑹^{\prime}𝑸 _ {XX}^{-1}$.

**Note.** The book defers the proof to Exercise 8.13, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 432-447; manuscript p. 204.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L650-L672)

---

### Definition (8.7 CLS covariance estimator and standard errors)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.2 CLS residuals)

**Statement.**
The asymptotic covariance matrix $𝑽 _ {\text {cls }}$ may be estimated by replacing $𝑽 _ {\beta}$ with a consistent estimator such as $\widehat{𝑽} _ {\beta}$. A more efficient estimator can be obtained by using the restricted coefficient estimator which we now show. Given the constrained least squares squares residuals $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {\text {cls }}$ we can estimate the matrix $\Omega=𝔼\left[X X^{\prime} e^{2}\right]$ by

$$
    \widetilde{\Omega}=\frac{1}{n-k+q} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widetilde{e} _ {i}^{2} .
$$

Notice that we have used an adjusted degrees of freedom. This is an *ad hoc* adjustment designed to mimic that used for estimation of the error variance $\sigma^{2}$. The moment estimator of $𝑽 _ {\beta}$ is

$$
    \widetilde{𝑽} _ {\beta}=\widehat{𝑸} _ {X X}^{-1} \widetilde{\Omega} \widehat{𝑸} _ {X X}^{-1}
$$

and that for $𝑽 _ {\text {cls }}$ is

$$
    \begin{aligned}
    \widetilde{𝑽} _ {\mathrm{cls}} & =\widetilde{𝑽} _ {\beta}-\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} \cr
    & -\widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \widehat{𝑸} _ {𝒙 𝒙}^{-1} \cr
    & +\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} .
    \end{aligned}
$$

We can calculate standard errors for any linear combination $h^{\prime} \widetilde{\beta} _ {\text {cls }}$ such that $h$ does not lie in the range space of $𝑹$. A standard error for $h^{\prime} \widetilde{\beta}$ is

$$
    s\left(h^{\prime} \widetilde{\boldsymbol{\beta}} _ {\text {cls }}\right)=\left(n^{-1} h^{\prime} \widetilde{𝑽} _ {\text {cls }} h\right)^{1 / 2} .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $n - k + q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (note that the second line of the $\widetilde{𝑽} _ {\mathrm{cls}}$ display prints lowercase $\widehat{𝑸} _ {𝒙𝒙}^{-1}$ for $\widehat{𝑸} _ {XX}^{-1}$). Setting $\widehat{𝑮} _ {0} := 𝑰 _ {k} - \widehat{𝑸} _ {XX}^{-1}𝑹(𝑹^{\prime}\widehat{𝑸} _ {XX}^{-1}𝑹)^{-1}𝑹^{\prime}$ expresses $\widetilde{𝑽} _ {\mathrm{cls}} = \widehat{𝑮} _ {0}\widetilde{𝑽} _ {\beta}\widehat{𝑮} _ {0}^{\prime}$ in symmetric sandwich form; since $\widetilde{\Omega} = (n - k + q)^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widetilde{e} _ {i}^{2} \ge 0$ is a nonnegative sum of outer products, $\widetilde{𝑽} _ {\beta} \ge 0$ and $\widetilde{𝑽} _ {\mathrm{cls}} \ge 0$ hold in every finite sample, guaranteeing $h^{\prime}\widetilde{𝑽} _ {\mathrm{cls}}h \ge 0$. Requiring $h \notin \mathop{\mathrm{col}}\nolimits(𝑹)$ is necessary for nondegenerate studentized inference because any $h = 𝑹\gamma \in \mathop{\mathrm{col}}\nolimits(𝑹)$ satisfies $h^{\prime}\widetilde{\beta} _ {\mathrm{cls}} = \gamma^{\prime}𝒄$ (deterministic) and $\widehat{𝑮} _ {0}^{\prime}h = 0$, giving $s(h^{\prime}\widetilde{\beta} _ {\mathrm{cls}}) = 0$ (whereas if $h \notin \mathop{\mathrm{col}}\nolimits(𝑹)$ and ${\Omega \gt 0}$, then $𝑮(𝑸 _ {XX})^{\prime}h \ne 0$ and $h^{\prime}𝑽 _ {\mathrm{cls}}h \gt 0$). Under `Assumption 7.2` and `Assumption 8.1`, $\widetilde{\beta} _ {\mathrm{cls}} \xrightarrow{p} \beta$ (`Theorem 8.8`) and $\widetilde{e} _ {i} = e _ {i} - X _ {i}^{\prime}(\widetilde{\beta} _ {\mathrm{cls}} - \beta)$ satisfy $\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\vert\widetilde{e} _ {i}^{2} - e _ {i}^{2}\vert \le 2(\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{3}\vert e _ {i}\vert)\Vert\widetilde{\beta} _ {\mathrm{cls}} - \beta\Vert + (\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{4})\Vert\widetilde{\beta} _ {\mathrm{cls}} - \beta\Vert^{2} \xrightarrow{p} 0$ by Hölder's inequality and `Theorem 6.1`, so $\frac{n}{n - k + q} \to 1$ and `Theorem 6.6` yield $\widetilde{\Omega} \xrightarrow{p} \Omega$, $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $\widetilde{𝑽} _ {\mathrm{cls}} \xrightarrow{p} 𝑽 _ {\mathrm{cls}}$.

**Note.** Section 8.7 uses the regressor second-moment matrix and the CLS limit covariance given in Theorem 8.8. The chapter allows conditional heteroskedasticity. Section 8.7 Variance Estimation and Standard Errors. Source passage: Ch_08/Ch_08.md, lines 455-481; manuscript p. 205.

---

### Definition (8.8 efficient minimum distance estimator)

**Depends on:** Definition (8.5 minimum distance estimator)

**Statement.**
We call the minimum distance estimator with $\widehat{𝑾}=\widehat{𝑽} _ {\beta}^{-1}$ the **efficient minimum distance estimator** and takes the form

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Note (addendum).** Mathematical completion: Defining $\widetilde{\beta} _ {\mathrm{emd}}$ as the minimizer of $J(\beta)$ with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1}$ requires $\widehat{𝑽} _ {\beta} \gt 0$ (symmetric positive definite), whereas the closed-form expression (8.25) requires only invertibility of the $q \times q$ matrix $𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹$ together with $\widehat{\beta}$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$); w.p.a. 1 well-posedness of both forms requires a consistent covariance estimator $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (such as $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}}$ in `Theorem 7.6`) and strict positive definiteness $\Omega = 𝔼[XX^{\prime}e^{2}] \gt 0$ so $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} \gt 0$. When $\widehat{𝑽} _ {\beta} \gt 0$, substituting (8.25) into (8.19) shows that the minimized efficient minimum distance criterion equals the Wald / overidentification $J$-statistic $J(\widetilde{\beta} _ {\mathrm{emd}}) = n(𝑹^{\prime}\widehat{\beta} - 𝒄)^{\prime}(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} - 𝒄)$.

**Note.** The preceding paragraph specifies a consistent estimator of the inverse asymptotic covariance of unconstrained least squares for the weight. Section 8.8 Efficient Minimum Distance Estimator. Source passage: Ch_08/Ch_08.md, lines 486-490; manuscript p. 205.

---

### Theorem 8.9

**Depends on:** Definition (8.8 efficient minimum distance estimator), Assumption 8.1, Theorem 8.7, Exercise 8.14, Exercise 8.15, Assumption 7.2

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, valid full-rank restrictions and consistent inverse covariance weight, inherited: Assumptions 7.2, 8.1

**Delivers.** Asymptotic normality and minimum covariance among minimum distance estimators, with a covariance no larger than that of unrestricted least squares.

**Statement.**
**Theorem 8.9 Efficient Minimum Distance Estimator**
Under Assumptions 7.2 and 8.1,

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{emd}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta, \text { emd }}\right)
$$

as $n \rightarrow \infty$, where

$$
    𝑽 _ {\beta, \mathrm{emd}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (8.26)
$$

Since

$$
    𝑽 _ {\beta, \mathrm{emd}} \leq 𝑽 _ {\beta} \qquad (8.27)
$$

the estimator (8.25) has lower asymptotic variance than the unrestricted estimator. Furthermore, for any $𝑾$,

$$
    𝑽 _ {\beta, \mathrm{emd}} \leq 𝑽 _ {\beta}(𝑾) \qquad (8.28)
$$

so (8.25) is asymptotically efficient in the class of minimum distance estimators.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.**
**Proof of Theorem 8.9, equation (8.28)** Let $𝑹 _ {\perp}$ be a full rank $k \times(k-q)$ matrix satisfying $𝑹 _ {\perp}^{\prime} 𝑽 _ {\beta} 𝑹=0$ and then set $𝑪=\left[𝑹, 𝑹 _ {\perp}\right]$ which is full rank and invertible. Then we can calculate that

$$
    𝑪^{\prime} 𝑽 _ {\beta}^{\ast} 𝑪=\left[\begin{array}{cc}
    𝑹^{\prime} 𝑽 _ {\beta}^{\ast} 𝑹 & 𝑹^{\prime} 𝑽 _ {\beta}^{\ast} 𝑹 _ {\perp} \cr
    𝑹 _ {\perp}^{\prime} \mkern0mu 𝑽 _ {\beta}^{\ast} 𝑹 & 𝑹 _ {\perp}^{\prime} \mkern0mu 𝑽 _ {\beta}^{\ast} 𝑹 _ {\perp}
    \end{array}\right]=\left[\begin{array}{cc}
    0 & 0 \cr
    0 & 𝑹 _ {\perp}^{\prime} 𝑽 _ {\beta} 𝑹 _ {\perp}
    \end{array}\right]
$$

and

$$
    \begin{aligned}
    & 𝑪^{\prime} 𝑽 _ {\beta}(𝑾) 𝑪 \cr
    & =\left[\begin{array}{cc}
    𝑹^{\prime} 𝑽 _ {\beta}^{\ast}(𝑾) 𝑹 & 𝑹^{\prime} 𝑽 _ {\beta}^{\ast}(𝑾) 𝑹 _ {\perp} \cr
    𝑹 _ {\perp}^{\prime} \mkern0mu 𝑽 _ {\beta}^{\ast}(𝑾) 𝑹 & 𝑹 _ {\perp}^{\prime} \mkern0mu 𝑽 _ {\beta}^{\ast}(𝑾) 𝑹 _ {\perp}
    \end{array}\right] \cr
    & =\left[\begin{array}{cc}
    0 & 0 \cr
    0 & 𝑹 _ {\perp}^{\prime} 𝑽 _ {\beta} 𝑹 _ {\perp}+𝑹 _ {\perp}^{\prime} 𝑾 𝑹\left(𝑹^{\prime} 𝑾 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾 𝑹\right)^{-1} 𝑹^{\prime} 𝑾 𝑹 _ {\perp}
    \end{array}\right] .
    \end{aligned}
$$

Thus

$$
    \begin{aligned}
    & 𝑪^{\prime}\left(𝑽 _ {\beta}(𝑾)-𝑽 _ {\beta}^{\ast}\right) 𝑪 \cr
    & =𝑪^{\prime} 𝑽 _ {\beta}(𝑾) 𝑪-𝑪^{\prime} 𝑽 _ {\beta}^{\ast} 𝑪 \cr
    & =\left[\begin{array}{lc}
    0 & 0 \cr
    0 & 𝑹 _ {\perp}^{\prime} 𝑾 𝑹\left(𝑹^{\prime} 𝑾 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾 𝑹\right)^{-1} 𝑹^{\prime} 𝑾 𝑹 _ {\perp}
    \end{array}\right] \cr
    & \geq 0
    \end{aligned}
$$

Since $𝑪$ is invertible it follows that $𝑽 _ {\beta}(𝑾)-𝑽 _ {\beta}^{\ast} \geq 0$ which is (8.28).

**Note (printed slip).** The four blocks in the general-weight expansion carry a star on the covariance, though the left side has none.

**Note (printed slip).** The two lower-right block expansions print the weight matrix at the positions occupied by its inverse in (8.24).

**Note (addendum).** Mathematical completion (missing ${\Omega \gt 0}$ hypothesis, omitted proofs of (8.26)–(8.27), Gauss–Markov matrix Cauchy–Schwarz, and overidentification $J$-test): Two implicit hypotheses must be added to `Assumption 7.2` and `Assumption 8.1`: (i) strict positive definiteness $\Omega = 𝔼[XX^{\prime}e^{2}] \gt 0$ so $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} \gt 0$ and $𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ (counterexample: if $e = 0$ a.s., `Assumption 7.2` and `Assumption 8.1` hold yet $𝑽 _ {\beta} = 0$, leaving $𝑽 _ {\beta}^{-1}$ and $(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}$ undefined), and (ii) consistency $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (e.g. $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}}$ via `Theorem 7.6`), alongside $𝑾 \gt 0$ in (8.28). *Proof of limit and (8.26)–(8.27)*: Since $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta} \gt 0$, `Theorem 6.6` gives $\widehat{𝑾} := \widehat{𝑽} _ {\beta}^{-1} \xrightarrow{p} 𝑽 _ {\beta}^{-1} \gt 0$, verifying `Assumption 8.2` with $𝑾 = 𝑽 _ {\beta}^{-1}$. Substituting $𝑾^{-1} = 𝑽 _ {\beta}$ into (8.24) of `Theorem 8.7` cancels two copies of $-𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$ against $+𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}(𝑹^{\prime}𝑽 _ {\beta}𝑹)(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$ to yield (8.26), and $(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1} \gt 0$ gives $𝑽 _ {\beta} - 𝑽 _ {\beta,\mathrm{emd}} = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} \ge 0$ (`Theorem A.4`), proving (8.27). *Completion of printed proof of (8.28) and matrix Cauchy–Schwarz equivalence*: When $q = k$, $𝑽 _ {\beta}(𝑾) = 𝑽 _ {\beta,\mathrm{emd}} = 0$; when $1 \le q \lt k$, $\mathop{\mathrm{rank}}\nolimits(𝑹^{\prime}𝑽 _ {\beta}) = q$ implies $\dim\ker(𝑹^{\prime}𝑽 _ {\beta}) = k - q$, so choosing a basis $𝑹 _ {\perp} \in ℝ^{k \times (k-q)}$ of $\ker(𝑹^{\prime}𝑽 _ {\beta})$ makes $𝑪 = [𝑹, 𝑹 _ {\perp}]$ nonsingular ($𝑹\alpha + 𝑹 _ {\perp}\gamma = 0 \implies 𝑹^{\prime}𝑽 _ {\beta}𝑹\alpha = 0 \implies \alpha = 0, \gamma = 0$), and replacing the misprinted $𝑾$ by $𝑾^{-1}$ in the $(2,2)$ block of $𝑪^{\prime}𝑽 _ {\beta}(𝑾)𝑪$ yields (8.28) by congruence invariance of the Loewner order (Horn and Johnson (2012, Theorem 7.7.2)). Equivalently, parameterizing $B = \lbrace\beta _ {0} + 𝑮\theta : \theta \in ℝ^{p}\rbrace$ ($p = k - q$, $\mathop{\mathrm{rank}}\nolimits(𝑮) = p$, $𝑹^{\prime}𝑮 = 0$) as in Newey and McFadden (1994, Theorem 3.2) and Newey and McFadden (1994, Theorem 5.2), $\widetilde{\theta}(\widehat{𝑾}) = (𝑮^{\prime}\widehat{𝑾}𝑮)^{-1}𝑮^{\prime}\widehat{𝑾}(\widehat{\beta} - \beta _ {0})$ has asymptotic variance $\boldsymbol{\Sigma}(𝑾) = (𝑮^{\prime}𝑾𝑮)^{-1}𝑮^{\prime}𝑾𝑽 _ {\beta}𝑾𝑮(𝑮^{\prime}𝑾𝑮)^{-1}$; setting $𝑨 _ {1} := (𝑮^{\prime}𝑾𝑮)^{-1}𝑮^{\prime}𝑾𝑽 _ {\beta}^{1/2}$ and $𝑨 _ {2} := (𝑮^{\prime}𝑽 _ {\beta}^{-1}𝑮)^{-1}𝑮^{\prime}𝑽 _ {\beta}^{-1/2}$ gives $𝑨 _ {1}𝑨 _ {2}^{\prime} = (𝑮^{\prime}𝑽 _ {\beta}^{-1}𝑮)^{-1} = \boldsymbol{\Sigma}(𝑽 _ {\beta}^{-1})$ and $\boldsymbol{\Sigma}(𝑾) - (𝑮^{\prime}𝑽 _ {\beta}^{-1}𝑮)^{-1} = (𝑨 _ {1} - 𝑨 _ {2})(𝑨 _ {1} - 𝑨 _ {2})^{\prime} \ge 0$ (pushing forward via $𝑮\boldsymbol{\Sigma}(𝑽 _ {\beta}^{-1})𝑮^{\prime} = 𝑽 _ {\beta,\mathrm{emd}}$). Finally, under `Assumption 8.1` with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1}$, the minimized overidentification $J$-statistic satisfies $J(\widetilde{\beta} _ {\mathrm{emd}}) = \Vert\widehat{𝑽} _ {\beta}^{-1/2}\sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{emd}})\Vert^{2} \xrightarrow{d} U^{\prime}𝑴 _ {G}U \sim \chi _ {k-p}^{2} = \chi _ {q}^{2}$ ($U \sim \mathrm{N}(0, 𝑰 _ {k}){}$) because $𝑴 _ {G} := 𝑰 _ {k} - 𝑽 _ {\beta}^{-1/2}𝑮(𝑮^{\prime}𝑽 _ {\beta}^{-1}𝑮)^{-1}𝑮^{\prime}𝑽 _ {\beta}^{-1/2} = 𝑽 _ {\beta}^{1/2}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}^{1/2}$ is symmetric and idempotent of trace $k - p = q$ (Newey and McFadden (1994, Theorem 9.2); Antoine and Renault (2012, Theorem 4.4)).

**Note.** Section 8.16 proves (8.28). The paragraph preceding the statement invokes Theorem 8.7 and assigns the covariance formula and the comparison with unrestricted least squares to Exercises 8.14 and 8.15, both marked UNVERIFIED. The technical proof writes the efficient covariance in (8.26) as V with subscript β and superscript *. The general covariance function is defined in (8.24). Section 8.8 Efficient Minimum Distance Estimator. Source passage: Ch_08/Ch_08.md, lines 494-519; proof lines 1028-1070; manuscript p. 206.

**Note (references).** (1) Antoine, B. and Renault, E. (2012), "Efficient minimum distance estimation with multiple rates of convergence", Journal of Econometrics 170(2), 350-367. · [DOI 10.1016/j.jeconom.2012.05.010](https://doi.org/10.1016/j.jeconom.2012.05.010) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L760-L922)

---

### Result (8.9 exclusion restriction variances)

**Depends on:** Definition (8.1 exclusion restriction), Result (8.3 CLS under an exclusion restriction), Definition (8.8 efficient minimum distance estimator), Theorem 8.8, Theorem 8.9, Exercise 8.16

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, a valid exclusion restriction, inherited: Theorems 8.8 and 8.9

**Delivers.** The partitioned OLS, CLS and EMD variances and the explicit EMD estimate of the retained coefficients.

**Statement.**
We return to the example of estimation with a simple exclusion restriction. The model is

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e
$$

with the exclusion restriction $\beta _ {2}=0$. We have introduced three estimators of $\beta _ {1}$. The first is unconstrained least squares applied to (8.10) which can be written as $\widehat{\beta} _ {1}=\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {1 Y \cdot 2}$. From Theorem 7.25 and equation (7.14) its asymptotic variance is

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {1}\right]=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1} .
$$

The second estimator of $\beta _ {1}$ is CLS, which can be written as $\widetilde{\beta} _ {1}=\widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y}$. Its asymptotic variance can be deduced from Theorem 8.8, but it is simpler to apply the CLT directly to show that

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=𝑸 _ {11}^{-1} \Omega _ {11} 𝑸 _ {11}^{-1} . \qquad (8.29)
$$

The third estimator of $\beta _ {1}$ is efficient minimum distance. Applying (8.25), it equals

$$
    \bar{\beta} _ {1}=\widehat{\beta} _ {1}-\widehat{𝑽} _ {12} \widehat{𝑽} _ {22}^{-1} \widehat{\beta} _ {2} \qquad (8.30)
$$

where we have partitioned

$$
    \widehat{𝑽} _ {\beta}=\left[\begin{array}{ll}
    \widehat{𝑽} _ {11} & \widehat{𝑽} _ {12} \cr
    \widehat{𝑽} _ {21} & \widehat{𝑽} _ {22}
    \end{array}\right] .
$$

From Theorem 8.9 its asymptotic variance is

$$
    \mathop{\mathrm{avar}}\nolimits\left[\bar{\beta} _ {1}\right]=𝑽 _ {11}-𝑽 _ {12} 𝑽 _ {22}^{-1} 𝑽 _ {21} . \qquad (8.31)
$$

**Referenced equations:**

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e, \qquad (8.10)
$$

$$
    \begin{aligned}
    & 𝑽 _ {11}=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.14)
    \end{aligned}
$$

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.** Not proved in source. The book says: "See Exercise 8.16 to verify equations (8.29), (8.30), and (8.31)."

**Note (printed slip).** The text cites “Theorem 7.25 and equation (7.14)”, but Chapter 7 ends at Theorem 7.17; Theorem 7.3 gives the joint asymptotic variance of OLS and equation (7.14) gives its upper-left block.

**Note (addendum).** Mathematical completion (omitted derivations of (8.29)–(8.31)): Assume `Assumption 7.2` and $\beta _ {2} = 0$ (`Assumption 8.1` with $𝑹 = (0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})^{\prime}$ and $𝒄 = 0$), and for (8.30)–(8.31) assume $𝑽 _ {22} \gt 0$ (guaranteed by ${\Omega \gt 0}$) and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$. (1) *Equation (8.29)*: Under $\beta _ {2} = 0$, $Y _ {i} = X _ {1i}^{\prime}\beta _ {1} + e _ {i}$ satisfies $𝔼[X _ {1i}e _ {i}] = 0$ with $𝑸 _ {11} \gt 0$ (leading principal submatrix of $𝑸 _ {XX} \gt 0$, Horn and Johnson (2012, Observation 7.1.2)) and $\Omega _ {11} = 𝔼[X _ {1}X _ {1}^{\prime}e^{2}] \lt \infty$, so applying `Theorem 7.3` directly to $(Y _ {i}, X _ {1i})$ yields $\sqrt{n}(\widetilde{\beta} _ {1} - \beta _ {1}) = \widehat{𝑸} _ {11}^{-1}(n^{-1/2}\sum _ {i=1}^{n}X _ {1i}e _ {i}) \xrightarrow{d} \mathrm{N}(0, 𝑸 _ {11}^{-1}\Omega _ {11}𝑸 _ {11}^{-1})$ (equivalently, in `Theorem 8.8`, the top $k _ {1} \times k$ block of $(𝑰 _ {k} - 𝑸 _ {XX}^{-1}𝑹(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1}𝑹^{\prime})𝑸 _ {XX}^{-1}$ simplifies via (2.43) to $[𝑰 _ {k _ {1}}, 𝑸 _ {11}^{-1}𝑸 _ {12}]𝑸 _ {X X}^{-1} = [𝑸 _ {11}^{-1}, 0]$, giving $[𝑽 _ {\mathrm{cls}}] _ {11} = 𝑸 _ {11}^{-1}\Omega _ {11}𝑸 _ {11}^{-1}$). (2) *Equation (8.30)*: With $𝑹 = (0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})^{\prime}$ and $𝒄 = 0$, we have $𝑹^{\prime}\widehat{\beta} = \widehat{\beta} _ {2}$, $𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹 = \widehat{𝑽} _ {22}$, and $\widehat{𝑽} _ {\beta}𝑹 = (\widehat{𝑽} _ {12}^{\prime}, \widehat{𝑽} _ {22})^{\prime}$; substituting into (8.25) gives $\widetilde{\beta} _ {\mathrm{emd}} = (\widehat{\beta} _ {1}^{\prime}, \widehat{\beta} _ {2}^{\prime})^{\prime} - (\widehat{𝑽} _ {12}^{\prime}, \widehat{𝑽} _ {22})^{\prime}\widehat{𝑽} _ {22}^{-1}\widehat{\beta} _ {2} = ((\widehat{\beta} _ {1} - \widehat{𝑽} _ {12}\widehat{𝑽} _ {22}^{-1}\widehat{\beta} _ {2})^{\prime}, 0^{\prime})^{\prime}$, whose first block is $\bar{\beta} _ {1}$ in (8.30). (3) *Equation (8.31)*: Evaluating (8.26) at $𝑹 = (0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})^{\prime}$ yields $𝑽 _ {\beta,\mathrm{emd}} = \bigl[\substack{𝑽 _ {11} - 𝑽 _ {12}𝑽 _ {22}^{-1}𝑽 _ {21}\cr 0}\mkern4mu \substack{0\cr 0}\bigr]$, whose $(1,1)$ block is the Schur complement (8.31) (which under homoskedasticity $𝑽 _ {\beta} = \sigma^{2}𝑸 _ {XX}^{-1}$ equals $\sigma^{2}(𝑸^{11} - 𝑸^{12}(𝑸^{22})^{-1}𝑸^{21}) = \sigma^{2}𝑸 _ {11}^{-1} = \mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}]$).

**Note.** The book defers the proof to Exercise 8.16, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.9 Exclusion Restriction Revisited. Source passage: Ch_08/Ch_08.md, lines 529-566; manuscript p. 206-207.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1105-L1441)

---

[Previous part](part_02.md) · [Next part](part_04.md)
