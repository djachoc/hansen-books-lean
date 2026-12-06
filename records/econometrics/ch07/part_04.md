[Econometrics: records](../README.md) / [`ch07`](../ch07.md) / part 4 of 5

### Result (7.10 coefficient subvectors)

**Depends on:** Theorem 7.9

**Regime.** i.i.d., finite fourth moments and linear selection of coefficient coordinates. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** A Gaussian limit with covariance equal to the corresponding diagonal block.

**Statement.**

$$
    \sqrt{n}\left(\widehat{\beta} _ {1}-\beta _ {1}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {11}\right) .
$$

That is, subsets of $\widehat{\beta}$ are approximately normal with variances given by the conformable subcomponents of $𝑽$.

**Referenced equations:**

$$
    \begin{aligned}
    & 𝑽 _ {11}=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.14)
    \end{aligned}
$$

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right) \qquad (7.25)
$$

**Proof.**
In many cases the function $r(\beta)$ is linear:

$$
    r(\beta)=𝑹^{\prime} \beta
$$

for some $k \times q$ matrix $𝑹$. In particular if $𝑹$ is a "selector matrix"

$$
    𝑹=\binom{𝑰}{0}
$$

then we can partition $\beta=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)^{\prime}$ so that $𝑹^{\prime} \beta=\beta _ {1}$. Then

$$
    𝑽 _ {\boldsymbol{\theta}}=\left(\begin{array}{ll}
    𝑰 & 0
    \end{array}\right) 𝑽 _ {\beta}\binom{𝑰}{0}=𝑽 _ {11},
$$

the upper-left sub-matrix of $𝑽 _ {11}$ given in (7.14). In this case (7.25) states that

$$
    \sqrt{n}\left(\widehat{\beta} _ {1}-\beta _ {1}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {11}\right) .
$$

**Note (printed slip).** After the display V_θ = V₁₁ the text describes it as 'the upper-left sub-matrix of V₁₁ given in (7.14)'. Read 'the upper-left sub-matrix of V_β': V₁₁, given in (7.14), is the upper-left block of V_β in (7.13).

**Note (addendum).** Mathematical completion: Partition $\beta = (\beta _ {1}', \beta _ {2}')' \in ℝ^{k _ {1}+k _ {2}}$ ($1 \le k _ {1} \le k$, $k _ {2} = k - k _ {1} \ge 0$). The linear projection $r(b) = 𝑹'b = b _ {1}$ with $𝑹 = \bigl[\substack{𝑰 _ {k _ {1}}\cr 0 _ {k _ {2} \times k _ {1}}}\bigr] \in ℝ^{k \times k _ {1}}$ is $C^{\infty}$ on $ℝ^{k}$ with constant derivative $\frac{\partial}{\partial\beta}r(\beta)' = 𝑹$ satisfying $𝑹'𝑹 = 𝑰 _ {k _ {1}}$, so $\mathop{\mathrm{rank}}\nolimits(𝑹) = k _ {1}$ and `Assumption 7.3` holds globally; `Theorem 7.9` (or `Theorem 6.7` and `Theorem 5.2` applied directly to `Theorem 7.3`) yields $\sqrt{n}(\widehat{\beta} _ {1} - \beta _ {1}) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {11})$ with $𝑽 _ {11}$ given by (7.14) (and similarly for any subset $S \subseteq \lbrace1, \dots, k\rbrace$ of $\vert S\vert = q$ distinct coordinates via its $k \times q$ coordinate-selector matrix $𝑹 _ {S}$ satisfying $𝑹 _ {S}'𝑹 _ {S} = 𝑰 _ {q}$).

**Note.** The preceding selector-matrix calculation evaluates the covariance from the delta method. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 675-679; proof lines 653-677; manuscript p. 176.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L296-L334)

---

### Definition (7.10 plug-in derivative matrix)

**Depends on:** Definition (7.10 plug-in parameter transformation)

**Statement.**
For inference we need an estimator of the asymptotic covariance matrix $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹$. For this it is typical to use the plug-in estimator

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime} . \qquad (7.27)
$$

The derivative in (7.27) may be calculated analytically or numerically. By analytically, we mean working out the formula for the derivative and replacing the unknowns by point estimates. For example, if $\theta=$ $\beta _ {j} / \beta _ {l}$ then $\frac{\partial}{\partial \beta} r(\beta)$ is (7.26).
However in some cases the function $r(\beta)$ may be extremely complicated and a formula for the analytic derivative may not be easily available. In this case numerical differentiation may be preferable.
Let $\delta _ {l}=(0 \cdots 1 \cdots 0)^{\prime}$ be the unit vector with the "1" in the $l^{t h}$ place. The $j l^{t h}$ element of a numerical derivative $\widehat{𝑹}$ is

$$
    \widehat{𝑹} _ {j l}=\frac{r _ {j}\left(\widehat{\beta}+\delta _ {l} \epsilon\right)-r _ {j}(\widehat{\beta})}{\epsilon}
$$

for some small $\epsilon$.

**Referenced equations:**

$$
    𝑹=\frac{\partial}{\partial \beta} r(\beta)=\left(\begin{array}{c}
    \frac{\partial}{\partial \beta _ {1}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {j}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {\ell}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {k}}\left(\beta _ {j} / \beta _ {l}\right)
    \end{array}\right)=\left(\begin{array}{c}
    0 \cr
    \vdots \cr
    1 / \beta _ {l} \cr
    \vdots \cr
    -\beta _ {j} / \beta _ {l}^{2} \cr
    \vdots \cr
    0
    \end{array}\right) \qquad (7.26)
$$

**Note (printed slip).** The numerical derivative is printed as R̂\_jl = [r_j(β̂ + δ_l ε) − r_j(β̂)]/ε and called the jl-th element of R̂. The quotient approximates the derivative of r_j with respect to β_l. Since R = (∂/∂β) r(β)′ is k × q, with rows indexed by the coefficients and columns by the components of r, this is the element of R̂ in row l and column j, not in row j and column l.

**Note (addendum).** Mathematical completion: For analytical differentiation in (7.27), $\widehat{𝑹} = \frac{\partial}{\partial\beta}r(\widehat{\beta})'$ is well-defined on $\lbrace\widehat{\beta} \in U\rbrace$ where $U \ni \beta$ is the open differentiability domain of $r$. For the numerical forward-difference quotient (correcting the row/column index to $[\widehat{𝑹}^{(\epsilon)}] _ {\ell j} = \epsilon^{-1}[r _ {j}(\widehat{\beta} + \epsilon\delta _ {\ell}) - r _ {j}(\widehat{\beta})]$), a fixed nonzero $\epsilon$ converges in probability to the biased secant slope $\epsilon^{-1}[r _ {j}(\beta + \epsilon\delta _ {\ell}) - r _ {j}(\beta)] \ne \partial r _ {j}(\beta)/\partial\beta _ {\ell}$ whenever $r _ {j}$ is nonlinear; consistency $\widehat{𝑹}^{(\epsilon _ {n})} \xrightarrow{p} 𝑹$ requires $\epsilon = \epsilon _ {n} \to 0$ ($\epsilon _ {n} \ne 0$) as $n \to \infty$, under which the Mean Value Theorem on $\lbrace\widehat{\beta} \in B(\beta, \eta),\thinspace \vert\epsilon _ {n}\vert \lt \eta\rbrace \subseteq \lbrace\widehat{\beta}, \widehat{\beta} + \epsilon _ {n}\delta _ {\ell} \in U\rbrace$ gives $[\widehat{𝑹}^{(\epsilon _ {n})}] _ {\ell j} = \frac{\partial r _ {j}}{\partial\beta _ {\ell}}(\widehat{\beta} + \tau _ {n,\ell,j}\epsilon _ {n}\delta _ {\ell}) \xrightarrow{p} \frac{\partial r _ {j}}{\partial\beta _ {\ell}}(\beta)$ ($\tau _ {n,\ell,j} \in (0, 1){}$) by continuity of $D r$ at $\beta$ (with $O _ {p}(\vert\epsilon _ {n}\vert)$ bias when $r \in C^{2}(U)$, improved to $O _ {p}(\epsilon _ {n}^{2})$ by central differences).

**Note.** The quotient is the book’s forward difference with a small perturbation in one coordinate. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 711-725; manuscript p. 176.

---

### Definition (7.10 asymptotic covariance matrix estimator)

**Depends on:** Definition (7.10 plug-in derivative matrix), Definition (7.7 HC0 asymptotic covariance estimator), Definition (7.6 homoskedastic plug-in covariance estimator)

**Statement.**
The estimator of $𝑽 _ {\theta}$ is

$$
    \widehat{𝑽} _ {\theta}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹} . \qquad (7.28)
$$

Alternatively, the homoskedastic covariance matrix estimator could be used leading to a homoskedastic covariance matrix estimator for $\theta$.

$$
    \widehat{𝑽} _ {\theta}^{0}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{0} \widehat{𝑹}=\widehat{𝑹}^{\prime} \widehat{𝑸} _ {X X}^{-1} \widehat{𝑹}s^{2} . \qquad (7.29)
$$

Given (7.27), (7.28) and (7.29) are simple to calculate using matrix operations.

As the primary justification for $\widehat{𝑽} _ {\theta}$ is the asymptotic approximation (7.25), $\widehat{𝑽} _ {\theta}$ is often called an **asymptotic covariance matrix estimator**.

**Referenced equations:**

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime} . \qquad (7.27)
$$

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right) \qquad (7.25)
$$

**Note (addendum).** Mathematical completion: On the $\text{probability-}(1 - o(1))$ event where $\det\widehat{𝑸} _ {XX} \gt 0$, $\widehat{\beta} \in U$, and $\widehat{𝑽} _ {\beta}$ (any of HC0–HC3, requiring $n \gt k$ for HC1 and $\max _ {1 \le i \le n} h _ {ii} \lt 1$ for HC2/HC3) or $\widehat{𝑽} _ {\beta}^{0}$ ($n \gt k$) is well-defined, both $\widehat{𝑽} _ {\beta} \ge 0$ and $\widehat{𝑽} _ {\beta}^{0} \ge 0$ are symmetric positive semidefinite, so congruence (`Theorem A.4`) guarantees that $\widehat{𝑽} _ {\theta} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}\widehat{𝑹} \ge 0$ and $\widehat{𝑽} _ {\theta}^{0} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}^{0}\widehat{𝑹} \ge 0$ are symmetric positive semidefinite $q \times q$ matrices.

**Note.** The two displayed versions use the robust and homoskedastic covariance estimates, respectively. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 727-741; manuscript p. 176.

---

### Theorem 7.10

**Depends on:** Assumption 7.2, Assumption 7.3, Definition (7.10 asymptotic covariance matrix estimator), Theorem 7.1, Theorem 7.6

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix and continuously differentiable transformation with full-rank derivative. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Consistency of the covariance estimator for a smooth parameter transformation.

**Statement.**
**Theorem 7.10** Under Assumptions 7.2 and 7.3, as $n \rightarrow \infty, \widehat{𝑽} _ {\theta} \xrightarrow[p]{ } 𝑽 _ {\theta}$.

**Proof.**
The estimator $\widehat{𝑽} _ {\theta}$ is consistent for $𝑽 _ {\theta}$ under the conditions of Theorem 7.9 because $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$ by Theorem 7.6 and

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime} \underset{p}{\longrightarrow} \frac{\partial}{\partial \beta} r(\beta)^{\prime}=𝑹
$$

because $\widehat{\beta} \xrightarrow[p]{ } \beta$ and the function $\frac{\partial}{\partial \beta} r(\beta)^{\prime}$ is continuous in $\beta$.

**Note (addendum).** Mathematical completion: Because Section 7.9 defines $\widehat{𝑽} _ {\beta}$ to denote any of the four estimators HC0, HC1, HC2, or HC3, invoke both `Theorem 7.6` (for HC0) and `Theorem 7.7` (for HC1–HC3) under `Assumption 7.2` to obtain $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$. Extending $b \mapsto \frac{\partial}{\partial\beta}r(b)'$ Borel-measurably outside its open differentiability domain $U \ni \beta$, continuity at $\beta$ (`Assumption 7.3`), $\widehat{\beta} \xrightarrow{p} \beta$ (`Theorem 7.1`), and `Theorem 6.6` give $\widehat{𝑹} \xrightarrow{p} 𝑹$; combining both limits via `Result (6.2 componentwise convergence in probability)` and `Theorem 6.6` on the continuous map $(𝑨, 𝑩) \mapsto 𝑨'𝑩𝑨$ yields $\widehat{𝑽} _ {\theta} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}\widehat{𝑹} \xrightarrow{p} 𝑹'𝑽 _ {\beta}𝑹 = 𝑽 _ {\theta}$ (similarly, under `Assumption 7.1` and `Assumption 7.3` alone, `Theorem 7.5` gives $\widehat{𝑽} _ {\theta}^{0} \xrightarrow{p} 𝑹'𝑽 _ {\beta}^{0}𝑹$).

**Note.** Section 7.10 uses continuity of the derivative at the true coefficient and consistency of the estimated coefficient covariance. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 751-751; proof lines 743-749; manuscript p. 177.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L336-L375). Also: [`theorem_7_10_of_continuousAt_fderiv`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L377-L419), [`theorem_7_10_homo`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L421-L462)

---

### Definition (7.10 estimated variance of a transformation)

**Depends on:** Definition (7.10 asymptotic covariance matrix estimator), Definition (7.8 exact and asymptotic covariance notation)

**Statement.**
Theorem 7.10 shows that $\widehat{𝑽} _ {\theta}$ is consistent for $𝑽 _ {\theta}$ and thus may be used for asymptotic inference. In practice we may set

$$
    \widehat{𝑽} _ {\widehat{\theta}}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}=n^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹} \qquad (7.30)
$$

as an estimator of the variance of $\widehat{\theta}$.

**Note (addendum).** Mathematical completion: Under `Assumptions 7.2` and `7.3`, $n\widehat{𝑽} _ {\widehat{\theta}} = \widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta}$ (`Theorem 7.10`), so $\widehat{𝑽} _ {\widehat{\theta}} = O _ {p}(n^{-1})$ estimates $n^{-1}𝑽 _ {\theta}$, the covariance of the first-order normal approximation to $\widehat{\theta}$, even when the exact finite-sample variance $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ does not exist (as occurs for nonlinear ratios $\widehat{\theta} = \widehat{\beta} _ {j}/\widehat{\beta} _ {\ell}$ under continuous regressors/errors where the denominator density is positive at ${0}$ so $𝔼[\widehat{\theta}^{2}] = \infty$).

**Note.** Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 753-759; manuscript p. 177.

---

### Definition (7.11 asymptotic standard error)

**Depends on:** Definition (7.10 estimated variance of a transformation)

**Statement.**
As described in Section 4.15, a standard error is an estimator of the standard deviation of the distribution of an estimator. Thus if $\widehat{𝑽} _ {\widehat{\beta}}$ is an estimator of the covariance matrix of $\widehat{\beta}$ then standard errors are the square roots of the diagonal elements of this matrix. These take the form

$$
    s\left(\widehat{\beta} _ {j}\right)=\sqrt{\widehat{𝑽} _ {\widehat{\beta} _ {j}}}=\sqrt{\left[\widehat{𝑽} _ {\widehat{\beta}}\right] _ {j j}} .
$$

Standard errors for $\widehat{\theta}$ are constructed similarly. Supposing that $\theta=h(\beta)$ is real-valued then the standard error for $\widehat{\theta}$ is the square root of (7.30)

$$
    s(\widehat{\theta})=\sqrt{\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}}=\sqrt{n^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}} .
$$

When the justification is based on asymptotic theory we call $s\left(\widehat{\beta} _ {j}\right)$ or $s(\widehat{\theta})$ an **asymptotic standard error** for $\widehat{\beta} _ {j}$ or $\widehat{\theta}$.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\theta}}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}=n^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹} \qquad (7.30)
$$

**Note (addendum).** Mathematical completion: In the scalar case $q = 1$ (written $\theta = h(\beta)$ here for $\theta = r(\beta)$ of Section 7.10), positive semidefiniteness $\widehat{𝑽} _ {\widehat{\beta}} \ge 0$ on the regular sample event ensures $[\widehat{𝑽} _ {\widehat{\beta}}] _ {jj} = e _ {j}'\widehat{𝑽} _ {\widehat{\beta}}e _ {j} \ge 0$ and $\widehat{𝑹}'\widehat{𝑽} _ {\widehat{\beta}}\widehat{𝑹} \ge 0$, so both real square roots are nonnegatively well-defined; under `Assumptions 7.2`, `7.3`, and `7.4` ($V _ {\theta} \gt 0$), $\sqrt{n}s(\widehat{\theta}) = \sqrt{\widehat{V} _ {\theta}} \xrightarrow{p} \sqrt{V _ {\theta}} \gt 0$ (`Theorem 7.10`, `Theorem 6.6`), implying $s(\widehat{\theta}) = O _ {p}(n^{-1/2})$ and $ℙ(s(\widehat{\theta}) \gt 0) \to 1$.

**Note.** For scalar parameters the standard error is the square root of the estimated sampling variance. Section 7.11 Asymptotic Standard Errors. Source passage: Ch_07/Ch_07.md, lines 763-775; manuscript p. 177.

---

### Definition (7.12 t-statistic)

**Depends on:** Definition (7.11 asymptotic standard error), Definition (7.10 plug-in parameter transformation)

**Statement.**
Let $\theta=r(\beta): ℝ^{k} \rightarrow ℝ$ be a parameter of interest, $\widehat{\theta}$ its estimator, and $s(\widehat{\theta})$ its asymptotic standard error. Consider the statistic

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} . \qquad (7.33)
$$

Different writers call (7.33) a **t-statistic**, a **t-ratio**, a **z-statistic**, or a **studentized statistic**, sometimes using the different labels to distinguish between finite-sample and asymptotic inference. As the statistics themselves are always (7.33) we won't make this distinction, and will simply refer to $T(\theta)$ as a t-statistic or a t-ratio. We also often suppress the parameter dependence, writing it as $T$. The t-statistic is a function of the estimator, its standard error, and the parameter.

**Note (addendum).** Mathematical completion: Even when $V _ {\theta} \gt 0$ (`Assumption 7.4`), at finite $n$ the denominator $s(\widehat{\theta}) = n^{-1/2}\sqrt{\widehat{V} _ {\theta}}$ can vanish with positive probability (e.g., if $n \le k$, or under discrete data when $\widehat{𝒆} = 0$ or $\widehat{𝑹} = 0$). Adopting `Mathlib`'s total division convention $x/0 = 0$ outside $G _ {n} := \lbrace\det\widehat{𝑸} _ {XX} \gt 0,\thinspace \widehat{\beta} \in U,\thinspace s(\widehat{\theta}) \gt 0\rbrace$ makes $T(\theta)$ a globally Borel-measurable real random variable for all $n \ge 1$, while $ℙ(G _ {n}) \to 1$ under `Assumptions 7.2`, `7.3`, and `7.4`.

**Note.** Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 881-887; manuscript p. 179.

---

### Assumption 7.4

**Depends on:** Assumption 7.3, Definition (7.3 asymptotic covariance matrix and sandwich form)

**Statement.**
**Assumption 7.4** $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹\gt0$.

**Note (addendum).** Mathematical completion: In Section 7.12 ($q = 1$), `Assumption 7.4` requires strict scalar positivity $V _ {\theta} \gt 0$, while in Section 7.16 ($1 \le q \le k$) it requires symmetric positive definiteness $𝑽 _ {\theta} = 𝑹'𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}𝑹 \in 𝒮 _ {++}^{q}$. Under `Assumptions 7.2` and `7.3` ($\mathop{\mathrm{rank}}\nolimits(𝑹) = q$), since $u'𝑽 _ {\theta}u = (𝑸 _ {XX}^{-1}𝑹u)'\Omega(𝑸 _ {XX}^{-1}𝑹u)$ for $u \in ℝ^{q}$, `Assumption 7.4` holds if and only if $\mathop{\mathrm{col}}\nolimits(𝑸 _ {XX}^{-1}𝑹) \cap \ker(\Omega) = \lbrace0\rbrace$. To see explicitly that `Assumption 7.4` is strictly weaker than ${\Omega \gt 0}$ when $q \lt k$, let $X = (D, 1 - D)'$ with $D \sim \mathrm{Bernoulli}(1/2)$ ($𝑸 _ {XX} = \frac{1}{2}𝑰 _ {2} \gt 0$) and $e = D\xi$ with independent $\xi \sim \mathrm{N}(0, 1)$: then $\Omega = \mathop{\mathrm{diag}}\nolimits(1/2, 0)$ is singular, yet for $\theta = \beta _ {1}$ ($𝑹 = (1, 0)'$), $V _ {\theta} = 2 \gt 0$ satisfies `Assumption 7.4`.

**Note.** Requires positive transformed variance, or positive definiteness in the multivariate usage of Section 7.16. Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 904-904; manuscript p. 179.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L143-L148)

---

### Definition (7.12 asymptotically pivotal statistic)

**Depends on:** Definition (7.12 t-statistic)

**Statement.**
Thus the asymptotic distribution of the t-ratio $T(\theta)$ is standard normal.
Since this distribution does not depend on the parameters we say that $T(\theta)$ is **asymptotically pivotal**. In finite samples $T(\theta)$ is not necessarily pivotal but the property means that the dependence on unknowns diminishes as $n$ increases.

**Note (addendum).** Mathematical completion: Relative to a statistical model class $𝒫$ and parameter functional $\theta : 𝒫 \to \Theta$, a statistic $T _ {n}(\theta(P))$ is *exact pivotal* on $𝒫$ if the finite-sample law $ℙ _ {P} \circ T _ {n}(\theta(P))^{-1}$ does not depend on $P \in 𝒫$ (as holds for the homoskedastic $t$-ratio $T \sim t _ {n-k}$ in the normal regression model, `Theorem 5.8`), and *asymptotically pivotal* on $𝒫$ if there exists a single fixed probability measure $\mu _ {0}$ independent of $P$ (here $\mu _ {0} = \mathrm{N}(0, 1){}$) such that $T _ {n}(\theta(P)) \xrightarrow{d} \mu _ {0}$ under $ℙ _ {P}$ for every $P \in 𝒫$.

**Note.** Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 908-909; manuscript p. 179.

---

### Definition (7.12 absolute t-ratio)

**Depends on:** Definition (7.12 t-statistic)

**Statement.**
It is also useful to consider the distribution of the **absolute t-ratio** $\vert T(\theta)\vert$.

**Note (addendum).** Mathematical completion: Because $x \mapsto \vert x\vert : ℝ \to [0, \infty)$ is continuous everywhere (hence Borel measurable with empty discontinuity set $D _ {\vert\cdot\vert} = \emptyset$), $\vert T(\theta)\vert = \vert\widehat{\theta} - \theta\vert/s(\widehat{\theta})$ (on $\lbrace s(\widehat{\theta}) \gt 0\rbrace$) is Borel measurable, nonnegative, and invariant to sign flips of $\widehat{\theta} - \theta$, forming the test-inversion statistic for symmetric two-sided confidence intervals (7.35).

**Note.** Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 911-911; manuscript p. 180.

---

### Result (7.12 distribution of the absolute standard normal)

**Depends on:** none

**Regime.** Standard normal Z. The distribution formula concerns nonnegative u.

**Delivers.** Distribution function of the absolute standard normal.

**Statement.**
Letting $\Phi(u)=ℙ[Z \leq u]$ denote the standard normal distribution function we calculate that the distribution of $\vert Z\vert$ is

$$
    \begin{aligned}
    ℙ[\vert Z\vert \leq u] & =ℙ[-u \leq Z \leq u] \cr
    & =ℙ[Z \leq u]-ℙ[Z\lt-u] \cr
    & =\Phi(u)-\Phi(-u) \cr
    & =2 \Phi(u)-1 . \qquad (7.34)
    \end{aligned}
$$

**Proof.**

$$
    \begin{aligned}
    ℙ[\vert Z\vert \leq u] & =ℙ[-u \leq Z \leq u] \cr
    & =ℙ[Z \leq u]-ℙ[Z\lt-u] \cr
    & =\Phi(u)-\Phi(-u) \cr
    & =2 \Phi(u)-1 . \qquad (7.34)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Formula (7.34) requires $u \ge 0$: for $u \lt 0$, $\vert Z\vert \ge 0 \gt u$ implies $ℙ[\vert Z\vert \le u] = 0$, whereas $2\Phi(u) - 1 \lt 0$; thus for all $u \in ℝ$ the complete CDF is $F _ {\vert Z\vert}(u) = (2\Phi(u) - 1)\mathbb{1}\lbrace u \ge 0\rbrace$, which is continuous everywhere on $ℝ$ (since $2\Phi(0) - 1 = 0$) with half-normal density $f _ {\vert Z\vert}(u) = 2\phi(u)\mathbb{1}\lbrace u \gt 0\rbrace$ on $(0, \infty)$. For $u \ge 0$, disjointness $\lbrace Z \le u\rbrace = \lbrace-u \le Z \le u\rbrace \sqcup \lbrace Z \lt -u\rbrace$ gives the second line, absolute continuity of $Z \sim \mathrm{N}(0, 1)$ gives $ℙ[Z = -u] = 0$ so $ℙ[Z \lt -u] = \Phi(-u)$ in the third line, and evenness $\phi(-z) = \phi(z)$ gives $\Phi(-u) = \int _ {-\infty}^{-u}\phi(z)\thinspace dz = \int _ {u}^{\infty}\phi(v)\thinspace dv = 1 - \Phi(u)$ in the fourth line.

**Note.** The statement and derivation occupy the same aligned display (7.34). The intermediate lines use the symmetry of the standard normal distribution. Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 913-913, 915-922; proof lines 915-922; manuscript p. 180.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L508-L552)

---

### Theorem 7.11

**Depends on:** Assumption 7.2, Assumption 7.3, Assumption 7.4, Definition (7.12 t-statistic), Definition (7.12 absolute t-ratio), Theorem 7.9, Theorem 7.10, Theorem 5.2

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix, smooth full-rank transformation and positive definite transformed variance. Inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Standard normal convergence of the t-ratio and convergence of its absolute value to the absolute standard normal.

**Statement.**
**Theorem 7.11** Under Assumptions 7.2, 7.3, and 7.4, $T(\theta) \xrightarrow[d]{ } Z \sim \mathrm{\nobreakspace N}(0,1)$ and $\vert T(\theta)\vert \xrightarrow[d]{}\vert Z\vert$.

**Proof.**
By Theorems 7.9 and 7.10, $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } \mathrm{N}\left(0, V _ {\theta}\right)$ and $\widehat{V} _ {\theta} \xrightarrow[p]{ } V _ {\theta}$. Thus

$$
    \begin{aligned}
    T(\theta) & =\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \cr
    & =\frac{\sqrt{n}(\widehat{\theta}-\theta)}{\sqrt{\widehat{V} _ {\theta}}} \cr
    & \xrightarrow[d]{ } \frac{\mathrm{N}\left(0, V _ {\theta}\right)}{\sqrt{V _ {\theta}}} \cr
    & =Z \sim \mathrm{\nobreakspace N}(0,1) .
    \end{aligned}
$$

The last equality is the property that affine functions of normal variables are normal (Theorem 5.2).

This calculation requires that $V _ {\theta}\gt0$, otherwise the continuous mapping theorem cannot be employed. In practice this is an innocuous requirement as it only excludes degenerate sampling distributions. Formally we add the following assumption.

Assumption 7.4 states that $𝑽 _ {\theta}$ is positive definite. Since $𝑹$ is full rank under Assumption 7.3 a sufficient condition is that $𝑽 _ {\beta}\gt0$. Since $𝑸 _ {X X}\gt0$ a sufficient condition is ${\Omega\gt0}$. Thus Assumption 7.4 could be replaced by the assumption ${\Omega\gt0}$. Assumption 7.4 is weaker so this is what we use.

Since $T(\theta) \xrightarrow[d]{ } Z$ the continuous mapping theorem yields $\vert T(\theta)\vert \xrightarrow[d]{ }\vert Z\vert$.

**Note (addendum).** Mathematical completion: Here $q = 1$ ($\theta = r(\beta) \in ℝ$). Under `Assumptions 7.2`, `7.3`, and `7.4` ($V _ {\theta} \gt 0$), `Theorem 7.9` gives $U _ {n} := \sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} U \sim \mathrm{N}(0, V _ {\theta})$ and `Theorem 7.10` gives $\widehat{V} _ {\theta} \xrightarrow{p} V _ {\theta} \gt 0$ (for any of HC0–HC3). Continuity of $v \mapsto \sqrt{\max(v, 0)}$ at $V _ {\theta} \gt 0$ (`Theorem 6.6`) yields $\sqrt{\widehat{V} _ {\theta}} \xrightarrow{p} \sqrt{V _ {\theta}} \gt 0$ and $ℙ(G _ {n}) \to 1$ where $G _ {n} := \lbrace\widehat{V} _ {\theta} \gt 0\rbrace$. Writing $T(\theta) = U _ {n}/\sqrt{\widehat{V} _ {\theta}}$ on $G _ {n}$ (and ${0}$ on $G _ {n}^{c}$, an $o _ {p}(1)$ modification), Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`; `Theorem 6.7` applied to $(u, s) \mapsto u/s$ whose discontinuity set $ℝ \times \lbrace0\rbrace$ has probability ${0}$ under $(U, \sqrt{V _ {\theta}}){}$) and `Theorem 5.2` give $T(\theta) \xrightarrow{d} U/\sqrt{V _ {\theta}} =: Z \sim \mathrm{N}(0, 1)$, and `Theorem 6.7` applied to the everywhere continuous map $x \mapsto \vert x\vert$ gives $\vert T(\theta)\vert \xrightarrow{d} \vert Z\vert$. `Assumption 7.4` is indispensable: if $V _ {\theta} = 0$ (e.g., $e \equiv 0$), $\widehat{V} _ {\theta} \xrightarrow{p} 0$ and $T(\theta)$ degenerates (${0}/0$ when $e \equiv 0$).

**Note.** Section 7.12 standardizes the limiting normal variable and applies continuous mapping to the absolute value. Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 924-924; proof lines 889-902, 906-906, 912-912; manuscript p. 180.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L667-L768)

---

### Definition (7.13 point estimator)

**Depends on:** none

**Statement.**
The estimator $\widehat{\theta}$ is a **point estimator** for $\theta$, meaning that $\widehat{\theta}$ is a single value in $ℝ^{q}$.

**Note (addendum).** Mathematical completion: Formally, a point estimator $\widehat{\theta} = \widehat{\theta} _ {n}((Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n}))$ is a Borel-measurable map from the $n$-observation sample space $((ℝ \times ℝ^{k})^{n}, ℬ((ℝ \times ℝ^{k})^{n}))$ into $(ℝ^{q}, ℬ(ℝ^{q}))$ that depends solely on the observed sample and not on unknown features of the data-generating distribution $P$.

**Note.** Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 930-930; manuscript p. 180.

---

### Definition (7.13 set estimator)

**Depends on:** none

**Statement.**
A broader concept is a **set estimator** $\widehat{C}$ which is a collection of values in $ℝ^{q}$.

**Note (addendum).** Mathematical completion: In measure-theoretic statistics, for a data-dependent subset $\widehat{C} : \Omega \to 𝒫(ℝ^{q})$ to admit well-defined coverage probabilities $ℙ _ {P}[\theta \in \widehat{C}]$ across $\theta \in ℝ^{q}$, each section event $\lbrace\omega \in \Omega : \theta \in \widehat{C}(\omega)\rbrace$ must belong to $ℱ$ (i.e., the indicator $(\omega, \theta) \mapsto \mathbb{1}\lbrace\theta \in \widehat{C}(\omega)\rbrace$ is at least sectionwise $ℱ$-measurable for every $\theta \in ℝ^{q}$).

**Note.** Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 931-931; manuscript p. 180.

---

### Definition (7.13 interval estimator)

**Depends on:** Definition (7.13 set estimator)

**Statement.**
When the parameter $\theta$ is real-valued then it is common to focus on sets of the form $\widehat{C}=[\widehat{L}, \widehat{U}]$ which is called an **interval estimator** for $\theta$.

**Note (addendum).** Mathematical completion: Formally, a two-sided closed interval estimator $\widehat{C} = [\widehat{L}, \widehat{U}]$ is specified by Borel-measurable real random variables $\widehat{L}, \widehat{U} : \Omega \to ℝ$ satisfying $\widehat{L} \le \widehat{U}$ (or extended-real endpoints in $[-\infty, \infty]$ to encompass one-sided intervals such as $[\widehat{L}, \infty)$ in Section 7.19), guaranteeing $\lbrace\theta \in \widehat{C}\rbrace = \lbrace\widehat{L} \le \theta\rbrace \cap \lbrace\theta \le \widehat{U}\rbrace \in ℱ$ for every $\theta \in ℝ$.

**Note.** Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 932-932; manuscript p. 180.

---

### Definition (7.13 coverage probability)

**Depends on:** Definition (7.13 interval estimator)

**Statement.**
An interval estimator $\widehat{C}$ is a function of the data and hence is random. The **coverage probability** of the interval $\widehat{C}=[\widehat{L}, \widehat{U}]$ is $ℙ[\theta \in \widehat{C}]$. The randomness comes from $\widehat{C}$ as the parameter $\theta$ is treated as fixed.

**Note (addendum).** Mathematical completion: In the semiparametric projection model $𝒫$ of `Assumption 7.2`, the probability measure $ℙ = ℙ _ {P}$ and true functional value $\theta = \theta(P) = r(\beta(P))$ are both indexed by the full joint distribution $P \in 𝒫$ of $(Y, X)$ rather than by $\theta$ alone, so the coverage probability at $P \in 𝒫$ is $ℙ _ {P}[\theta(P) \in \widehat{C}] \in [0, 1]$ (`hansen_2022_probabilitystatistics :: Definition 14.2`).

**Note.** Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 934-934; manuscript p. 180.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (7.13 confidence interval)

**Depends on:** Definition (7.13 interval estimator), Definition (7.13 coverage probability)

**Statement.**
An interval estimator $\widehat{C}$ is called a **confidence interval** when the goal is to set the coverage probability to equal a pre-specified target such as 90\% or 95\%. $\widehat{C}$ is called a $1-\alpha$ confidence interval if $\inf _ {\theta} ℙ _ {\theta}[\theta \in \widehat{C}]=1-\alpha$.

**Note (addendum).** Mathematical completion: Because $\theta = r(\beta(P))$ does not uniquely determine the joint law $P$ in a projection model $𝒫$, the notation $\inf _ {\theta}ℙ _ {\theta}[\theta \in \widehat{C}] = 1 - \alpha$ ($\alpha \in (0, 1){}$) represents the uniform coverage requirement $\inf _ {P \in 𝒫}ℙ _ {P}[\theta(P) \in \widehat{C}] = 1 - \alpha$ (or $\ge 1 - \alpha$ in standard mathematical statistics when discrete distributions prevent exact attainment; `hansen_2022_probabilitystatistics :: Definition 14.3` and `hansen_2022_probabilitystatistics :: Definition 14.7`).

**Note.** Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 937-937; manuscript p. 180.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (7.13 conventional asymptotic confidence interval)

**Depends on:** Definition (7.11 asymptotic standard error), Definition (7.12 t-statistic), Definition (7.13 confidence interval)

**Statement.**
When $\widehat{\theta}$ is asymptotically normal with standard error $s(\widehat{\theta})$ the conventional confidence interval for $\theta$ takes the form

$$
    \widehat{C}=[\widehat{\theta}-c \times s(\widehat{\theta}), \quad \widehat{\theta}+c \times s(\widehat{\theta})] \qquad (7.35)
$$

where $c$ equals the $1-\alpha$ quantile of the distribution of $\vert Z\vert$. Using (7.34) we calculate that $c$ is equivalently the $1-\alpha / 2$ quantile of the standard normal distribution. Thus, $c$ solves

$$
    2 \Phi(c)-1=1-\alpha .
$$

This can be computed by, for example, $\mathtt{norminv}(1-\alpha / 2)$ in MATLAB. The confidence interval (7.35) is symmetric about the point estimator $\widehat{\theta}$ and its length is proportional to the standard error $s(\widehat{\theta})$.

Equivalently, (7.35) is the set of parameter values for $\theta$ such that the t-statistic $T(\theta)$ is smaller (in absolute value) than $c$, that is

$$
    \widehat{C}=\lbrace\theta:\vert T(\theta)\vert \leq c\rbrace=\left\lbrace\theta:-c \leq \frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \leq c\right\rbrace .
$$

**Referenced equations:**

$$
    \begin{aligned}
    ℙ[\vert Z\vert \leq u] & =ℙ[-u \leq Z \leq u] \cr
    & =ℙ[Z \leq u]-ℙ[Z\lt-u] \cr
    & =\Phi(u)-\Phi(-u) \cr
    & =2 \Phi(u)-1 . \qquad (7.34)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For any $\alpha \in (0, 1)$, $1 - \alpha/2 \in (1/2, 1)$ and strict monotonicity of $\Phi : (0, \infty) \to (1/2, 1)$ ensure a unique positive solution $c = \Phi^{-1}(1 - \alpha/2) \gt 0$ to $2\Phi(c) - 1 = 1 - \alpha$. Note that exact set equality between the interval (7.35) and the inverted $t$-test set $\lbrace\theta \in ℝ : \vert T(\theta)\vert \le c\rbrace$ (`hansen_2022_probabilitystatistics :: Result (14.8 inversion of t-statistics)`) requires strict positivity $s(\widehat{\theta}) \gt 0$: when $s(\widehat{\theta}) \gt 0$, multiplying $-c \le (\widehat{\theta} - \theta)/s(\widehat{\theta}) \le c$ by $s(\widehat{\theta})$ yields $\widehat{\theta} - c\thinspace s(\widehat{\theta}) \le \theta \le \widehat{\theta} + c\thinspace s(\widehat{\theta})$, whereas on the zero-standard-error boundary $\lbrace s(\widehat{\theta}) = 0\rbrace$, (7.35) collapses to $\lbrace\widehat{\theta}\rbrace$ while $(\widehat{\theta} - \theta)/0$ is undefined unless written in multiplication form $\lbrace\theta \in ℝ : \vert\widehat{\theta} - \theta\vert \le c\thinspace s(\widehat{\theta})\rbrace$.

**Note.** The interval is equivalently obtained by inverting the absolute t-ratio. Φ and Z are defined immediately before (7.34). Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 939-957; manuscript p. 180.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (7.13 asymptotic coverage probability)

**Depends on:** Definition (7.13 coverage probability), Definition (7.13 conventional asymptotic confidence interval), Definition (7.12 asymptotically pivotal statistic)

**Statement.**
We call the limit the **asymptotic coverage probability** and call $\widehat{C}$ an asymptotic $1-\alpha {\char"25}$ confidence interval for $\theta$. Since the t-ratio is asymptotically pivotal the asymptotic coverage probability is independent of the parameter $\theta$.

**Note (addendum).** Mathematical completion: Pointwise asymptotic coverage $\lim _ {n \to \infty}ℙ _ {P}[\theta(P) \in \widehat{C} _ {n}] = 1 - \alpha$ for each fixed $P \in 𝒫$ (`Theorem 7.12`) is strictly weaker than *uniform* asymptotic coverage $\liminf _ {n \to \infty}\inf _ {P \in 𝒫}ℙ _ {P}[\theta(P) \in \widehat{C} _ {n}] = 1 - \alpha$ (`hansen_2022_probabilitystatistics :: Definition 14.8`): over the unrestricted class $𝒫$ satisfying `Assumptions 7.2`–`7.4`, uniform asymptotic coverage of (7.35) equals ${0}$ even for the intercept-only sample mean (Bahadur and Savage (1956, Corollary 2); `hansen_2022_probabilitystatistics :: Definition 14.8` completion), whereas uniform asymptotic coverage $1 - \alpha$ holds over subclasses $𝒫 _ {0} \subset 𝒫$ with uniformly bounded $(4 + \delta)$-th moments, $\lambda _ {\min}(𝑸 _ {XX}) \ge c _ {1} \gt 0$, and $V _ {\theta}(P) \ge c _ {2} \gt 0$.

**Note.** The limit referred to here is the limit of the interval’s coverage probability as sample size increases. Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 966-966; manuscript p. 181.

**Note (references).** (1) Bahadur, Raghu R. and Leonard J. Savage (1956): “The nonexistence of certain statistical procedures in nonparametric problems,” *The Annals of Mathematical Statistics*, 27, 1115-1122. · [DOI 10.1214/aoms/1177728077](https://doi.org/10.1214/aoms/1177728077) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 7.12

**Depends on:** Assumption 7.2, Assumption 7.3, Assumption 7.4, Definition (7.13 conventional asymptotic confidence interval), Theorem 7.11, Result (7.12 distribution of the absolute standard normal)

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix, smooth full-rank transformation and positive definite transformed variance. Inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Pointwise limiting coverage of 1−α for the normal-quantile confidence interval.

**Statement.**
**Theorem 7.12** Under Assumptions 7.2, 7.3 and 7.4, for $\widehat{C}$ defined in (7.35) with $c=\Phi^{-1}(1-\alpha / 2), ℙ[\theta \in \widehat{C}] \rightarrow 1-\alpha$. For $c=1.96, ℙ[\theta \in \widehat{C}] \rightarrow 0.95$.

**Referenced equations:**

$$
    \widehat{C}=[\widehat{\theta}-c \times s(\widehat{\theta}), \quad \widehat{\theta}+c \times s(\widehat{\theta})] \qquad (7.35)
$$

**Proof.**
The coverage probability of this confidence interval is

$$
    ℙ[\theta \in \widehat{C}]=ℙ[\vert T(\theta)\vert \leq c] \rightarrow ℙ[\vert Z\vert \leq c]=1-\alpha
$$

where the limit is taken as $n \rightarrow \infty$, and holds because $T(\theta)$ is asymptotically $\vert Z\vert$ by Theorem 7.11.

**Note (printed slip).** The sentence justifying the coverage limit says that it holds 'because T(θ) is asymptotically &#124;Z&#124; by Theorem 7.11'. Read '&#124;T(θ)&#124; is asymptotically &#124;Z&#124;': Theorem 7.11 states that T(θ) converges in distribution to Z ~ N(0,1) and &#124;T(θ)&#124; to &#124;Z&#124;.

**Note (addendum).** Mathematical completion: Assume $q = 1$, $\alpha \in (0, 1)$ (so $c = \Phi^{-1}(1 - \alpha/2) \gt 0$), and `Assumptions 7.2`, `7.3`, and `7.4`. By `Theorem 7.10` and `Assumption 7.4`, $\widehat{V} _ {\theta} \xrightarrow{p} V _ {\theta} \gt 0$, so $A _ {n} := \lbrace s(\widehat{\theta}) \gt 0\rbrace = \lbrace\widehat{V} _ {\theta} \gt 0\rbrace$ satisfies $ℙ(A _ {n}^{c}) \to 0$. On $A _ {n}$, $\lbrace\theta \in \widehat{C}\rbrace = \lbrace\vert T(\theta)\vert \le c\rbrace$, giving $\vert ℙ[\theta \in \widehat{C}] - ℙ[\vert T(\theta)\vert \le c]\vert \le ℙ(A _ {n}^{c}) \to 0$. By `Theorem 7.11`, $\vert T(\theta)\vert \xrightarrow{d} \vert Z\vert$ ($Z \sim \mathrm{N}(0, 1){}$), and because the CDF $F _ {\vert Z\vert}(u) = (2\Phi(u) - 1)\mathbb{1}\lbrace u \ge 0\rbrace$ (`Result (7.12 distribution of the absolute standard normal)`) is continuous at $u = c \gt 0$, `Definition 6.2` yields $ℙ[\vert T(\theta)\vert \le c] \to F _ {\vert Z\vert}(c) = 2\Phi(\Phi^{-1}(1 - \alpha/2)) - 1 = 1 - \alpha$. At the rounded constant $c = 1.96$, $ℙ[\theta \in \widehat{C}] \to 2\Phi(1.96) - 1 \approx 0.950004$ (the exact ${0.95}$ critical value being $\Phi^{-1}(0.975) \approx 1.959964$).

**Note.** Section 7.13 rewrites coverage as the probability of an absolute t-ratio event and passes to its limiting distribution. Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 980-980; proof lines 959-965; manuscript p. 181.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L797-L906)

---

### Result (7.14 pointwise regression interval)

**Depends on:** Definition (7.13 conventional asymptotic confidence interval), Definition (7.10 estimated variance of a transformation)

**Regime.** Linear regression model, fixed evaluation point x and the asymptotic confidence interval of Section 7.13.

**Delivers.** A pointwise asymptotic 95% interval for the conditional mean.

**Statement.**
Thus an asymptotic 95\% confidence interval for $m(x)$ is

$$
    \left[x^{\prime} \widehat{\beta} \pm 1.96 \sqrt{x^{\prime} \widehat{𝑽} _ {\widehat{\beta}} x}\right] .
$$

**Proof.**
In the linear regression model the conditional expectation of $Y$ given $X=x$ is

$$
    m(x)=𝔼[Y \mid X=x]=x^{\prime} \beta .
$$

In some cases we want to estimate $m(x)$ at a particular point $x$. Notice that this is a linear function of $\beta$. Letting $r(\beta)=x^{\prime} \beta$ and $\theta=r(\beta)$ we see that $\widehat{m}(x)=\widehat{\theta}=x^{\prime} \widehat{\beta}$ and $𝑹=x$ so $s(\widehat{\theta})=\sqrt{x^{\prime} \widehat{𝑽} _ {\widehat{\beta}} x}$.

**Note (addendum).** Mathematical completion: Interpreting $m(x) = x'\beta$ as $𝔼[Y \mid X = x]$ requires the correctly specified linear CEF condition $𝔼[e \mid X] = 0$ a.s. (otherwise $x'\beta$ is the linear projection value), and applying `Theorem 7.12` at a fixed deterministic evaluation vector $x \in ℝ^{k}$ requires $x \ne 0$ (so $𝑹 = x$ has rank ${1}$, `Assumption 7.3`), `Assumption 7.2`, and $x'𝑽 _ {\beta}x \gt 0$ (`Assumption 7.4`, automatic for all $x \ne 0$ when ${\Omega \gt 0}$). Crucially, $ℙ[x'\beta \in [x'\widehat{\beta} \pm z _ {1-\alpha/2}\sqrt{x'\widehat{𝑽} _ {\widehat{\beta}}x}]] \to 1 - \alpha$ holds *pointwise* at a single fixed $x$, not simultaneously across $x \in ℝ^{k}$: by Cauchy–Schwarz on the inner product $(u, v) \mapsto u'\widehat{𝑽} _ {\widehat{\beta}}^{-1}v$, $\sup _ {x \in ℝ^{k} \setminus \lbrace0\rbrace} \vert x'(\widehat{\beta} - \beta)\vert/\sqrt{x'\widehat{𝑽} _ {\widehat{\beta}}x} = \sqrt{(\widehat{\beta} - \beta)'\widehat{𝑽} _ {\widehat{\beta}}^{-1}(\widehat{\beta} - \beta)} = \sqrt{W(\beta)} \xrightarrow{d} \sqrt{\chi _ {k}^{2}}$ (`Theorem 7.13`; Working and Hotelling (1929); Scheffé (1953)), so simultaneous $1 - \alpha$ bands across all $x \in ℝ^{k}$ require replacing $z _ {1-\alpha/2}$ by $\sqrt{\chi _ {k,1-\alpha}^{2}} \gt z _ {1-\alpha/2}$ ($k \ge 2$).

**Note.** The preceding passage identifies the conditional mean as a linear parameter transformation and supplies its standard error. Section 7.14 Regression Intervals. Source passage: Ch_07/Ch_07.md, lines 1001-1005; proof lines 994-1000; manuscript p. 182.

**Note (references).** (1) Scheffé, Henry (1953): “A method for judging all contrasts in the analysis of variance,” *Biometrika*, 40, 87-110. · [DOI 10.1093/biomet/40.1-2.87](https://doi.org/10.1093/biomet/40.1-2.87) (2) Working, Holbrook and Harold Hotelling (1929): “Applications of the theory of error to the interpretation of trends,” *Journal of the American Statistical Association*, 24, 73-85. · [DOI 10.1080/01621459.1929.10506274](https://doi.org/10.1080/01621459.1929.10506274)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L908-L979)

---

### Definition (7.15 point forecast and forecast error)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
Suppose we are given a value of the regressor vector $X _ {n+1}$ for an individual outside the sample and we want to forecast (guess) $Y _ {n+1}$ for this individual. This is equivalent to forecasting $Y _ {n+1}$ given $X _ {n+1}=x$ which will generally be a function of $x$. A reasonable forecasting rule is the conditional expectation $m(x)$ as it is the mean-square minimizing forecast. A point forecast is the estimated conditional expectation $\widehat{m}(x)=x^{\prime} \widehat{\beta}$. We would also like a measure of uncertainty for the forecast.

The forecast error is $\widehat{e} _ {n+1}=Y _ {n+1}-\widehat{m}(x)=e _ {n+1}-x^{\prime}(\widehat{\beta}-\beta)$.

**Note (addendum).** Mathematical completion: Formally, $(Y _ {n+1}, X _ {n+1})$ is an out-of-sample pair on $(\Omega, ℱ, ℙ)$ independent of the estimation sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and satisfying the linear CEF model $Y _ {n+1} = X _ {n+1}'\beta + e _ {n+1}$ with $𝔼[e _ {n+1} \mid X _ {n+1}] = 0$ a.s. and $𝔼[Y _ {n+1}^{2}] \lt \infty$, under which $m(x) = 𝔼[Y _ {n+1} \mid X _ {n+1} = x] = x'\beta$ uniquely minimizes conditional mean-squared forecast error $𝔼[(Y _ {n+1} - g(X _ {n+1}))^{2} \mid X _ {n+1}]$ (`Theorem 2.7`), and on $\lbrace X _ {n+1} = x\rbrace$ the plug-in forecast error decomposes as $\widehat{e} _ {n+1} = Y _ {n+1} - x'\widehat{\beta} = e _ {n+1} - x'(\widehat{\beta} - \beta)$.

**Note.** Section 7.15 Forecast Intervals. Source passage: Ch_07/Ch_07.md, lines 1070-1072; manuscript p. 183.

---

### Result (7.15 conditional forecast error variance)

**Depends on:** Definition (7.15 point forecast and forecast error)

**Regime.** Out-of-sample observation, conditional mean regression and independence of the new error from the in-sample estimator.

**Delivers.** Conditional forecast error variance decomposed into innovation variance and estimation variance.

**Statement.**

$$
    \begin{aligned}
    𝔼\left[\widehat{e} _ {n+1}^{2} \mid X _ {n+1}=x\right] & =𝔼\left[e _ {n+1}^{2}-2 x^{\prime}(\widehat{\beta}-\beta) e _ {n+1}+x^{\prime}(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} x \mid X _ {n+1}=x\right] \cr
    & =𝔼\left[e _ {n+1}^{2} \mid X _ {n+1}=x\right]+x^{\prime} 𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime}\right] x \cr
    & =\sigma^{2}(x)+x^{\prime} 𝑽 _ {\widehat{\beta}} x . \qquad (7.36)
    \end{aligned}
$$

**Proof.**
The forecast error is $\widehat{e} _ {n+1}=Y _ {n+1}-\widehat{m}(x)=e _ {n+1}-x^{\prime}(\widehat{\beta}-\beta)$.
As the out-of-sample error $e _ {n+1}$ is independent of the in-sample estimator $\widehat{\beta}$ this has conditional variance

**Note (addendum).** Mathematical completion: Clarify the conditioning $\sigma$-field in (7.36): in (7.9) and Section 7.8, $𝑽 _ {\widehat{\beta}} = \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ is a $\sigma(𝑿)$-measurable random matrix rather than the unconditional matrix $𝔼[(\widehat{\beta} - \beta)(\widehat{\beta} - \beta)']$ (which need not even be finite without inverse-moment bounds on $𝑿'𝑿$). Assuming $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and $(Y _ {n+1}, X _ {n+1})$ are mutually independent with $𝔼[e _ {i} \mid X _ {i}] = 0$ a.s., $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i}) \lt \infty$, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, conditioning on *both* the in-sample design $𝑿$ and $X _ {n+1} = x$ gives $𝔼[(\widehat{\beta} - \beta)e _ {n+1} \mid 𝑿, X _ {n+1} = x] = 𝔼[\widehat{\beta} - \beta \mid 𝑿]\thinspace 𝔼[e _ {n+1} \mid X _ {n+1} = x] = 0$ and $𝔼[(\widehat{\beta} - \beta)(\widehat{\beta} - \beta)' \mid 𝑿, X _ {n+1} = x] = 𝑽 _ {\widehat{\beta}}$, establishing the exact conditional identity $𝔼[\widehat{e} _ {n+1}^{2} \mid 𝑿, X _ {n+1} = x] = \sigma^{2}(x) + x'𝑽 _ {\widehat{\beta}}x$ (whereas conditioning on $X _ {n+1} = x$ alone yields $\sigma^{2}(x) + x'𝔼[𝑽 _ {\widehat{\beta}}]x$ when $𝔼\Vert 𝑽 _ {\widehat{\beta}}\Vert _ {F} \lt \infty$).

**Note.** The forecast-error identity and the independence justification immediately precede the variance calculation. The statement contains the three-line calculation. Section 7.15 Forecast Intervals. Source passage: Ch_07/Ch_07.md, lines 1075-1081; proof lines 1072-1073; manuscript p. 184.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L1818-L1873). Also: [`result_7_15_conditional_forecast_error_variance_random`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L1738-L1816), [`result_7_15_conditional_forecast_error_variance`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L1094-L1736)

---

[Previous part](part_03.md) · [Next part](part_05.md)
