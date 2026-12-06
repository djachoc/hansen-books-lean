[Econometrics: records](../README.md) / [`ch20`](../ch20.md) / part 3 of 6

### Definition (20.10 spectral norm)

**Depends on:** none

**Statement.**
The norm in (20.19) is the **spectral norm**

$$
    \Vert 𝑨\Vert=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}
$$

where $\lambda _ {\text {max }}(𝑩)$ denotes the largest eigenvalue of the matrix $𝑩$. For a full description see Section A.23.

**Referenced equations:**

$$
    \left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert \xrightarrow{p} 0 . \qquad (20.19)
$$

**Note (addendum).** Mathematical completion: On rectangular $m \times k$ real matrices $𝑨$, the operator ${2}$-norm $\Vert 𝑨\Vert := \sup _ {c \in ℝ^{k} \setminus \lbrace0\rbrace} \frac{\Vert 𝑨c\Vert _ {2}}{\Vert c\Vert _ {2}} = (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2} = \sigma _ {\max}(𝑨)$ (`Definition (A.23 spectral norm)`) coincides with $\max _ {1 \le j \le K}\vert\lambda _ {j}(𝑨)\vert$ whenever $𝑨$ is $K \times K$ symmetric (by orthogonal diagonalization `Theorem A.3`). It is submultiplicative ($\Vert 𝑨𝑩\Vert \le \Vert 𝑨\Vert\Vert 𝑩\Vert$), satisfies $\Vert 𝑨c\Vert _ {2} \le \Vert 𝑨\Vert\Vert c\Vert _ {2}$, and relates to the Frobenius norm $\Vert 𝑨\Vert _ {F} = (\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨))^{1/2} = (\sum _ {j}\sigma _ {j}(𝑨)^{2})^{1/2}$ via $\Vert 𝑨\Vert \le \Vert 𝑨\Vert _ {F} \le \sqrt{\mathop{\mathrm{rank}}\nolimits(𝑨)}\thinspace\Vert 𝑨\Vert$ (`Result (Norm Equivalence B.20)`), which is why replacing $\Vert\cdot\Vert$ by $\Vert\cdot\Vert _ {F}$ on a full-rank $K \times K$ deviation $\widetilde{𝑸} _ {K} - 𝑰 _ {K}$ loses a $\sqrt{K}$ factor relative to $\sqrt{\log K}$ in `Theorem 20.4`.

**Note.** Defines the matrix spectral norm $\Vert 𝑨\Vert = (\lambda _ {\max}(𝑨^{\prime} 𝑨))^{1/2}$ used in Theorem 20.4 and subsequent matrix convergence results. Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 443-449; manuscript p. 719-720.

---

### Theorem 20.5

**Depends on:** Definition (20.10 sample and standardized design matrices), Assumption 20.1, Theorem 20.4, Definition (20.10 spectral norm)

**Regime.** n, K -> infinity; inherited: Assumption 20.1 (and i.i.d. sampling via Theorem 20.4)

**Delivers.** spectral-norm consistency of the inverse standardized design matrix &#124;&#124;Q_tilde_K^{-1} - I_K&#124;&#124; ->\_p 0 and eigenvalue convergence lambda_max(Q_tilde_K^{-1}) = 1 / lambda_min(Q_tilde_K) ->\_p 1

**Statement.**
**Theorem 20.5** If Assumption 20.1 holds then

$$
    \left\Vert\widetilde{𝑸} _ {K}^{-1}-𝑰 _ {K}\right\Vert \xrightarrow{p} 0 \qquad (20.20)
$$

and

$$
    \lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)=1 / \lambda _ {\min }\left(\widetilde{𝑸} _ {K}\right) \xrightarrow{p} 1 . \qquad (20.21)
$$

**Proof.**
By the spectral decomposition we can write $\widetilde{𝑸} _ {K}=𝑯^{\prime} \Lambda 𝑯$ where $𝑯^{\prime} 𝑯=𝑰 _ {K}$ and $\Lambda=\mathop{\mathrm{diag}}\nolimits\left(\lambda _ {1}, \ldots, \lambda _ {K}\right)$ are the eigenvalues. Then

$$
    \left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert=\left\Vert 𝑯^{\prime}\left(\Lambda-𝑰 _ {K}\right) 𝑯\right\Vert=\left\Vert\Lambda-𝑰 _ {K}\right\Vert=\max _ {j \leq K}\left\vert\lambda _ {j}-1\right\vert \xrightarrow[p]{ } 0
$$

by Theorem 20.4. This implies $\min _ {j \leq K}\left\vert\lambda _ {j}\right\vert \xrightarrow[p]{ } 1$ which is (20.21). Similarly

$$
    \begin{aligned}
    \left\Vert\widetilde{𝑸} _ {K}^{-1}-𝑰 _ {K}\right\Vert & =\left\Vert 𝑯^{\prime}\left(\Lambda^{-1}-𝑰 _ {K}\right) 𝑯\right\Vert \cr
    & =\left\Vert\Lambda^{-1}-𝑰 _ {K}\right\Vert \cr
    & =\max _ {j \leq K}\left\vert\lambda _ {j}^{-1}-1\right\vert \cr
    & \leq \frac{\max _ {j \leq K}\left\vert1-\lambda _ {j}\right\vert}{\min _ {j \leq K}\left\vert\lambda _ {j}\right\vert} \underset{p}{\longrightarrow} 0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $\widetilde{𝑸} _ {K} \ge 0$ can be singular in finite samples (whenever $K \gt n$ or sample points tie), $\widetilde{𝑸} _ {K}^{-1}$ is interpreted via the Moore-Penrose pseudoinverse $\widetilde{𝑸} _ {K}^{-}$ on the vanishing complement of the good event $E _ {n} := \lbrace\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \le 1/2\rbrace$, which satisfies $ℙ(E _ {n}) \to 1$ by `Theorem 20.4`. On $E _ {n}$, Weyl's eigenvalue perturbation inequality (Horn and Johnson (2012, Theorem 4.3.1)) ensures every eigenvalue $\lambda _ {j}$ of symmetric $\widetilde{𝑸} _ {K}$ satisfies $\lambda _ {j} \ge 1 - \max _ {1 \le m \le K}\vert\lambda _ {m} - 1\vert = 1 - \Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \ge 1/2 \gt 0$; strict positivity $\lambda _ {j} \gt 0$ is what licenses both $\widetilde{𝑸} _ {K} \gt 0$ (invertibility w.p.a. 1) and the proof's identification $\min _ {j}\vert\lambda _ {j}\vert = \lambda _ {\min}(\widetilde{𝑸} _ {K})$ and $\Vert\widetilde{𝑸} _ {K}^{-1}\Vert = \max _ {j}\vert\lambda _ {j}^{-1}\vert = (\lambda _ {\min}(\widetilde{𝑸} _ {K}))^{-1} \le 2$, yielding $\Vert\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K}\Vert = \Vert\widetilde{𝑸} _ {K}^{-1}(𝑰 _ {K} - \widetilde{𝑸} _ {K})\Vert \le \Vert\widetilde{𝑸} _ {K}^{-1}\Vert\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \le 2\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert = O _ {p}(\zeta _ {K}\sqrt{\log(K)/n}) = o _ {p}(1)$ on $E _ {n}$. Furthermore, by Ostrowski's congruence theorem (Horn and Johnson (2012, Theorem 4.5.9)) and Part 1 of `Assumption 20.1`, $\lambda _ {\min}(\widehat{𝑸} _ {K}) = \lambda _ {\min}(𝑸 _ {K}^{1/2}\widetilde{𝑸} _ {K}𝑸 _ {K}^{1/2}) \ge \lambda _ {\min}(𝑸 _ {K})\lambda _ {\min}(\widetilde{𝑸} _ {K}) \ge \underline{\lambda}/2 \gt 0$ on $E _ {n}$, proving $𝑿 _ {K}^{\prime}𝑿 _ {K} = n\widehat{𝑸} _ {K}$ is invertible w.p.a. 1.

**Note.** Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 453-463; proof lines 1126-1143; manuscript p. 720.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesGramConcentration.lean#L252-L262)

---

### Definition (20.11 integrated squared error)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.1 series least squares estimator)

**Statement.**
For series regression it turns out to be simplest to describe convergence with respect to **integrated squared error (ISE)**. We define the latter as

$$
    \mathop{\mathrm{ISE}}\nolimits(K)=\int\left(\hat{m} _ {K}(x)-m(x)\right)^{2} d F(x) \qquad (20.22)
$$

where $F$ is the marginal distribution of $X$. $\mathop{\mathrm{ISE}}\nolimits(K)$ is the average squared distance between $\widehat{m} _ {K}(x)$ and $m(x)$, weighted by the marginal distribution of $X$. The ISE is random, depends on both sample size $n$ and model complexity $K$, and its distribution is determined by the joint distribution of $(Y, X)$.

**Note (addendum).** Mathematical completion: In $\mathop{\mathrm{ISE}}\nolimits = \int (\widehat{m} _ {K}(x) - m(x))^{2}\thinspace dF(x)$, the integral is taken over $x$ with respect to the marginal regressor law $F = P _ {X}$ while holding the sample-dependent function $\widehat{m} _ {K}(\cdot)$ fixed, so $\mathop{\mathrm{ISE}}\nolimits = 𝔼 _ {X^{\ast}}[(\widehat{m} _ {K}(X^{\ast}) - m(X^{\ast}))^{2} \mid (Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})]$ for an independent test draw $X^{\ast} \sim P _ {X}$ is a non-negative random variable (distinct from the deterministic integrated mean squared error $\mathop{\mathrm{IMSE}}\nolimits = 𝔼[\mathop{\mathrm{ISE}}\nolimits]$). Expanding $\widehat{m} _ {K}(x) - m(x) = X _ {K}(x)^{\prime}(\widehat{\beta} _ {K} - \beta _ {K}) - r _ {K}(x)$ and using population projection orthogonality $\int X _ {K}(x)r _ {K}(x)\thinspace dF(x) = 𝔼[X _ {K}r _ {K}(X)] = 0$ (`Definition (20.1 linear series regression model and projection approximation)`) immediately yields the exact sample-wise Pythagorean identity (20.23), $\mathop{\mathrm{ISE}}\nolimits = \delta _ {K}^{2} + (\widehat{\beta} _ {K} - \beta _ {K})^{\prime}𝑸 _ {K}(\widehat{\beta} _ {K} - \beta _ {K})$, for every realization of $\widehat{\beta} _ {K} \in ℝ^{K}$.

**Note.** Defines the random integrated squared error $\mathop{\mathrm{ISE}}\nolimits(K) = \int (\widehat{m} _ K(x) - m(x))^2 d F(x)$ weighted by the marginal distribution $F$ of $X$. Section 20.11 Consistent Estimation. Source passage: Ch_20/Ch_20.md, lines 474-480; manuscript p. 720.

---

### Theorem 20.6

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.1 series least squares estimator), Definition 20.1, Definition (20.9 normalized regressor length), Definition (20.10 sample and standardized design matrices), Assumption 20.1, Theorem 20.5, Definition (20.11 integrated squared error), Result (Quadratic Inequality B.18)

**Regime.** i.i.d. sample with E[Y^2] < infinity (from (20.1) and proof); delta_K = o(1) as n, K -> infinity; inherited: Assumption 20.1

**Delivers.** ISE consistency of the series estimator: ISE(K) = o_p(1)

**Statement.**
**Theorem 20.6** Under Assumption 20.1 and $\delta _ {K}=o(1)$, then as $n, K \rightarrow \infty$,

$$
    \mathop{\mathrm{ISE}}\nolimits(K)=o _ {p}(1) . \qquad (20.23)
$$

**Referenced equations:**

$$
    r _ {K}(x)=m(x)-X _ {K}(x)^{\prime} \beta _ {K} \qquad (20.12)
$$

$$
    \left(X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{1 / 2} \leq \zeta _ {K} . \qquad (20.17)
$$

$$
    \begin{aligned}
    \widetilde{X} _ {K i} & =𝑸 _ {K}^{-1 / 2} X _ {K i} \cr
    \widetilde{𝑸} _ {K} & =\frac{1}{n} \sum _ {i=1}^{n} \widetilde{X} _ {K i} \widetilde{X} _ {K i}^{\prime} .
    \end{aligned}
    \qquad (20.18)
$$

$$
    \lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)=1 / \lambda _ {\min }\left(\widetilde{𝑸} _ {K}\right) \xrightarrow{p} 1 . \qquad (20.21)
$$

$$
    𝒃^{\prime} 𝑨 𝒃 \leq\Vert 𝑨\Vert 𝒃^{\prime} 𝒃 . \qquad (\text{B.18})
$$

**Proof.**
Using (20.12) we can write

$$
    \widehat{m} _ {K}(x)-m(x)=X _ {K}(x)^{\prime}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)-r _ {K}(x) . \qquad (20.43)
$$

Since $e _ {K}=r _ {K}+e$ is a projection error it satisfies $𝔼\left[X _ {K} e _ {K}\right]=0$. Since $e$ is a regression error it satisfies $𝔼\left[X _ {K} e\right]=0$. We deduce $𝔼\left[X _ {K} r _ {K}\right]=0$. Hence $\int X _ {K}(x) r _ {K}(x) f(x) d x=𝔼\left[X _ {K} r _ {K}\right]=0$. Also observe that
$\int X _ {K}(x) X _ {K}(x)^{\prime} d F(x)=𝑸 _ {K}$ and $\int r _ {K}(x)^{2} d F(x)=𝔼\left[r _ {K}^{2}\right]=\delta _ {K}^{2}$. Then

$$
    \begin{aligned}
    \mathop{\mathrm{ISE}}\nolimits(K) & =\int\left(X _ {K}(x)^{\prime}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)-r _ {K}(x)\right)^{2} d F(x) \cr
    & =\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime}\left(\int X _ {K}(x) X _ {K}(x)^{\prime} d F(x)\right)\left(\widehat{\beta} _ {K}-\beta _ {K}\right) \cr
    & -2\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime}\left(\int X _ {K}(x) r _ {K}(x) d F(x)\right)+\int r _ {K}(x)^{2} d F(x) \cr
    & =\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)+\delta _ {K}^{2} .
    \end{aligned}
    \qquad (20.44)
$$

We calculate that

$$
    \begin{aligned}
    \left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\widehat{\beta} _ {K}-\beta _ {K}\right) & =\left(𝒆 _ {K}^{\prime} 𝑿 _ {K}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} 𝑸 _ {K}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & =\left(𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)\left(\widetilde{𝑿} _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & =n^{-2}\left(𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K}\right) \widetilde{𝑸} _ {K}^{-1} \widetilde{𝑸} _ {K}^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & \leq\left(\lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)\right)^{2}\left(n^{-2} 𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K} \widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & \leq O _ {p}(1)\left(n^{-2} 𝒆 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒆 _ {K}\right)
    \end{aligned}
    \qquad (20.45)
$$

where $\widetilde{𝑿} _ {K}$ and $\widetilde{𝑸} _ {K}$ are the orthogonalized regressors as defined in (20.18). The first inequality is the Quadratic Inequality (B.18), the second is (20.21).

Using the fact that $X _ {K} e _ {K}$ are mean zero and uncorrelated, (20.17), $𝔼\left[e _ {K}^{2}\right] \leq 𝔼\left[Y^{2}\right]\lt\infty$, and Assumption 20.1.2,

$$
    \begin{aligned}
    𝔼\left[n^{-2} 𝒆 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒆 _ {K}\right] & =n^{-1} 𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} e _ {K}^{2}\right] \cr
    & \leq \frac{\zeta _ {K}^{2}}{n} 𝔼\left[e _ {K}^{2}\right] \leq o(1) .
    \end{aligned}
    \qquad (20.46)
$$

This shows that (20.45) is $o _ {p}(1)$. Combined with (20.44) we find $\mathop{\mathrm{ISE}}\nolimits(K)=o _ {p}(1)$ as claimed.

**Note (addendum).** Mathematical completion: Implicitly assumes $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $ℙ[X _ {i} \in S] = 1$, $𝔼[Y^{2}] \lt \infty$ (so orthogonal projection gives $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$, $\delta _ {K}^{2} \lt \infty$, and $𝔼[e^{2}] \lt \infty$), and $K = K _ {n} \to \infty$ (if $K$ were fixed at $K = 1$, $\log K = 0$ in Part 2 of `Assumption 20.1` would not imply $\zeta _ {1}^{2}/n \to 0$, though at fixed $K$ we already have $\zeta _ {K}^{2}/n = O(n^{-1}) \to 0$). Two steps in the proof warrant explicit Lean-4 verification: (1) although line 1151 writes $\int X _ {K}(x)r _ {K}(x)f(x)\thinspace dx = 0$ as if $X$ had a Lebesgue density $f$, no density is needed—for any Borel law $F = P _ {X}$, $\int X _ {K}(x)r _ {K}(x)\thinspace dF(x) = 𝔼[X _ {K}(m(X) - X _ {K}^{\prime}\beta _ {K})] = 𝔼[X _ {K}e _ {K}] - 𝔼[X _ {K}𝔼[e \mid X]] = 0$ by `Theorem 2.3`, establishing (20.44) and $𝔼[\widetilde{X} _ {Ki}r _ {Ki}] = 𝑸 _ {K}^{-1/2}𝔼[X _ {K}r _ {K}(X)] = 0$; (2) (20.45) holds w.p.a. 1 on $E _ {n} = \lbrace\lambda _ {\min}(\widetilde{𝑸} _ {K}) \ge 1/2\rbrace$ (`Theorem 20.5`), where $\Vert\widetilde{𝑸} _ {K}^{-1}\Vert \le 2$, and combining $𝔼\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}r _ {Ki}\Vert _ {2}^{2} = n^{-1}𝔼[\zeta _ {K}(X)^{2}r _ {K}(X)^{2}] \le (\zeta _ {K}^{2}/n)\delta _ {K}^{2} = o(\delta _ {K}^{2})$ (using $\zeta _ {K}^{2}/n \le \zeta _ {K}^{2}\log(K)/n \to 0$ for $K \ge 3$) with $𝔼[\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}e _ {i}\Vert _ {2}^{2} \mid 𝑿] = n^{-2}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}^{\prime}\widetilde{X} _ {Ki}\sigma^{2}(X _ {i})$ yields $(\widehat{\beta} _ {K} - \beta _ {K})^{\prime}𝑸 _ {K}(\widehat{\beta} _ {K} - \beta _ {K}) \le 8\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}r _ {Ki}\Vert _ {2}^{2} + 8\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}e _ {i}\Vert _ {2}^{2}$ on $E _ {n}$ via $\Vert\widetilde{𝑸} _ {K}^{-1}\Vert \le 2$ with `Result (Quadratic Inequality B.18)` and $(a + b)^{2} \le 2a^{2} + 2b^{2}$ (`Result (c2 Inequality B.10)`), whose second term has conditional expectation $\frac{8}{n^{2}}\sum _ {i=1}^{n}\zeta _ {K}(X _ {i})^{2}\sigma^{2}(X _ {i})$ and unconditional expectation bounded by $\frac{8\bar{\sigma}^{2}K}{n}$ whenever $\sigma^{2}(X) \le \bar{\sigma}^{2}$.

**Note.** Section 20.11 Consistent Estimation. Source passage: Ch_20/Ch_20.md, lines 483-487; proof lines 1145-1189; manuscript p. 720.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesRiskBounds.lean#L324-L331)

---

### Theorem 20.7

**Depends on:** Definition (20.2 polynomial regression model), Definition (20.5 spline regression model and sieve basis), Definition 20.1, Theorem 20.2, Assumption 20.1, Definition (20.11 integrated squared error), Theorem 20.6

**Regime.** i.i.d. sample; conditional variance bounded sigma^2(x) <= sigma_bar^2 < infinity; for (20.25), m''(x) uniformly continuous (with compact support S as in Theorem 20.2) and polynomial or spline basis; n, K -> infinity; inherited: Assumption 20.1

**Delivers.** ISE convergence rate ISE(K) <= O_p(delta_K^2 + K / n), specializing to O_p(K^{-4} + K / n) under uniformly continuous m''

**Statement.**
**Theorem 20.7** Under Assumption 20.1 and $\sigma^{2}(x) \leq \bar{\sigma}^{2}\lt\infty$, then as $n, K \rightarrow \infty$,

$$
    \mathop{\mathrm{ISE}}\nolimits(K) \leq O _ {p}\left(\delta _ {K}^{2}+\frac{K}{n}\right) \qquad (20.24)
$$

where $\delta _ {K}^{2}$ is the expected squared prediction error (20.13). Furthermore, if $m^{\prime \prime}(x)$ is uniformly continuous then for polynomial or spline basis functions

$$
    \mathop{\mathrm{ISE}}\nolimits(K) \leq O _ {p}\left(K^{-4}+\frac{K}{n}\right) . \qquad (20.25)
$$

**Referenced equations:**

$$
    \delta _ {K}^{2}=𝔼\left[r _ {K}^{2}\right] . \qquad (20.13)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{ISE}}\nolimits(K) & =\int\left(X _ {K}(x)^{\prime}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)-r _ {K}(x)\right)^{2} d F(x) \cr
    & =\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime}\left(\int X _ {K}(x) X _ {K}(x)^{\prime} d F(x)\right)\left(\widehat{\beta} _ {K}-\beta _ {K}\right) \cr
    & -2\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime}\left(\int X _ {K}(x) r _ {K}(x) d F(x)\right)+\int r _ {K}(x)^{2} d F(x) \cr
    & =\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)+\delta _ {K}^{2} .
    \end{aligned}
    \qquad (20.44)
$$

$$
    \begin{aligned}
    \left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\widehat{\beta} _ {K}-\beta _ {K}\right) & =\left(𝒆 _ {K}^{\prime} 𝑿 _ {K}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} 𝑸 _ {K}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & =\left(𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)\left(\widetilde{𝑿} _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & =n^{-2}\left(𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K}\right) \widetilde{𝑸} _ {K}^{-1} \widetilde{𝑸} _ {K}^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & \leq\left(\lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)\right)^{2}\left(n^{-2} 𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K} \widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & \leq O _ {p}(1)\left(n^{-2} 𝒆 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒆 _ {K}\right)
    \end{aligned}
    \qquad (20.45)
$$

$$
    \begin{aligned}
    𝔼\left[n^{-2} 𝒆 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒆 _ {K}\right] & =n^{-1} 𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} e _ {K}^{2}\right] \cr
    & \leq \frac{\zeta _ {K}^{2}}{n} 𝔼\left[e _ {K}^{2}\right] \leq o(1) .
    \end{aligned}
    \qquad (20.46)
$$

**Proof.**
The assumption $\sigma^{2}(x) \leq \bar{\sigma}^{2}$ implies that

$$
    𝔼\left[e _ {K}^{2} \mid X\right]=𝔼\left[\left(r _ {K}+e\right)^{2} \mid X\right]=r _ {K}^{2}+\sigma^{2}(X) \leq r _ {K}^{2}+\bar{\sigma}^{2} .
$$

Thus (20.46) is bounded by

$$
    \begin{aligned}
    n^{-1} 𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} r _ {K}^{2}\right]+n^{-1} 𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right] \bar{\sigma}^{2} & \leq \frac{\zeta _ {K}^{2}}{n} 𝔼\left[r _ {K}^{2}\right]+n^{-1} 𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(𝑸 _ {K}^{-1} X _ {K} X _ {K}^{\prime}\right)\right] \bar{\sigma}^{2} \cr
    & =\frac{\zeta _ {K}^{2}}{n} \delta _ {K}^{2}+n^{-1} \mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\right) \bar{\sigma}^{2} \cr
    & \leq o\left(\delta _ {K}^{2}\right)+\frac{K}{n} \bar{\sigma}^{2}
    \end{aligned}
$$

where the inequality is Assumption 20.1.2. This implies (20.45) is $o _ {p}\left(\delta _ {K}^{2}\right)+O _ {p}(K / n)$. Combined with (20.44) we find $\mathop{\mathrm{ISE}}\nolimits(K)=O _ {p}\left(\delta _ {K}^{2}+K / n\right)$ as claimed.

**Note (addendum).** Mathematical completion: Retains the i.i.d. sampling and $K = K _ {n} \to \infty$ premises of `Theorem 20.6` with $\sup _ {x \in S}\sigma^{2}(x) \le \bar{\sigma}^{2} \lt \infty$ (or $P _ {X}$-essential supremum $\sigma^{2}(X) \le \bar{\sigma}^{2}$ a.s., since $𝔼[\widetilde{X} _ {Ki}^{\prime}\widetilde{X} _ {Ki}\sigma^{2}(X _ {i})] \le \bar{\sigma}^{2}𝔼[\zeta _ {K}(X _ {i})^{2}] = \bar{\sigma}^{2}K$), while (20.25) additionally inherits from `Theorem 20.2` that $S = [a, b]$ is a compact interval and—for splines—that knots are uniform or quasi-uniform ($\max _ {k}(\tau _ {k+1} - \tau _ {k}) = O(K^{-1}){}$); note also that if $\alpha \in ℤ _ {\ge 1}$ with $m \in C^{\alpha}([a, b])$ and $s \ge \alpha$, `Theorem 20.2` actually gives the slightly sharper $o(K^{-2\alpha}) + O _ {p}(K/n)$, whereas $O(K^{-2\alpha}) + O _ {p}(K/n)$ covers both the linear-spline case ($s = 1, \alpha = 2$) and Hölder smoothness $m \in \Lambda^{\alpha}([a, b])$. *Uniform (*$L^{\infty}$*) convergence rate (Newey (1997, Theorem 1); Li and Racine (2007, Theorem 15.1))*: Combining $\widehat{m} _ {K}(x) - m(x) = X _ {K}(x)^{\prime}(\widehat{\beta} _ {K} - \beta _ {K}) - r _ {K}(x)$ with Cauchy-Schwarz $\vert X _ {K}(x)^{\prime}(\widehat{\beta} _ {K} - \beta _ {K})\vert \le \zeta _ {K}(x)((\widehat{\beta} _ {K} - \beta _ {K})^{\prime}𝑸 _ {K}(\widehat{\beta} _ {K} - \beta _ {K}))^{1/2}$ (`Result (Schwarz Inequality B.12)`), $(\widehat{\beta} _ {K} - \beta _ {K})^{\prime}𝑸 _ {K}(\widehat{\beta} _ {K} - \beta _ {K}) = O _ {p}(\delta _ {K}^{2} + K/n)$ from the proof of `Theorem 20.7`, and $\sup _ {x \in S}\vert r _ {K}(x)\vert \le (1 + \zeta _ {K})\delta _ {K}^{\ast} = O(\zeta _ {K}\delta _ {K}^{\ast})$ from (20.57) yields $\sup _ {x \in S}\vert\widehat{m} _ {K}(x) - m(x)\vert = O _ {p}\bigl(\zeta _ {K}(\sqrt{K/n} + \delta _ {K}^{\ast})\bigr) = O _ {p}\bigl(\zeta _ {K}(\sqrt{K/n} + K^{-\alpha})\bigr)$ (and for quasi-uniform B-splines where $L^{2}$-projection is $L^{\infty}$-bounded, $\sup _ {x \in S}\vert r _ {K}(x)\vert = O(\delta _ {K}^{\ast})$ improves the bias term to $K^{-\alpha}$; Huang (2003, Theorem 2.2)). *Stone optimal minimax rate (Stone (1982))*: For $d$-variate $m \in \Lambda^{s}([0, 1]^{d})$ ($s \gt 0$), tensor-product splines of degree $\ge \lfloor s\rfloor$ or polynomials have $\delta _ {K}^{\ast} = O(K^{-s/d})$ (effective exponent $\alpha = s/d$), so $\mathop{\mathrm{ISE}}\nolimits = O _ {p}(K^{-2s/d} + K/n)$; balancing $K \asymp n^{d/(2s + d)}$ achieves the Stone minimax-optimal $L^{2}(P _ {X})$ rate $\Vert\widehat{m} _ {K} - m\Vert _ {L^{2}(P _ {X})} = O _ {p}(n^{-s/(2s + d)})$ ($\mathop{\mathrm{ISE}}\nolimits = O _ {p}(n^{-2s/(2s + d)}){}$), which satisfies Part 2 of `Assumption 20.1` for tensor splines ($\zeta _ {K} = O(K^{1/2})$, needing $\frac{\log n}{n^{2s/(2s+d)}} \to 0$, valid for all $s \gt 0$) and for tensor polynomials ($\zeta _ {K} = O(K)$, needing $n^{\frac{2d}{2s+d}-1}\log n \to 0$, valid whenever $2s \gt d$).

**Note.** The proof in Section 20.31 establishes the general bound (20.24) by refining (20.44)–(20.46) from the proof of Theorem 20.6; the specialization (20.25) follows by substituting $\delta _ K \leq O(K^{-2})$ from Theorem 20.2 when $m^{\prime\prime}(x)$ is uniformly continuous on compact support. Based on Newey (1997). Commentary below the box notes that balancing $K^{-4}$ and $K / n$ yields the rate-optimal series order $K \sim n^{1/5}$ and optimal convergence rate $\mathop{\mathrm{ISE}}\nolimits(K) \leq O _ p(n^{-4/5})$. Section 20.12 Convergence Rate. Source passage: Ch_20/Ch_20.md, lines 497-507; proof lines 1191-1207; manuscript p. 721.

**Note (references).** (1) Huang, Jianhua Z. (2003): “Local asymptotics for polynomial spline regression,” *The Annals of Statistics*, 31, 1600-1635. · [DOI 10.1214/aos/1065705120](https://doi.org/10.1214/aos/1065705120) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0) (4) Stone, Charles J. (1982): “Optimal global rates of convergence for nonparametric regression,” *The Annals of Statistics*, 10, 1040-1053. · [DOI 10.1214/aos/1176345969](https://doi.org/10.1214/aos/1176345969)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesRiskBounds.lean#L333-L343). Also: [`theorem_20_7_linear_spline`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L72-L98)

---

### Definition (20.13 linear functional estimator and variance)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.1 series least squares estimator), Definition (20.7 series weight functions and kernel representation)

**Statement.**
Take a parameter $\theta=a(m)$ which is a real-valued linear function of the regression function. This includes the regression function $m(x)$ at a given point $x$, derivatives of $m(x)$, and integrals over $m(x)$. Given $\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K}$ as an estimator for $m(x)$, the estimator for $\theta$ is $\widehat{\theta} _ {K}=a\left(\widehat{m} _ {K}\right)=a _ {K}^{\prime} \widehat{\beta} _ {K}$ for some $K \times 1$ vector of constants $a _ {K} \neq 0$. (The relationship $a\left(\widehat{m} _ {K}\right)=a _ {K}^{\prime} \widehat{\beta} _ {K}$ follows because $a$ is linear in $m$ and $\widehat{m} _ {K}$ is linear in $\widehat{\beta} _ {K}$.)

If $K$ were fixed as $n \rightarrow \infty$ then by standard asymptotic theory we would expect $\widehat{\theta} _ {K}$ to be asymptotically normal with variance $V _ {K}=a _ {K}^{\prime} 𝑸 _ {K}^{-1} \Omega _ {K} 𝑸 _ {K}^{-1} a _ {K}$ where $\Omega _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime} e^{2}\right]$.

**Note (addendum).** Mathematical completion: Requires $a : ℳ \to ℝ$ to be a real-valued linear functional defined on a vector space $ℳ$ of functions on $S$ containing both $m$ and the coordinate functions of $X _ {K} = (X _ {1K}, \dots, X _ {KK})^{\prime}$, so linearity $a(X _ {K}^{\prime}\beta) = \sum _ {j=1}^{K}\beta _ {j}a(X _ {jK}) = a _ {K}^{\prime}\beta$ holds for every $\beta \in ℝ^{K}$. Under nonsingular basis reparameterizations $Z _ {K} = 𝑨X _ {K}$, the functional vector transforms covariantly as $a _ {K}^{Z} = 𝑨a _ {K}$, leaving both $\widehat{\theta} = a _ {K}^{\prime}\widehat{\beta} _ {K}$ and $V _ {K} = a _ {K}^{\prime}𝑸 _ {K}^{-1}𝔼[X _ {K}X _ {K}^{\prime}\sigma^{2}(X)]𝑸 _ {K}^{-1}a _ {K}$ strictly invariant. When $\underline{\sigma}^{2} \le \sigma^{2}(X) \le \bar{\sigma}^{2}$ a.s. (`Assumption 20.2`), $V _ {K}$ is sandwiched via $\underline{\sigma}^{2}(a _ {K}^{\prime}𝑸 _ {K}^{-1}a _ {K}) \le V _ {K} \le \bar{\sigma}^{2}(a _ {K}^{\prime}𝑸 _ {K}^{-1}a _ {K})$, so $V _ {K} \gt 0$ if and only if $a _ {K} \ne 0$: bounded $L^{2}(P _ {X})$ functionals $a(g) = \int w(x)g(x)\thinspace dF(x)$ ($w \in L^{2}(P _ {X}) \setminus \lbrace0\rbrace$) satisfy $a _ {K}^{\prime}𝑸 _ {K}^{-1}a _ {K} = \Vert\mathop{\mathrm{proj}}\nolimits _ {\mathop{\mathrm{span}}\nolimits(X _ {K})}w\Vert _ {L^{2}(P _ {X})}^{2} \to \Vert w\Vert _ {L^{2}(P _ {X})}^{2} \lt \infty$ (yielding parametric $\sqrt{n}$-convergence of $\widehat{\theta}$), whereas unbounded functionals such as pointwise evaluation $a(g) = g(x)$ or derivatives $a(g) = g^{(r)}(x)$ satisfy $a _ {K}^{\prime}𝑸 _ {K}^{-1}a _ {K} \to \infty$ (yielding slower nonparametric rates $\sqrt{n/V _ {K}}$; Newey (1997, Theorem 2)).

**Note.** Defines a scalar linear functional $\theta = a(m)$ of $m$, its plug-in series estimator $\widehat{\theta} _ K = a(\widehat{m} _ K) = a _ K^{\prime} \widehat{\beta} _ K$ (with $a _ K \neq 0$), the heteroskedastic middle matrix $\Omega _ K = 𝔼[X _ K X _ K^{\prime} e^2]$, and the variance normalization $V _ K = a _ K^{\prime} 𝑸 _ K^{-1} \Omega _ K 𝑸 _ K^{-1} a _ K$. Section 20.13 Asymptotic Normality. Source passage: Ch_20/Ch_20.md, lines 525-525, 530-530; manuscript p. 721-722.

**Note (references).** (1) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

---

### Assumption 20.2

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition 20.1, Definition (20.9 normalized regressor length), Assumption 20.1

**Regime.** uniform conditional square integrability sup_x E[e^2 1{e^2 > B} &#124; X = x] -> 0 as B -> infinity; conditional variance bounded away from zero E[e^2 &#124; X] >= sigma_underline^2 > 0; approximation-length product zeta_K delta_K = o(1) as K -> infinity; inherited: Assumption 20.1

**Statement.**
**Assumption 20.2** In addition to Assumption 20.1

1. $\lim _ {B \rightarrow \infty} \sup _ {x} 𝔼\left[e^{2} \mathbb{1}\left\lbrace e^{2}\gt B\right\rbrace \mid X=x\right]=0$
2. $𝔼\left[e^{2} \mid X\right] \geq \underline{\sigma}^{2}\gt0$
3. $\zeta _ {K} \delta _ {K}=o(1)$ as $K \rightarrow \infty$

**Note (addendum).** Mathematical completion: Part 1 (conditional uniform integrability of $e^{2}$ uniformly in $x \in S$) directly implies uniform boundedness of the conditional variance $\sup _ {x \in S}\sigma^{2}(x) \le \bar{\sigma}^{2} \lt \infty$: pick $B _ {0} \in (0, \infty)$ such that $\sup _ {x \in S}𝔼[e^{2}\mathbb{1}\lbrace e^{2} \gt B _ {0}\rbrace \mid X = x] \le 1$; decomposing $e^{2} = e^{2}\mathbb{1}\lbrace e^{2} \le B _ {0}\rbrace + e^{2}\mathbb{1}\lbrace e^{2} \gt B _ {0}\rbrace$ gives $\sigma^{2}(x) = 𝔼[e^{2} \mid X = x] \le B _ {0} + 1 =: \bar{\sigma}^{2} \lt \infty$ for all $x \in S$. Conversely, Part 1 holds automatically whenever $e$ is independent of $X$ with $𝔼[e^{2}] \lt \infty$, or whenever a uniform conditional $(2 + \delta)$-moment bound $\sup _ {x \in S}𝔼[\vert e\vert^{2+\delta} \mid X = x] \le C \lt \infty$ (${\delta \gt 0}$) holds (Newey (1997, Assumption 3); it is implied, with $\delta = 2$, by the bounded conditional fourth moment of Li and Racine (2007, Assumption 15.5(i))), since Markov's inequality yields $𝔼[e^{2}\mathbb{1}\lbrace e^{2} \gt B\rbrace \mid X = x] \le B^{-\delta/2}𝔼[\vert e\vert^{2+\delta} \mid X = x] \le CB^{-\delta/2} \to 0$ as $B \to \infty$. Part 2 ($\inf _ {x \in S}\sigma^{2}(x) \ge \underline{\sigma}^{2} \gt 0$) prevents degenerate variance collapse along localized sequences $a _ {K}$: if $\sigma^{2}(x _ {0}) = 0$, then for $a(m) = m(x _ {0})$ a localized B-spline basis has $V _ {K}(x _ {0})/\zeta _ {K}(x _ {0})^{2} \to 0$, violating nondegeneracy in (20.47).

**Note.** Commentary notes that part 1 implies bounded conditional variance $𝔼[e^2 \mid X] \leq \bar{\sigma}^2 \lt \infty$, and part 3 holds on compact support with positive density when $m^{\prime\prime}(x)$ is uniformly continuous for polynomials or $m^{\prime}(x)$ is uniformly continuous for splines. Section 20.13 Asymptotic Normality. Source passage: Ch_20/Ch_20.md, lines 533-537; manuscript p. 722.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L93-L101)

---

[Previous part](part_02.md) · [Next part](part_04.md)
