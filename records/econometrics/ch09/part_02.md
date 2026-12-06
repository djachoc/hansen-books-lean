[Econometrics: records](../README.md) / [`ch09`](../ch09.md) / part 2 of 4

### Theorem 9.3

**Depends on:** Definition (9.10 homoskedastic Wald statistic), Definition (9.3 asymptotic size), Assumption 7.2, Assumption 7.3

**Regime.** i.i.d. regression under the null, finite fourth moments, positive definite regressor second moment, differentiable full-rank restriction and constant positive conditional error variance; inherited: Assumptions 7.2, 7.3

**Delivers.** Chi-square null limit with q degrees of freedom and asymptotic size α for the homoskedastic Wald test.

**Statement.**
**Theorem 9.3** Under Assumptions 7.2 and 7.3, $𝔼\left[e^{2} \mid X\right]=\sigma^{2}\gt0$, and $ℍ _ {0}: \theta=$ $\theta _ {0} \in ℝ^{q}$, then $W^{0} \xrightarrow[d]{ } \chi _ {q}^{2}$. For $c$ satisfying $\alpha=1-G _ {q}(c), ℙ\left[W^{0}\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$ so the test "Reject $ℍ _ {0}$ if $W^{0}\gt c$ " has asymptotic size $\alpha$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 9.3` and non-chi-square limit under heteroskedasticity): (1) *Why `Assumption 7.4` is automatic and complete proof*: Assume `Assumption 7.2`, `Assumption 7.3` (with $\beta \mapsto \frac{\partial}{\partial\beta}r(\beta)^{\prime}$ continuous near $\beta _ {0}$ and $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})) = q \le k$), $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$ (or more weakly $𝔼[XX^{\prime}e^{2}] = \sigma^{2}𝑸 _ {XX}$ with $\sigma^{2} = 𝔼[e^{2}] \gt 0$), and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0} \in ℝ^{q}$. By the Law of Iterated Expectations (`Theorem 2.1`), $\Omega = 𝔼[XX^{\prime}𝔼[e^{2} \mid X]] = \sigma^{2}𝑸 _ {XX} \gt 0$, so $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} = \sigma^{2}𝑸 _ {XX}^{-1} \gt 0$ (`Result (7.3 covariance simplification)`) and full rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ implies $𝑽 _ {\theta} = \sigma^{2}𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹 \gt 0$ (`Theorem A.4`), automatically verifying `Assumption 7.4`. Under $ℍ _ {0}$, `Theorem 7.9` gives $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} Z _ {\theta} \sim \mathrm{N}(𝟎, 𝑽 _ {\theta})$. Meanwhile, `Theorem 7.1` gives $\widehat{𝑸} _ {XX} \xrightarrow{p} 𝑸 _ {XX} \gt 0$, `Theorem 7.4` gives $s^{2} = \frac{n}{n - k}\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2} \gt 0$, and `Theorem 7.1` with `Theorem 6.6` gives $\widehat{𝑹} \xrightarrow{p} 𝑹$, whence $\widehat{𝑽} _ {\theta}^{0} = s^{2}\widehat{𝑹}^{\prime}\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹} \xrightarrow{p} \sigma^{2}𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹 = 𝑽 _ {\theta} \gt 0$ ($ℙ[\widehat{𝑽} _ {\theta}^{0} \gt 0] \to 1$). Applying Slutsky's theorem (`Theorem 6.7`) and item 5 of `Theorem 5.3` yields $W^{0} = \sqrt{n}(\widehat{\theta} - \theta _ {0})^{\prime}(\widehat{𝑽} _ {\theta}^{0})^{-1}\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} Z _ {\theta}^{\prime}𝑽 _ {\theta}^{-1}Z _ {\theta} \sim \chi _ {q}^{2}$ (`Theorem 7.14`), and continuity of $G _ {q}$ at $c = G _ {q}^{-1}(1 - \alpha)$ yields $ℙ[W^{0} \gt c \mid ℍ _ {0}] \to 1 - G _ {q}(c) = \alpha$. (2) *Failure under heteroskedasticity*: When $\Omega \neq \sigma^{2}𝑸 _ {XX}$ ($\sigma^{2} := 𝔼[e^{2}] \gt 0$), $\widehat{𝑽} _ {\theta}^{0} \xrightarrow{p} 𝑽 _ {\theta}^{0} := \sigma^{2}𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹 \gt 0$ whereas $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(𝟎, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$, so spectral diagonalization of $(𝑽 _ {\theta}^{0})^{-1/2}(𝑹^{\prime}𝑽 _ {\beta}𝑹)(𝑽 _ {\theta}^{0})^{-1/2}$ shows $W^{0} \xrightarrow{d} \sum _ {j=1}^{q}\mu _ {j}Z _ {j}^{2}$ ($Z _ {1}, \dots, Z _ {q} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $\mu _ {j} \ge 0$), which equals $\chi _ {q}^{2}$ if and only if $\mu _ {1} = \dots = \mu _ {q} = 1$, i.e. $𝑹^{\prime}𝑽 _ {\beta}𝑹 = \sigma^{2}𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹$ (for $q = 1$ with $\mu _ {1} \gt 1$, $\lim _ {n \to \infty}ℙ[W^{0} \gt c] = 2(1 - \Phi(\sqrt{c/\mu _ {1}})) \gt \alpha$ can approach ${1}$).

**Note.** Section 9.9 defines G_q as the distribution function of a chi-square variable with q degrees of freedom. Section 9.10 Homoskedastic Wald Tests. Source passage: Ch_09/Ch_09.md, lines 322-322; manuscript p. 232.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L847-L877)

---

### Definition (9.11 criterion-based statistic)

**Depends on:** Definition 9.1, Definition 9.2

**Statement.**
Criterion-based testing applies when we have a criterion function, say $J(\beta)$ with $\beta \in B$, which is minimized for estimation, and the goal is to test $ℍ _ {0}: \beta \in B _ {0}$ versus $ℍ _ {1}: \beta \notin B _ {0}$ where $B _ {0} \subset \beta$. Minimizing the criterion function over $B$ and $B _ {0}$ we obtain the unrestricted and restricted estimators

$$
    \begin{aligned}
    & \widehat{\beta}=\underset{\beta \in B}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) \cr
    & \widetilde{\beta}=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
    \end{aligned}
$$

The **criterion-based statistic** for $ℍ _ {0}$ versus $ℍ _ {1}$ is proportional to

$$
    J=\min _ {\beta \in B _ {0}} J(\beta)-\min _ {\beta \in B} J(\beta)=J(\widetilde{\beta})-J(\widehat{\beta}) .
$$

The criterion-based statistic $J$ is sometimes called a **distance** statistic, a **minimum-distance** statistic, or a **likelihood-ratio-like** statistic.

Since $B _ {0}$ is a subset of $B, J(\widetilde{\beta}) \geq J(\widehat{\beta})$ and thus $J \geq 0$. The statistic $J$ measures the cost on the criterion of imposing the null restriction $\beta \in B _ {0}$.

**Note (printed slip).** The text writes “where B₀ ⊂ β”; read B₀ ⊂ B, the null set being a subset of the parameter space B, as in “Since B₀ is a subset of B” a few lines later.

**Note (addendum).** Mathematical completion: Even when $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in B} J(\beta)$ or $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in B _ {0}} J(\beta)$ is non-unique or unattained, the criterion-based discrepancy $J := \inf _ {\beta \in B _ {0}} J(\beta) - \inf _ {\beta \in B} J(\beta) \in [0, \infty]$ is uniquely defined whenever $\emptyset \neq B _ {0} \subseteq B$ and $\inf _ {\beta \in B} J(\beta) \in ℝ$; attainment by measurable minimizers $\widehat{\beta} \in B$ and $\widetilde{\beta} \in B _ {0}$ is guaranteed via Weierstrass's theorem and measurable selection (Jennrich (1969, Lemma 2)) when $B _ {0} \subseteq B \subseteq ℝ^{k}$ are nonempty closed sets and $\beta \mapsto J(\beta)$ is continuous and coercive ($J(\beta) \to +\infty$ as $\Vert\beta\Vert \to \infty$).

**Note.** Section 9.11 Criterion-Based Tests. Source passage: Ch_09/Ch_09.md, lines 328-345; manuscript p. 232.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)

---

### Definition (9.12 minimum distance statistic)

**Depends on:** Definition (9.11 criterion-based statistic), Definition (8.5 minimum distance estimator), Definition (8.8 efficient minimum distance estimator)

**Statement.**
The minimum distance test is based on the minimum distance criterion (8.19)

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) \qquad (9.8)
$$

with $\widehat{\beta}$ the unrestricted least squares estimator. The restricted estimator $\widetilde{\beta} _ {\text {md }}$ minimizes (9.8) subject to $\beta \in B _ {0}$. Observing that $J(\widehat{\beta})=0$, the minimum distance statistic simplifies to

$$
    J=J\left(\widetilde{\beta} _ {\mathrm{md}}\right)=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{md}}\right)^{\prime} \widehat{𝑾}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{md}}\right) . \qquad (9.9)
$$

The efficient minimum distance estimator $\widetilde{\beta} _ {\text {emd }}$ is obtained by setting $\widehat{𝑾}=\widehat{𝑽} _ {\beta}^{-1}$ in (9.8) and (9.9). The efficient minimum distance statistic for $ℍ _ {0}: \beta \in B _ {0}$ is therefore

$$
    J^{\ast}=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑽} _ {\beta}^{-1}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right) . \qquad (9.10)
$$

**Referenced equations:**

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) . \qquad (8.19)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (9.9) requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (for $\widehat{\beta}$), a symmetric positive definite weight $\widehat{𝑾} \gt 0$, and a nonempty closed null set $B _ {0} \subseteq ℝ^{k}$: then $J(\beta) \ge n\lambda _ {\min}(\widehat{𝑾})\Vert\beta - \widehat{\beta}\Vert^{2} \to +\infty$ as $\Vert\beta\Vert \to \infty$, so $\min _ {\beta \in B _ {0}} J(\beta)$ is attained by at least one $\widetilde{\beta} _ {\mathrm{md}} \in B _ {0}$ (unique when $B _ {0}$ is convex, and even if non-unique for nonlinear $B _ {0}$, the minimized value $J = \min _ {\beta \in B _ {0}} J(\beta)$ is uniquely defined). Crucially, forming $J^{\ast}$ in (9.10) requires the **full $k \times k$ covariance estimate** $\widehat{𝑽} _ {\beta}$ to be symmetric positive definite ($\widehat{𝑽} _ {\beta} \gt 0$), a strictly stronger finite-sample condition than the $q \times q$ invertibility $\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \gt 0$ needed by $W$ in (9.6).

**Note.** Section 9.12 Minimum Distance Tests. Source passage: Ch_09/Ch_09.md, lines 349-365; manuscript p. 232.

---

### Result (9.12 linear minimum distance and Wald equality)

**Depends on:** Definition (9.12 minimum distance statistic), Definition (9.9 Wald statistic)

**Regime.** deterministic algebra for linear equality restrictions using the efficient weight and the inverses in the printed formulas

**Delivers.** Exact equality of the efficient minimum distance and Wald statistics for linear restrictions.

**Statement.**
Thus for linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}$, the efficient minimum distance statistic $J^{\ast}$ is identical to the Wald statistic (9.6). For nonlinear hypotheses, however, the Wald and minimum distance statistics are different.

**Referenced equations:**

$$
    W=W\left(\theta _ {0}\right)=\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) \qquad (9.6)
$$

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

$$
    J^{\ast}=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑽} _ {\beta}^{-1}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right) . \qquad (9.10)
$$

**Proof.**
Consider the class of linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}$. In this case we know from (8.25) that the efficient minimum distance estimator $\widetilde{\beta} _ {\text {emd }}$ subject to the constraint $𝑹^{\prime} \beta=\theta _ {0}$ is

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)
$$

and thus

$$
    \widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}=\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) .
$$

Substituting into (9.10) we find

$$
    \begin{aligned}
    J^{\ast} & =n\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑽} _ {\boldsymbol{\beta}}^{-1} \widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) \cr
    & =n\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) \cr
    & =W,
    \end{aligned}
$$

which is the Wald statistic (9.6).

**Note (addendum).** Mathematical completion: Exact finite-sample equality $J^{\ast} = W$ for $ℍ _ {0} : 𝑹^{\prime}\beta = \theta _ {0}$ requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and symmetric positive definite $\widehat{𝑽} _ {\beta} \gt 0$ (which implies $𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹 \gt 0$ by `Theorem A.4`, with $\widehat{𝑽} _ {\widehat{\theta}} = n^{-1}𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹$ matching (9.6)). For nonlinear $r(\beta) = \theta _ {0}$, $J^{\ast}$ and $W$ differ in finite samples: for $k = q = 1$, $n = 1$, $\widehat{V} _ {\beta} = 1$, and $r(\beta) = \beta^{2}$ with $\theta _ {0} = 1$ ($B _ {0} = \lbrace-1, 1\rbrace$), at $\widehat{\beta} = 2$ we have $\widetilde{\beta} _ {\mathrm{emd}} = 1$ and $J^{\ast} = (2 - 1)^{2} = 1$, whereas $\widehat{R} = 2\widehat{\beta} = 4$ gives $W = (2^{2} - 1)^{2}/4^{2} = 9/16 \neq 1$ (and at $\widehat{\beta} = 0$, $J^{\ast} = 1$ remains well-defined whereas $\widehat{R} = 0$ leaves $W$ undefined).

**Note.** The preceding calculation substitutes the linear efficient minimum distance estimator into (9.10) and identifies (9.6). Section 9.12 Minimum Distance Tests. Source passage: Ch_09/Ch_09.md, lines 391-391; proof lines 367-389; manuscript p. 233.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L889-L974). Also: [`result_9_12_linear_minimum_distance_wald_stat`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L976-L1011)

---

### Theorem 9.4

**Depends on:** Definition (9.12 minimum distance statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4, Theorem 8.10

**Regime.** i.i.d. regression, finite fourth moments, positive definite regressor second moment, differentiable full-rank restriction and positive definite contrast covariance under the null; inherited: Assumptions 7.2, 7.3, 7.4

**Delivers.** Chi-square null limit with q degrees of freedom for the efficient minimum distance statistic.

**Statement.**
**Theorem 9.4** Under Assumptions 7.2, 7.3, 7.4, and $ℍ _ {0}: \theta=\theta _ {0} \in ℝ^{q}, J^{\ast} \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Referenced equations:**

$$
    \widetilde{\beta}-\beta=\left(𝑰 _ {k}-\widehat{𝑾}^{-1} \widehat{𝑹}\left(𝑹 _ {n}^{\ast \prime} \widehat{𝑾}^{-1} \widehat{𝑹}\right)^{-1} 𝑹 _ {n}^{\ast \prime}\right)(\widehat{\beta}-\beta) . \qquad (8.54)
$$

**Proof.**
We now demonstrate Theorem 9.4. The conditions of Theorem 8.10 hold, because $ℍ _ {0}$ implies Assumption 8.1. From (8.54) with $\widehat{𝑾}=\widehat{𝑽} _ {\beta}$, we see that

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right) & =\widehat{𝑽} _ {\beta} \widehat{𝑹}\left(𝑹 _ {n}^{\ast \prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} 𝑹 _ {n}^{\ast \prime} \sqrt{n}(\widehat{\beta}-\beta) \cr
    & \underset{d}{\longrightarrow} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \mathrm{N}\left(0, 𝑽 _ {\beta}\right)=𝑽 _ {\beta} 𝑹 Z
    \end{aligned}
$$

where $Z \sim \mathrm{\nobreakspace N}\left(0,\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1}\right)$. Thus

$$
    J^{\ast}=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑽} _ {\beta}^{-1}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right) \underset{d}{\longrightarrow} Z^{\prime} 𝑹^{\prime} 𝑽 _ {\beta} 𝑽 _ {\beta}^{-1} 𝑽 _ {\beta} 𝑹 Z=Z^{\prime}\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right) Z=\chi _ {q}^{2}
$$

as claimed.

**Note (printed slip).** The demonstration says the conditions of Theorem 8.10 hold “because ℍ₀ implies Assumption 8.1”; Theorem 8.10 is stated under Assumptions 7.2, 8.2 and 8.3, and for the nonlinear null used here the relevant condition is Assumption 8.3 (Assumption 8.1 is the linear restriction R′β = c).

**Note (printed slip).** The demonstration says “From (8.54) with Ŵ = V̂β”; read Ŵ = V̂β⁻¹, the efficient weight used to define (9.10), which is what turns (8.54) into the displayed expression.

**Note (addendum).** Mathematical completion (omitted full-rank condition $𝑽 _ {\beta} \gt 0$, self-contained consistency proof, and asymptotic equivalence $J^{\ast} = W + o _ {p}(1){}$): (1) *Strengthened nonsingularity* $𝑽 _ {\beta} \gt 0$ (${\Omega \gt 0}$): `Assumption 7.4` ($𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$) only guarantees nonsingularity of the $q \times q$ contrast covariance, whereas defining $J^{\ast}$ in (9.10) and applying `Theorem 8.10` with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1} \xrightarrow{p} 𝑽 _ {\beta}^{-1} \gt 0$ (`Assumption 8.2`) require **full $k \times k$ positive definiteness $𝑽 _ {\beta} \gt 0$** (equivalently $\Omega = 𝔼[XX^{\prime}e^{2}] \gt 0$), $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $r$ continuous on $ℝ^{k}$ and $C^{1}$ on a neighborhood $U$ of $\beta _ {0}$ (`Assumption 8.3` applied to $r(\beta) - \theta _ {0}$). Counterexample when `Assumption 7.2`–`Assumption 7.4` hold but $𝑽 _ {\beta}$ is singular: let $X _ {i} \in \lbrace(1, 0)^{\prime}, (0, 1)^{\prime}\rbrace$ with probability ${1}/2$ each ($𝑸 _ {XX} = \frac{1}{2}𝑰 _ {2} \gt 0$), $e _ {i} = \mathbb{1}\lbrace X _ {i} = (1, 0)^{\prime}\rbrace\varepsilon _ {i}$ with $\varepsilon _ {i} \sim \mathrm{N}(0, 1)$ independent of $X _ {i}$, and $\theta = \beta _ {1}$ ($𝑹 = (1, 0)^{\prime}$); then $V _ {\theta} = 2 \gt 0$ satisfies `Assumption 7.4`, yet $\widehat{e} _ {i} = 0$ identically whenever $X _ {i} = (0, 1)^{\prime}$, so $\widehat{𝑽} _ {\beta} = \mathop{\mathrm{diag}}\nolimits(\widehat{v} _ {11}, 0)$ is singular in every sample and $J^{\ast}$ in (9.10) is undefined. (2) *Self-contained proof of consistency and* $\chi _ {q}^{2}$ *limit*: Set $\lambda _ {0} := \lambda _ {\min}(𝑽 _ {\beta}^{-1}) \gt 0$ and $\Lambda _ {0} := \lambda _ {\max}(𝑽 _ {\beta}^{-1}) \lt \infty$. On the event $E _ {n} := \lbrace\frac{1}{2}\lambda _ {0}𝑰 _ {k} \le \widehat{𝑽} _ {\beta}^{-1} \le 2\Lambda _ {0}𝑰 _ {k}\rbrace$ ($ℙ[E _ {n}] \to 1$), feasibility of $\beta _ {0} \in B _ {0}$ ($r(\beta _ {0}) = \theta _ {0}$) gives $\frac{n}{2}\lambda _ {0}\Vert\widetilde{\beta} _ {\mathrm{emd}} - \widehat{\beta}\Vert^{2} \le J(\widetilde{\beta} _ {\mathrm{emd}}) \le J(\beta _ {0}) \le 2n\Lambda _ {0}\Vert\widehat{\beta} - \beta _ {0}\Vert^{2}$; since $\Vert\widehat{\beta} - \beta _ {0}\Vert = O _ {p}(n^{-1/2})$ (`Theorem 7.3`), $\Vert\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0}\Vert \le (1 + 2\sqrt{\Lambda _ {0}/\lambda _ {0}})\Vert\widehat{\beta} - \beta _ {0}\Vert = O _ {p}(n^{-1/2}) \xrightarrow{p} 0$, supplying the consistency assumed in `Theorem 8.10`. On $\lbrace\widetilde{\beta} _ {\mathrm{emd}} \in U,\thinspace \widehat{𝑽} _ {\beta} \gt 0\rbrace$ (probability ${1} - o(1){}$), Lagrange's theorem (Magnus and Neudecker (2019, Theorem 7.10)) and row-wise MVT $0 = r(\widetilde{\beta} _ {\mathrm{emd}}) - \theta _ {0} = 𝑹 _ {n}^{\ast\prime}(\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0})$ yield (8.54) with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1}$ and $\widehat{𝑹} _ {\mathrm{md}} := \frac{\partial}{\partial\beta}r(\widetilde{\beta} _ {\mathrm{emd}})^{\prime} \xrightarrow{p} 𝑹$ ($𝑹 _ {n}^{\ast} \xrightarrow{p} 𝑹$), so $\sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{emd}}) = \widehat{𝑽} _ {\beta}\widehat{𝑹} _ {\mathrm{md}}(𝑹 _ {n}^{\ast\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} _ {\mathrm{md}})^{-1}𝑹 _ {n}^{\ast\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) + o _ {p}(1)$. Substituting into (9.10) and applying `Theorem 6.7` and item 5 of `Theorem 5.3` gives $J^{\ast} = [𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0})]^{\prime}(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}[𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0})] + o _ {p}(1) = W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$ (Newey and McFadden (1994, Theorem 9.2)).

**Note.** The derivation follows the paragraph on implementing the test and ends with “as claimed.” Section 9.12 Minimum Distance Tests. Source passage: Ch_09/Ch_09.md, lines 395-395; proof lines 399-414; manuscript p. 233.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2036-L2065)

---

### Definition (9.13 homoskedastic minimum distance statistic)

**Depends on:** Definition (9.12 minimum distance statistic)

**Statement.**
If we set $\widehat{𝑾}=\widehat{𝑸} _ {X X} / s^{2}$ in (9.8) we obtain the criterion (8.20)

$$
    J^{0}(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑸} _ {X X}(\widehat{\beta}-\beta) / s^{2} .
$$

A minimum distance statistic for $ℍ _ {0}: \beta \in B _ {0}$ is

$$
    J^{0}=\min _ {\beta \in B _ {0}} J^{0}(\beta) .
$$

Equation (8.21) showed that $\mathop{\mathrm{SSE}}\nolimits(\beta)=n \widehat{\sigma}^{2}+s^{2} J^{0}(\beta)$. So the minimizers of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $J^{0}(\beta)$ are identical. Thus the constrained minimizer of $J^{0}(\beta)$ is constrained least squares

$$
    \widetilde{\beta} _ {\text {cls }}=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} J^{0}(\beta)=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (9.11)
$$

and therefore

$$
    J _ {n}^{0}=J _ {n}^{0}\left(\widetilde{\beta} _ {\mathrm{cls}}\right)=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{cls}}\right)^{\prime} \widehat{𝑸} _ {X X}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{cls}}\right) / s^{2} .
$$

**Referenced equations:**

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) \qquad (9.8)
$$

$$
    J^{0}(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑸} _ {X X}(\widehat{\beta}-\beta) . \qquad (8.20)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{SSE}}\nolimits(\beta) & =\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n}\left(X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) \cr
    & =n \widehat{\sigma}^{2}+J^{0}(\beta) \qquad (8.21)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Note the rescaling convention relative to Chapter 8: in (8.20)–(8.21), $J _ {\mathrm{Ch8}}^{0}(\beta) = n(\widehat{\beta} - \beta)^{\prime}\widehat{𝑸} _ {XX}(\widehat{\beta} - \beta)$ is unscaled by $s^{2}$ so $\mathop{\mathrm{SSE}}\nolimits(\beta) = n\widehat{\sigma}^{2} + J _ {\mathrm{Ch8}}^{0}(\beta)$, whereas Section 9.13 divides by $s^{2} \gt 0$ ($n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$) to define $J^{0}(\beta) = J _ {\mathrm{Ch8}}^{0}(\beta)/s^{2}$, yielding $\mathop{\mathrm{SSE}}\nolimits(\beta) = n\widehat{\sigma}^{2} + s^{2}J^{0}(\beta)$ and $J _ {n}^{0} = [\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})]/s^{2} \ge 0$ whenever $B _ {0} \subseteq ℝ^{k}$ is nonempty and closed.

**Note.** Section 9.13 Minimum Distance Tests Under Homoskedasticity. Source passage: Ch_09/Ch_09.md, lines 418-440; manuscript p. 233-234.

---

### Result (9.13 linear homoskedastic test equality)

**Depends on:** Definition (9.13 homoskedastic minimum distance statistic), Definition (9.10 homoskedastic Wald statistic)

**Regime.** deterministic algebra for linear equality restrictions, the homoskedastic covariance formula and the inverses displayed in the calculation

**Delivers.** Exact equality of the homoskedastic minimum distance and Wald statistics for linear restrictions.

**Statement.**
This is the homoskedastic Wald statistic (9.7). Thus for testing linear hypotheses, homoskedastic minimum distance and Wald statistics agree.

**Referenced equations:**

$$
    W^{0}=\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) / s^{2} . \qquad (9.7)
$$

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.9)
$$

**Proof.**
In the special case of linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}$, the constrained least squares estimator subject to $𝑹^{\prime} \beta=\theta _ {0}$ has the solution (8.9)

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta}-\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)
$$

and solving we find

$$
    J^{0}=n\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) / s^{2}=W^{0} .
$$

**Note (addendum).** Mathematical completion: Requires $n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and $s^{2} \gt 0$: substituting $\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}} = \widehat{𝑸} _ {XX}^{-1}𝑹(𝑹^{\prime}\widehat{𝑸} _ {XX}^{-1}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} - \theta _ {0})$ from (8.9) into $J^{0} = n(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}\widehat{𝑸} _ {XX}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}})/s^{2}$ and using $\widehat{𝑸} _ {XX} = n^{-1}𝑿^{\prime}𝑿$ gives $n(𝑹^{\prime}\widehat{𝑸} _ {XX}^{-1}𝑹)^{-1} = (𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹)^{-1}$, matching (9.7) $W^{0}$ identically.

**Note.** The preceding calculation uses the explicit constrained least squares solution. Section 9.13 Minimum Distance Tests Under Homoskedasticity. Source passage: Ch_09/Ch_09.md, lines 454-454; proof lines 442-452; manuscript p. 234.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2069-L2137). Also: [`result_9_13_linear_homoskedastic_test_equality_stat`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2139-L2169)

---

### Theorem 9.5

**Depends on:** Definition (9.13 homoskedastic minimum distance statistic), Assumption 7.2, Assumption 7.3

**Regime.** i.i.d. regression under the null, finite fourth moments, positive definite regressor second moment, differentiable full-rank restriction and constant positive conditional error variance; inherited: Assumptions 7.2, 7.3

**Delivers.** Chi-square null limit with q degrees of freedom for the homoskedastic minimum distance statistic.

**Statement.**
**Theorem 9.5** Under Assumptions 7.2 and 7.3, $𝔼\left[e^{2} \mid X\right]=\sigma^{2}\gt0$, and $ℍ _ {0}: \theta=$ $\theta _ {0} \in ℝ^{q}$, then $J^{0} \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 9.5` and asymptotic equivalence $J^{0} = W^{0} + o _ {p}(1){}$): Assume `Assumption 7.2`, `Assumption 7.3` with $r$ continuous on $ℝ^{k}$ and $C^{1}$ on an open neighborhood $U$ of $\beta _ {0}$ ($\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})) = q \le k$), $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$ (or $𝔼[XX^{\prime}e^{2}] = \sigma^{2}𝑸 _ {XX}$ with $\sigma^{2} = 𝔼[e^{2}] \gt 0$), and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0} \in ℝ^{q}$. By `Theorem 7.1` and `Theorem 7.4`, $\widehat{𝑸} _ {XX} \xrightarrow{p} 𝑸 _ {XX} \gt 0$ and $s^{2} \xrightarrow{p} \sigma^{2} \gt 0$, so $\widehat{𝑾} _ {0} := \widehat{𝑸} _ {XX}/s^{2} \xrightarrow{p} 𝑾 _ {0} := 𝑸 _ {XX}/\sigma^{2} = 𝑽 _ {\beta}^{-1} \gt 0$ (`Result (7.3 covariance simplification)`), verifying `Assumption 8.2`. Because $\widetilde{\beta} _ {\mathrm{cls}}$ minimizes $J^{0}(\beta) = n(\widehat{\beta} - \beta)^{\prime}\widehat{𝑾} _ {0}(\widehat{\beta} - \beta)$ over the closed set $B _ {0} = \lbrace b \in ℝ^{k} : r(b) = \theta _ {0}\rbrace$ containing $\beta _ {0}$, the eigenvalue sandwich $J^{0}(\widetilde{\beta} _ {\mathrm{cls}}) \le J^{0}(\beta _ {0})$ on $\lbrace\frac{1}{2}\lambda _ {\min}(𝑾 _ {0})𝑰 _ {k} \le \widehat{𝑾} _ {0} \le 2\lambda _ {\max}(𝑾 _ {0})𝑰 _ {k}\rbrace$ implies $\Vert\widetilde{\beta} _ {\mathrm{cls}} - \beta _ {0}\Vert = O _ {p}(n^{-1/2}) \xrightarrow{p} 0$. Applying (8.54) from `Theorem 8.10` with $\widehat{𝑾} = \widehat{𝑾} _ {0}$ and $\widehat{𝑹} _ {\mathrm{cls}} := \frac{\partial}{\partial\beta}r(\widetilde{\beta} _ {\mathrm{cls}})^{\prime} \xrightarrow{p} 𝑹$ yields $\sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}}) = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑹} _ {\mathrm{cls}}(𝑹 _ {n}^{\ast\prime}\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹} _ {\mathrm{cls}})^{-1}𝑹 _ {n}^{\ast\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) = 𝑸 _ {XX}^{-1}𝑹(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1}𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) + o _ {p}(1)$. Substituting into $J^{0} = \sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}(\widehat{𝑸} _ {XX}/s^{2})\sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}})$ and applying `Theorem 7.3`, `Theorem 6.7`, and item 5 of `Theorem 5.3` yields $J^{0} = \sigma^{-2}[𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0})]^{\prime}(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1}[𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0})] + o _ {p}(1) = W^{0} + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$ (Newey and McFadden (1994, Theorem 9.2)). Under heteroskedasticity ($\Omega \neq \sigma^{2}𝑸 _ {XX}$), $J^{0} = W^{0} + o _ {p}(1) \xrightarrow{d} \sum _ {j=1}^{q}\mu _ {j}Z _ {j}^{2}$ fails to be $\chi _ {q}^{2}$ (`Theorem 9.3`).

**Note.** Section 9.13 Minimum Distance Tests Under Homoskedasticity. Source passage: Ch_09/Ch_09.md, lines 458-458; manuscript p. 234.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2173-L2276)

---

### Definition (9.14 F statistic)

**Depends on:** Definition (9.13 homoskedastic minimum distance statistic)

**Statement.**
In Section 5.13 we introduced the $F$ test for exclusion restrictions in the normal regression model. In this section we generalize this test to a broader set of restrictions. Let $B _ {0} \subset ℝ^{k}$ be a constrained parameter space which imposes $q$ restrictions on $\beta$.

Let $\widehat{\beta} _ {\text {ols }}$ be the unrestricted least squares estimator and let $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\text {ols }}\right)^{2}$ be the associated estimator of $\sigma^{2}$. Let $\widetilde{\beta} _ {\text {cls }}$ be the CLS estimator (9.11) satisfying $\widetilde{\beta} _ {\text {cls }} \in B _ {0}$ and let $\widetilde{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {\text {cls }}\right)^{2}$ be the associated estimator of $\sigma^{2}$. The $F$ statistic for testing $ℍ _ {0}: \beta \in B _ {0}$ is

$$
    F=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (9.12)
$$

We can alternatively write

$$
    F=\frac{\mathop{\mathrm{SSE}}\nolimits\left(\widetilde{\beta} _ {\mathrm{cls}}\right)-\mathop{\mathrm{SSE}}\nolimits\left(\widehat{\beta} _ {\mathrm{ols}}\right)}{q s^{2}} \qquad (9.13)
$$

where $\mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}$ is the sum-of-squared errors.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\text {cls }}=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} J^{0}(\beta)=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (9.11)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (9.12)–(9.13) requires $n \gt k$, $q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, nonempty closed $B _ {0} \subseteq ℝ^{k}$, and $\widehat{\sigma}^{2} \gt 0$ ($s^{2} = \frac{n}{n - k}\widehat{\sigma}^{2} \gt 0$). Multiplying numerator and denominator of (9.12) by $n$ gives $F = \frac{n(\widetilde{\sigma}^{2} - \widehat{\sigma}^{2})/q}{n\widehat{\sigma}^{2}/(n - k)} = \frac{\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}})}{qs^{2}} = \frac{J^{0}}{q} \ge 0$ identically for *any* (linear or nonlinear) constraint set $B _ {0}$. (Precision note on the Section 9.14 prose rule of thumb stating that the $5{\char"25}$ critical value for $F$ is less than ${2}$ for $q \ge 7$: in fact $\chi _ {7}^{2}(0.95)/7 \approx 14.0671/7 \approx 2.0096 \gt 2$ and $F _ {7,n-k}(0.95) \gt 2.0096$ for all finite $n - k$, whereas $\chi _ {q}^{2}(0.95)/q \lt 2$ holds strictly for $q \ge 8$, starting at $\chi _ {8}^{2}(0.95)/8 \approx 1.9384$.)

**Note.** Section 9.14 F Tests. Source passage: Ch_09/Ch_09.md, lines 462-476; manuscript p. 234.

---

[Previous part](part_01.md) · [Next part](part_03.md)
