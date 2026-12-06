[Econometrics: records](../README.md) / [`ch07`](../ch07.md) / part 5 of 5

### Definition (7.15 conventional forecast interval)

**Depends on:** Definition (7.15 point forecast and forecast error)

**Statement.**
Under homoskedasticity, $𝔼\left[e _ {n+1}^{2} \mid X _ {n+1}\right]=\sigma^{2}$.
In this case a simple estimator of (7.36) is $\widehat{\sigma}^{2}+x^{\prime} 𝑽 _ {\widehat{\beta}} x$ so a standard error for the forecast is $\widehat{s}(x)=\sqrt{\widehat{\sigma}^{2}+x^{\prime} 𝑽 _ {\widehat{\beta}} x}$. Notice that this is different from the standard error for the conditional expectation.

The conventional $95 {\char"25}$ forecast interval for $Y _ {n+1}$ uses a normal approximation and equals $\left[x^{\prime} \widehat{\beta} \pm 2 \widehat{s}(x)\right]$.
It is difficult, however, to fully justify this choice. It would be correct if we have a normal approximation to the ratio

$$
    \frac{e _ {n+1}-x^{\prime}(\widehat{\beta}-\beta)}{\widehat{s}(x)} .
$$

The difficulty is that the equation error $e _ {n+1}$ is generally non-normal and asymptotic theory cannot be applied to a single observation. The only special exception is the case where $e _ {n+1}$ has the exact distribution $\mathrm{N}\left(0, \sigma^{2}\right)$ which is generally invalid.

An accurate forecast interval would use the conditional distribution of $e _ {n+1}$ given $X _ {n+1}=x$, which is more challenging to estimate. Due to this difficulty many applied forecasters use the simple approximate interval $\left[x^{\prime} \widehat{\beta} \pm 2 \widehat{s}(x)\right]$ despite the lack of a convincing justification.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[\widehat{e} _ {n+1}^{2} \mid X _ {n+1}=x\right] & =𝔼\left[e _ {n+1}^{2}-2 x^{\prime}(\widehat{\beta}-\beta) e _ {n+1}+x^{\prime}(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} x \mid X _ {n+1}=x\right] \cr
    & =𝔼\left[e _ {n+1}^{2} \mid X _ {n+1}=x\right]+x^{\prime} 𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime}\right] x \cr
    & =\sigma^{2}(x)+x^{\prime} 𝑽 _ {\widehat{\beta}} x . \qquad (7.36)
    \end{aligned}
$$

**Note (printed slip).** The estimator of (7.36) is printed as σ̂² + x′V_β̂ x and the forecast standard error as ŝ(x) = √(σ̂² + x′V_β̂ x), with V_β̂ unhatted. V_β̂ is the unknown variance of β̂. A computable standard error uses its estimator: read σ̂² + x′V̂\_β̂ x and ŝ(x) = √(σ̂² + x′V̂\_β̂ x).

**Note (addendum).** Mathematical completion: Under i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n+1}$ satisfying `Assumption 7.2`, $𝔼[e \mid X] = 0$, and $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$, we have $x'(\widehat{\beta} - \beta) = O _ {p}(n^{-1/2}) \xrightarrow{p} 0$ (`Theorem 7.3`), $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$ (`Theorem 7.4`), and $x'\widehat{𝑽} _ {\widehat{\beta}}x = n^{-1}x'\widehat{𝑽} _ {\beta}x \xrightarrow{p} 0$ (`Theorem 7.6`), so the feasible forecast standard error $\widehat{s}(x) = \sqrt{\widehat{\sigma}^{2} + x'\widehat{𝑽} _ {\widehat{\beta}}x}$ satisfies $\widehat{s}(x) \xrightarrow{p} \sigma \gt 0$. Consequently, conditional on $X _ {n+1} = x$, Slutsky's theorem yields $(e _ {n+1} - x'(\widehat{\beta} - \beta))/\widehat{s}(x) \xrightarrow{d} e _ {n+1}/\sigma$, whose conditional coverage limit $ℙ[\vert e _ {n+1}\vert \le c\sigma \mid X _ {n+1} = x]$ equals $2\Phi(c) - 1$ for all $c \gt 0$ if and only if $e _ {n+1} \mid X _ {n+1} = x \sim \mathrm{N}(0, \sigma^{2})$ (for non-normal errors, valid asymptotic $1 - \alpha$ forecast intervals instead require estimating the conditional quantiles of $e _ {n+1} \mid X _ {n+1} = x$ or conformal prediction).

**Note.** Section 7.15 Forecast Intervals. Source passage: Ch_07/Ch_07.md, lines 1083-1095; manuscript p. 184.

---

### Definition (7.16 Wald statistic)

**Depends on:** Definition (7.10 estimated variance of a transformation), Definition (7.12 t-statistic)

**Statement.**
Let $\theta=r(\beta): ℝ^{k} \rightarrow ℝ^{q}$ be any parameter vector of interest, $\widehat{\theta}$ its estimator, and $\widehat{𝑽} _ {\widehat{\theta}}$ its covariance matrix estimator. Consider the quadratic form

$$
    W(\theta)=(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta}-\theta)=n(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta}-\theta) . \qquad (7.37)
$$

where $\widehat{𝑽} _ {\theta}=n \widehat{𝑽} _ {\widehat{\theta}}$. When $q=1$, then $W(\theta)=T(\theta)^{2}$ is the square of the t-ratio. When $q\gt1, W(\theta)$ is typically called a **Wald statistic** as it was proposed by Wald (1943). We are interested in its sampling distribution.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $W(\theta)$ in (7.37) requires $1 \le q \le k$ and nonsingularity of the $q \times q$ symmetric matrix $\widehat{𝑽} _ {\theta} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}\widehat{𝑹}$ (which holds w.p.a. 1 under `Assumptions 7.2`, `7.3`, and `7.4`, with `Matrix.inv` $= 0$ off $\lbrace\det\widehat{𝑽} _ {\theta} \gt 0\rbrace$ ensuring global Borel measurability and $W(\theta) \ge 0$). Note that $W(\theta)$ is algebraically invariant under invertible affine reparameterizations $\widetilde{r}(\beta) = 𝒂 + 𝑩r(\beta)$ ($𝑩 \in \mathrm{GL} _ {q}(ℝ){}$), whereas for nonlinear diffeomorphisms $g \circ r$ it is not finite-sample invariant (Gregory and Veall (1985)), though $W _ {g \circ r}(g(\theta)) - W _ {r}(\theta) = o _ {p}(1)$ at the true $\theta$.

**Note.** Section 7.16 Wald Statistic. Source passage: Ch_07/Ch_07.md, lines 1099-1105; manuscript p. 184.

**Note (references).** (1) Gregory, Allan W. and Michael R. Veall (1985): “On formulating Wald tests of nonlinear restrictions,” *Econometrica*, 53, 1465-1468. · [DOI 10.2307/1913221](https://doi.org/10.2307/1913221) (2) Wald, Abraham. (1943): “Tests of statistical hypotheses concerning several parameters when the number of observations is large,” *Transactions of the American Mathematical Society*, 54, 426-482. · [DOI 10.1090/s0002-9947-1943-0012401-3](https://doi.org/10.1090/s0002-9947-1943-0012401-3)

---

### Theorem 7.13

**Depends on:** Assumption 7.2, Assumption 7.3, Assumption 7.4, Definition (7.16 Wald statistic), Theorem 7.9, Theorem 7.10, Theorem 5.3

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix, smooth full-rank transformation and positive definite transformed variance. Inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Convergence in distribution of the Wald statistic to chi-square with q degrees of freedom.

**Statement.**
**Theorem 7.13** Under Assumptions 7.2, 7.3 and 7.4, as $n \rightarrow \infty, W(\theta) \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Proof.**
The asymptotic distribution of $W(\theta)$ is simple to derive given Theorem 7.9 and Theorem 7.10. They show that $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } Z \sim \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)$ and $\widehat{𝑽} _ {\theta} \xrightarrow[p]{ } 𝑽 _ {\theta}$. It follows that

$$
    W(\theta)=\sqrt{n}(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\theta}^{-1} \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} Z^{\prime} 𝑽 _ {\theta}^{-1} Z
$$

a quadratic in the normal random vector $Z$. As shown in Theorem 5.3.5 the distribution of this quadratic form is $\chi _ {q}^{2}$, a chi-square random variable with $q$ degrees of freedom.

**Note (addendum).** Mathematical completion: Assume $1 \le q \le k$ and `Assumptions 7.2`, `7.3`, and `7.4` ($𝑽 _ {\theta} \in 𝒮 _ {++}^{q}$). By `Theorem 7.9` and `Theorem 7.10`, $Z _ {n} := \sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\theta})$ and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$ (for any of HC0–HC3). By Weyl's inequality, $\lambda _ {\min}(\widehat{𝑽} _ {\theta}) \xrightarrow{p} \lambda _ {\min}(𝑽 _ {\theta}) \gt 0$, so $E _ {n} := \lbrace\det\widehat{𝑽} _ {\theta} \gt 0\rbrace$ satisfies $ℙ(E _ {n}) \to 1$, and continuity of inversion on $\mathrm{GL} _ {q}(ℝ)$ (`Theorem 6.6`) gives $\widehat{𝑽} _ {\theta}^{-1} \xrightarrow{p} 𝑽 _ {\theta}^{-1} \gt 0$. Multivariate Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`; van der Vaart (1998, Theorem 2.7)) and `Theorem 6.7` applied to $(z, 𝑴) \mapsto z'𝑴z$ (plus $o _ {p}(1)$ off $E _ {n}$) yield $W(\theta) \xrightarrow{d} Z'𝑽 _ {\theta}^{-1}Z$, which has the $\chi _ {q}^{2}$ distribution by item 5 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.19`; Wald (1943)). Both $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ and $𝑽 _ {\theta} \gt 0$ are essential: if $\mathop{\mathrm{rank}}\nolimits(𝑽 _ {\theta}) = r \lt q$, even replacing $\widehat{𝑽} _ {\theta}^{-1}$ by the Moore–Penrose pseudoinverse $\widehat{𝑽} _ {\theta}^{+}$ fails to converge to $\chi _ {q}^{2}$ (converging to $\chi _ {r}^{2}$ only if $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽} _ {\theta}) = r$ w.p.a. 1, Stewart (1969)).

**Note.** Section 7.16 writes the limiting quadratic form in a normal vector and identifies its distribution. The covariance estimate and the n-scaling in W are defined in (7.37). Section 7.16 Wald Statistic. Source passage: Ch_07/Ch_07.md, lines 1115-1115; proof lines 1107-1113; manuscript p. 184.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Stewart, G. W. (1969): “On the continuity of the generalized inverse,” *SIAM Journal on Applied Mathematics*, 17, 33-45. · [DOI 10.1137/0117004](https://doi.org/10.1137/0117004) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (4) Wald, Abraham. (1943): “Tests of statistical hypotheses concerning several parameters when the number of observations is large,” *Transactions of the American Mathematical Society*, 54, 426-482. · [DOI 10.1090/s0002-9947-1943-0012401-3](https://doi.org/10.1090/s0002-9947-1943-0012401-3)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L1877-L2005)

---

### Definition (7.17 homoskedastic Wald statistic)

**Depends on:** Definition (7.16 Wald statistic), Definition (7.10 asymptotic covariance matrix estimator)

**Statement.**
Under the conditional homoskedasticity assumption $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ we can construct the Wald statistic using the homoskedastic covariance matrix estimator $\widehat{𝑽} _ {\theta}^{0}$ defined in (7.29). This yields a homoskedastic Wald statistic

$$
    W^{0}(\theta)=(\widehat{\theta}-\theta)^{\prime}\left(\widehat{𝑽} _ {\widehat{\theta}}^{0}\right)^{-1}(\widehat{\theta}-\theta)=n(\widehat{\theta}-\theta)^{\prime}\left(\widehat{𝑽} _ {\theta}^{0}\right)^{-1}(\widehat{\theta}-\theta) . \qquad (7.38)
$$

**Referenced equations:**

$$
    \widehat{𝑽} _ {\theta}^{0}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{0} \widehat{𝑹}=\widehat{𝑹}^{\prime} \widehat{𝑸} _ {X X}^{-1} \widehat{𝑹}s^{2} . \qquad (7.29)
$$

**Note (addendum).** Mathematical completion: Because $\widehat{𝑽} _ {\theta}^{0} = \widehat{𝑹}'\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹}s^{2}$ in (7.29), finite-sample well-posedness of $W^{0}(\theta)$ in (7.38) requires $n \gt k$, $\det\widehat{𝑸} _ {XX} \gt 0$, $\widehat{\beta} \in U$, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$, and $s^{2} \gt 0$ ($\widehat{𝒆} \ne 0$), under which $W^{0}(\theta) = (n/s^{2})(\widehat{\theta} - \theta)'(\widehat{𝑹}'\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹})^{-1}(\widehat{\theta} - \theta) \ge 0$ (for linear $r(\beta) = 𝑹'\beta$, $W^{0}(\theta)/q$ equals the classical homoskedastic $F$-statistic, which has exact $F _ {q,n-k}$ law under normal regression, `Theorem 5.13` (stated for exclusion restrictions; a general $𝑹'\beta$ follows by reparametrization)).

**Note.** Section 7.17 Homoskedastic Wald Statistic. Source passage: Ch_07/Ch_07.md, lines 1121-1125; manuscript p. 185.

---

### Theorem 7.14

**Depends on:** Assumption 7.2, Assumption 7.3, Definition (7.17 homoskedastic Wald statistic), Theorem 7.13

**Regime.** i.i.d., finite fourth moments, smooth full-rank transformation and positive constant conditional error variance. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Convergence of the homoskedastic Wald statistic to chi-square with q degrees of freedom.

**Statement.**
**Theorem 7.14** Under Assumptions 7.2, 7.3, and $𝔼\left[e^{2} \mid X\right]=\sigma^{2}\gt0$, as $n \rightarrow \infty$, $W^{0}(\theta) \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Proof.**
Under the assumption of conditional homoskedasticity it has the same asymptotic distribution as $W(\theta)$.

**Note (addendum).** Mathematical completion: Complete proof of `Theorem 7.14` (which holds more generally when $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$ is weakened to condition (7.10) $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$ with $\sigma^{2} = 𝔼[e^{2}] \gt 0$): Under `Assumption 7.2` and $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$ with $\sigma^{2} \gt 0$, `Result (7.3 covariance simplification)` gives $\Omega = \sigma^{2}𝑸 _ {XX} \gt 0$ and $𝑽 _ {\beta} = 𝑽 _ {\beta}^{0} = \sigma^{2}𝑸 _ {XX}^{-1} \gt 0$; since $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ (`Assumption 7.3`), congruence (`Theorem A.4`) yields $𝑽 _ {\theta} = 𝑹'𝑽 _ {\beta}𝑹 = \sigma^{2}𝑹'𝑸 _ {XX}^{-1}𝑹 \gt 0$, automatically verifying `Assumption 7.4` without listing it separately. Meanwhile, `Theorem 7.5` gives $\widehat{𝑽} _ {\beta}^{0} \xrightarrow{p} 𝑽 _ {\beta}^{0} = 𝑽 _ {\beta}$ and `Assumption 7.3` with `Theorem 7.1` and `Theorem 6.6` gives $\widehat{𝑹} \xrightarrow{p} 𝑹$, so $\widehat{𝑽} _ {\theta}^{0} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}^{0}\widehat{𝑹} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$ and $(\widehat{𝑽} _ {\theta}^{0})^{-1} \xrightarrow{p} 𝑽 _ {\theta}^{-1}$ w.p.a. 1. Combining with $Z _ {n} := \sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\theta})$ (`Theorem 7.9`) via Slutsky's theorem and item 5 of `Theorem 5.3` gives $W^{0}(\theta) = Z _ {n}'(\widehat{𝑽} _ {\theta}^{0})^{-1}Z _ {n} \xrightarrow{d} Z'𝑽 _ {\theta}^{-1}Z \sim \chi _ {q}^{2}$ (with $W^{0}(\theta) - W(\theta) = o _ {p}(1){}$). Under heteroskedasticity violating (7.10), $W^{0}(\theta) \xrightarrow{d} Z'(𝑽 _ {\theta}^{0})^{-1}Z \stackrel{d}{=} \sum _ {j=1}^{q}\lambda _ {j}\xi _ {j}^{2}$ ($\xi _ {j} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $\lambda _ {j}$ the eigenvalues of $(𝑽 _ {\theta}^{0})^{-1/2}𝑽 _ {\theta}(𝑽 _ {\theta}^{0})^{-1/2}$), which is not $\chi _ {q}^{2}$ whenever some $\lambda _ {j} \ne 1$.

**Note.** The sentence following (7.38) identifies its limiting law with that of the preceding Wald statistic under conditional homoskedasticity. Section 7.17 Homoskedastic Wald Statistic. Source passage: Ch_07/Ch_07.md, lines 1129-1129; proof lines 1127-1127; manuscript p. 185.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2007-L2245). Also: [`theorem_7_14_of_scoreCov_eq`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2247-L2416)

---

### Definition (7.18 confidence region)

**Depends on:** Definition (7.13 set estimator), Definition (7.13 coverage probability)

**Statement.**
A confidence region $\widehat{C}$ is a set estimator for $\theta \in ℝ^{q}$ when $q\gt1$. A confidence region $\widehat{C}$ is a set in $ℝ^{q}$ intended to cover the true parameter value with a pre-selected probability $1-\alpha$. Thus an ideal confidence region has the coverage probability $ℙ[\theta \in \widehat{C}]=1-\alpha$. In practice it is typically not possible to construct a region with exact coverage but we can calculate its asymptotic coverage.

**Note (addendum).** Mathematical completion: Formally, a confidence region $\widehat{C} _ {n} : \Omega \to 𝒫(ℝ^{q})$ ($q \ge 1$) requires $\lbrace\omega \in \Omega : \theta \in \widehat{C} _ {n}(\omega)\rbrace \in ℱ$ for every $\theta \in ℝ^{q}$, has exact level $1 - \alpha$ ($\alpha \in (0, 1){}$) over a model $𝒫$ if $\inf _ {P \in 𝒫}ℙ _ {P}[\theta(P) \in \widehat{C} _ {n}] \ge 1 - \alpha$, and has pointwise asymptotic coverage $1 - \alpha$ on $𝒫$ if $\lim _ {n \to \infty}ℙ _ {P}[\theta(P) \in \widehat{C} _ {n}] = 1 - \alpha$ for every fixed $P \in 𝒫$.

**Note.** Section 7.18 Confidence Regions. Source passage: Ch_07/Ch_07.md, lines 1133-1133; manuscript p. 185.

---

### Result (7.18 coverage of the Wald confidence region)

**Depends on:** Definition (7.18 confidence region), Definition (7.16 Wald statistic), Theorem 7.13

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix, smooth full-rank transformation and positive definite transformed variance. Inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Asymptotic coverage of the region obtained by inverting the Wald statistic.

**Statement.**
When the parameter estimator satisfies the conditions of Theorem 7.13 a good choice for a confidence region is the ellipse

$$
    \widehat{C}=\left\lbrace\theta: W(\theta) \leq c _ {1-\alpha}\right\rbrace
$$

with $c _ {1-\alpha}$ the $1-\alpha$ quantile of the $\chi _ {q}^{2}$ distribution. (Thus $F _ {q}\left(c _ {1-\alpha}\right)=1-\alpha$.)
It can be computed by, for example, $\mathtt{chi2inv}(1-\alpha,\mathtt{q})$ in MATLAB.

which shows that $\widehat{C}$ has asymptotic coverage $1-\alpha$.

**Proof.**
Theorem 7.13 implies

$$
    ℙ[\theta \in \widehat{C}] \rightarrow ℙ\left[\chi _ {q}^{2} \leq c _ {1-\alpha}\right]=1-\alpha
$$

**Note (addendum).** Mathematical completion: Assume $1 \le q \le k$, $\alpha \in (0, 1)$, and `Assumptions 7.2`, `7.3`, and `7.4`. Because $\widehat{𝑽} _ {\widehat{\theta}} = n^{-1}\widehat{𝑽} _ {\theta}$ in (7.37) is evaluated at the unrestricted estimator $\widehat{\beta}$ and does not depend on $\theta$, on the $\text{probability-}(1 - o(1))$ event $E _ {n} := \lbrace\widehat{𝑽} _ {\theta} \gt 0\rbrace$ the set $\widehat{C} = \lbrace\theta \in ℝ^{q} : (\widehat{\theta} - \theta)'\widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta} - \theta) \le c _ {1-\alpha}\rbrace$ is a compact solid hyper-ellipsoid in $ℝ^{q}$ centered at $\widehat{\theta}$ with volume $\frac{\pi^{q/2}}{\Gamma(q/2 + 1)}c _ {1-\alpha}^{q/2}(\det\widehat{𝑽} _ {\widehat{\theta}})^{1/2}$. Since the $\chi _ {q}^{2}$ distribution ($q \ge 1$) has positive continuous density on $(0, \infty)$ (`hansen_2022_probabilitystatistics :: Definition (3.16 chi-square distribution)`), its CDF $F _ {q}$ is continuous everywhere on $ℝ$ and strictly increasing on $[0, \infty)$, yielding a unique quantile $c _ {1-\alpha} = F _ {q}^{-1}(1 - \alpha) \gt 0$; by `Theorem 7.13` and `Definition 6.2`, $ℙ[\theta \in \widehat{C}] = ℙ[W(\theta) \le c _ {1-\alpha}] + o(1) \to F _ {q}(c _ {1-\alpha}) = 1 - \alpha$.

**Note.** Section 7.18 evaluates coverage at the chi-square quantile using Theorem 7.13. Section 7.18 Confidence Regions. Source passage: Ch_07/Ch_07.md, lines 1135-1142, 1150-1150; proof lines 1144-1148; manuscript p. 185.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2418-L2448)

---

### Definition (7.19 Edgeworth expansion)

**Depends on:** Definition (7.12 t-statistic)

**Statement.**
Some insight into the accuracy of the normal approximation can be obtained by an Edgeworth expansion which is a higher-order approximation to the distribution of $T$.

**Note (addendum).** Mathematical completion: Formally, a $k$-term Edgeworth expansion of $G _ {n}(x) = ℙ[T(\theta) \le x]$ is a fixed-order *asymptotic expansion* as $n \to \infty$ satisfying $\sup _ {x \in ℝ}\vert G _ {n}(x) - \Phi(x) - \sum _ {j=1}^{k} n^{-j/2}p _ {j}(x)\phi(x)\vert = o(n^{-k/2})$ (`hansen_2022_probabilitystatistics :: Definition (9.8 Edgeworth expansion)`; Hall (1992, Section 2.2)), rather than a convergent infinite series as $k \to \infty$ at fixed $n$, and at finite $n$ the truncated signed approximation need not be monotone or take values in $[0, 1]$.

**Note.** Here the expansion approximates the distribution function of the t-ratio. Section 7.19 Edgeworth Expansion. Source passage: Ch_07/Ch_07.md, lines 1214-1214; manuscript p. 186-187.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 7.15

**Depends on:** Assumption 7.2, Assumption 7.3, Definition (7.12 t-statistic), Definition (7.19 Edgeworth expansion), hansen_2022_probabilitystatistics :: Theorem 9.11

**Regime.** i.i.d., Ω positive definite, finite sixteenth moments of e and X, five continuous derivatives of g near β and the exponential bound printed in the statement. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Uniform Edgeworth expansion of the t-ratio distribution through order n⁻¹.

**Statement.**
**Theorem 7.15** Under Assumptions 7.2, 7.3, $\Omega\gt0, 𝔼\Vert e\Vert^{16}\lt\infty, 𝔼\Vert X\Vert^{16}\lt$ $\infty, g(\beta)$ has five continuous derivatives in a neighborhood of $\beta$, and $𝔼\left[\exp \left(t\left(\Vert e\Vert^{4}+\Vert X\Vert^{4}\right)\right)\right] \leq B\lt1$, as $n \rightarrow \infty$

$$
    ℙ[T(\theta) \leq x]=\Phi(x)+n^{-1 / 2} p _ {1}(x) \phi(x)+n^{-1} p _ {2}(x) \phi(x)+o\left(n^{-1}\right)
$$

uniformly in $x$, where $p _ {1}(x)$ is an even polynomial of order 2 and $p _ {2}(x)$ is an odd polynomial of degree 5 with coefficients depending on the moments of $e$ and $X$ up to order 16.

**Proof.** Not proved in source. The book says: "The following result is an application of Theorem 9.11 of Probability and Statistics for Economists."

**Note (printed slip).** The statement requires that 'g(β) has five continuous derivatives in a neighborhood of β'. No function g is defined at this point; read r(β), the transformation θ = r(β) of Assumption 7.3.

**Note (addendum).** The last hypothesis is printed as E[exp(t(‖e‖⁴ + ‖X‖⁴))] ≤ B < 1, with t not quantified. Read literally, with real t ≥ 0, it cannot hold, because the exponential is at least 1. It is shorthand for Cramér's condition. The companion volume, Probability and Statistics for Economists, prints the condition in the same form in its Theorem 9.11 and describes it, in the discussion of Edgeworth expansions that precedes that theorem, as the characteristic function being bounded below one.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 7.15` via smooth-function Edgeworth theory): Here $q = 1$, $r(\beta)$ (printed $g(\beta){}$) lies in $C^{5}(U)$ on an open neighborhood $U \ni \beta$ with $𝑹 = \nabla r(\beta) \ne 0$ (`Assumption 7.3`), ${\Omega \gt 0}$ ensures $V _ {\theta} = 𝑹'𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}𝑹 \gt 0$, and $\vert e\vert$ prints $\Vert e\Vert$ for scalar $e$. As noted in the addendum, the garbled exponential condition must be replaced by multivariate Cramér's continuity condition $\limsup _ {\Vert t\Vert \to \infty}\vert 𝔼[\exp(it'\bar{g}(e, X))]\vert \lt 1$ on the non-redundant moment vector $\bar{g}(e, X)$ stacking all linearly independent nonconstant coordinates among $X e$, $\mathop{\mathrm{vech}}\nolimits(XX')$, $\mathop{\mathrm{vech}}\nolimits(XX'e^{2})$, $(X _ {a}X _ {b}X _ {c}e) _ {1 \le a \le b \le c \le k}$, and $(X _ {a}X _ {b}X _ {c}X _ {d}) _ {1 \le a \le b \le c \le d \le k}$ (dropping duplicate symmetric entries and deterministic intercept powers such as $1^{2} = 1^{4} = 1$, which would confine $\bar{g}$ to an affine hyperplane and violate Cramér's condition; cf. `hansen_2022_probabilitystatistics :: Theorem 9.11` and `hansen_2022_probabilitystatistics :: Theorem 9.12`). *Proof architecture* following Bhattacharya and Ghosh (1978, Theorem 2) and Hall (1992, Theorem 2.2): Set $\bar{\mu} _ {n} := n^{-1}\sum _ {i=1}^{n}\bar{g}(e _ {i}, X _ {i})$ and $\bar{\mu} := 𝔼[\bar{g}(e, X)]$. (1) For HC0, using $\widehat{\beta} - \beta = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {Xe}$ and $\widehat{e} _ {i}^{2} = e _ {i}^{2} - 2e _ {i}X _ {i}'(\widehat{\beta} - \beta) + (X _ {i}'(\widehat{\beta} - \beta))^{2}$ expresses $\widehat{\beta}$, $\widehat{𝑹} = \nabla r(\widehat{\beta})$, and $\widehat{V} _ {\theta}^{\mathrm{HC0}} = \widehat{𝑹}'\widehat{𝑸} _ {XX}^{-1}\widehat{\Omega}\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹}$ as exact smooth functions of $\bar{\mu} _ {n}$ on the open neighborhood $U _ {\bar{\mu}} \ni \bar{\mu}$ where $\widehat{𝑸} _ {XX} \gt \frac{1}{2}𝑸 _ {XX} \gt 0$, $\beta(\mu^{\ast}) \in U$, and $V _ {\theta}(\mu^{\ast}) \gt \frac{1}{2}V _ {\theta} \gt 0$. Because $r \in C^{5}(U)$ implies $\nabla r \in C^{4}(U)$, the map $A(\mu^{\ast}) := [r(\beta(\mu^{\ast})) - r(\beta)]/\sqrt{V _ {\theta}(\mu^{\ast})}$ lies in $C^{4}(U _ {\bar{\mu}})$ with $A(\bar{\mu}) = 0$, and since the numerator vanishes at $\bar{\mu}$, the quotient rule gives $\nabla A(\bar{\mu})'\mathop{\mathrm{var}}\nolimits[\bar{g}]\nabla A(\bar{\mu}) = V _ {\theta}^{-1}𝑹'𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}𝑹 = 1$. (2) By Hölder's and Young's inequalities under $𝔼\vert e\vert^{16} \lt \infty$ and $𝔼\Vert X\Vert^{16} \lt \infty$, $𝔼\Vert\bar{g}(e, X)\Vert^{4} \le C(1 + 𝔼\vert e\vert^{16} + 𝔼\Vert X\Vert^{16}) \lt \infty$ (explaining the ${16}\text{th}$-moment hypothesis via $(\text{degree } 4)^{4} = 16$), and Rosenthal's inequality gives $ℙ(\bar{\mu} _ {n} \notin U _ {\bar{\mu}}) = O(n^{-2}) = o(n^{-1})$. Applying the multivariate Edgeworth expansion of Bhattacharya and Rao (1976, Theorem 20.1) to $\sqrt{n}(\bar{\mu} _ {n} - \bar{\mu})$ over third-order Taylor polynomial half-spaces of $\sqrt{n}A(\bar{\mu} _ {n})$ as in Hall (1992, Theorem 2.2) yields the uniform $o(n^{-1})$ expansion for $T _ {\mathrm{HC0}}(\theta)$ with $p _ {1}$ even of degree ${\le 2}$ and $p _ {2}$ odd of degree ${\le 5}$. (3) For HC1, $T _ {\mathrm{HC1}}(\theta) = \sqrt{1 - k/n}\thinspace T _ {\mathrm{HC0}}(\theta) = (1 - \frac{k}{2n} + O(n^{-2}))T _ {\mathrm{HC0}}(\theta)$ shifts $p _ {2}(x)$ by $+\frac{k}{2}x$; for HC2 and HC3 ($m \in \lbrace1, 2\rbrace$), expanding $(1 - h _ {ii})^{-m} = 1 + mn^{-1}X _ {i}'\widehat{𝑸} _ {XX}^{-1}X _ {i} + O _ {p}(n^{-2})$ perturbations at order $n^{-1}$ (with no $n^{-1/2}$ term, preserving polynomial parities in Hall (1992, Section 2.4)) likewise shifts only the odd $n^{-1}$ polynomial $p _ {2}$ while leaving $p _ {1}$ unchanged (note also that moments of $(e, X)$ above order ${8}$ enter $T(\theta)$ suppressed by at least $n^{-3/2}$, so $p _ {1}$ and $p _ {2}$ actually depend only on moments of $(e, X)$ up to order ${8}$ and derivatives of $r$ at $\beta$ up to order ${3}$).

**Note.** Φ and φ denote the standard normal distribution and density. Section 7.19 Edgeworth Expansion. Source passage: Ch_07/Ch_07.md, lines 1217-1223; manuscript p. 187.

**Note (references).** (1) Bhattacharya, Rabi N. and Jayanta K. Ghosh (1978): “On the validity of the formal Edgeworth expansion,” *The Annals of Statistics*, 6, 434-451. · [DOI 10.1214/aos/1176344134](https://doi.org/10.1214/aos/1176344134) (2) Bhattacharya, Rabi N. and R. Ranga Rao (1976): *Normal Approximation and Asymptotic Expansions*, Wiley. · [ISBN 0-471-07201-X](https://openlibrary.org/books/OL5208780M) · [Reprint DOI 10.1137/1.9780898719895](https://doi.org/10.1137/1.9780898719895) (3) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/EdgeworthHC0Expansion.lean#L77-L132). Also: [`theorem_7_15`](../../../lean/Hansen_METRICS/Ch07/EdgeworthHC0Expansion.lean#L17-L75)

---

### Result (7.19 one-sided and two-sided coverage errors)

**Depends on:** Theorem 7.15, Definition (7.13 conventional asymptotic confidence interval)

**Regime.** i.i.d. with the common Edgeworth expansion and polynomial parity stated in Theorem 7.15. Inherited: Theorem 7.15.

**Delivers.** Coverage error of order n⁻¹ᐟ² for a one-sided interval and n⁻¹ for the symmetric two-sided interval.

**Statement.**
Consider a one-sided confidence interval $\widehat{C}=\left[\widehat{\theta}-z _ {1-\alpha} s(\widehat{\theta}), \infty\right)$ where $z _ {1-\alpha}$ is the $1-\alpha^{th}$ quantile of $Z \sim \mathrm{\nobreakspace N}(0,1)$, thus $\Phi\left(z _ {1-\alpha}\right)-1-\alpha$.

This means that the actual coverage is within $O\left(n^{-1 / 2}\right)$ of the desired $1-\alpha$ level.

Now consider a two-sided interval $\widehat{C}=\left[\widehat{\theta}-z _ {1-\alpha / 2} s(\widehat{\theta}), \widehat{\theta}+z _ {1-\alpha / 2} s(\widehat{\theta})\right]$.

This means that the actual coverage is within $O\left(n^{-1}\right)$ of the desired $1-\alpha$ level. The accuracy is better than the one-sided interval because the $O\left(n^{-1 / 2}\right)$ term in the Edgeworth expansion has offsetting effects in the two tails of the distribution.

**Proof.**
Then

$$
    \begin{aligned}
    ℙ[\theta \in \widehat{C}] & =ℙ\left[T(\theta) \leq z _ {1-\alpha}\right] \cr
    & =\Phi\left(z _ {1-\alpha}\right)+n^{-1 / 2} p _ {1}\left(z _ {1-\alpha}\right) \phi\left(z _ {1-\alpha}\right)+O\left(n^{-1}\right) \cr
    & =1-\alpha+O\left(n^{-1 / 2}\right) .
    \end{aligned}
$$

It has coverage

$$
    \begin{aligned}
    ℙ[\theta \in \widehat{C}] & =ℙ\left[\vert T(\theta)\vert \leq z _ {1-\alpha / 2}\right] \cr
    & =2 \Phi\left(z _ {1-\alpha / 2}\right)-1+n^{-1} 2 p _ {2}\left(z _ {1-\alpha / 2}\right) \phi\left(z _ {1-\alpha / 2}\right)+o\left(n^{-1}\right) \cr
    & =1-\alpha+O\left(n^{-1}\right) .
    \end{aligned}
$$

**Note (printed slip).** The text prints 'thus Φ(z₁₋α) − 1 − α'. The first minus sign should be an equals sign: Φ(z₁₋α) = 1 − α, by the definition of the 1 − α quantile of the standard normal distribution.

**Note (addendum).** Mathematical completion: Assume $\alpha \in (0, 1)$ and the hypotheses of `Theorem 7.15`. On $G _ {n} := \lbrace s(\widehat{\theta}) \gt 0\rbrace$ (where $ℙ(G _ {n}^{c}) = O(n^{-2}) = o(n^{-1}){}$), one-sided membership $\theta \in [\widehat{\theta} - z _ {1-\alpha}s(\widehat{\theta}), \infty)$ is equivalent to $T(\theta) \le z _ {1-\alpha}$, giving $1 - \alpha + n^{-1/2}p _ {1}(z _ {1-\alpha})\phi(z _ {1-\alpha}) + O(n^{-1}) = 1 - \alpha + O(n^{-1/2})$. For the symmetric two-sided interval with $z := z _ {1-\alpha/2} \gt 0$, on $G _ {n}$ we have $\lbrace\theta \in \widehat{C}\rbrace = \lbrace-z \le T(\theta) \le z\rbrace$, so $ℙ[\theta \in \widehat{C}] = G _ {n}(z) - G _ {n}(-z) + ℙ[T(\theta) = -z] + o(n^{-1})$ where $G _ {n}(x) := ℙ[T(\theta) \le x]$. Crucially, *uniformity* in $x$ of `Theorem 7.15`'s expansion $F _ {\mathrm{Edge},n}(x) := \Phi(x) + n^{-1/2}p _ {1}(x)\phi(x) + n^{-1}p _ {2}(x)\phi(x)$ justifies dropping the atom $ℙ[T(\theta) = -z]$: for every ${\eta \gt 0}$, $0 \le ℙ[T(\theta) = -z] \le G _ {n}(-z) - G _ {n}(-z - \eta) \le \vert F _ {\mathrm{Edge},n}(-z) - F _ {\mathrm{Edge},n}(-z - \eta)\vert + o(n^{-1})$, and sending ${\eta \downarrow 0}$ by continuity of $F _ {\mathrm{Edge},n}$ proves $ℙ[T(\theta) = -z] = o(n^{-1})$. Using $\Phi(z) - \Phi(-z) = 1 - \alpha$, evenness $p _ {1}(-z)\phi(-z) = p _ {1}(z)\phi(z)$ (exact $O(n^{-1/2})$ cancellation), and oddness $-p _ {2}(-z)\phi(-z) = p _ {2}(z)\phi(z)$ yields $1 - \alpha + 2n^{-1}p _ {2}(z _ {1-\alpha/2})\phi(z _ {1-\alpha/2}) + o(n^{-1}) = 1 - \alpha + O(n^{-1})$.

**Note.** Section 7.19 evaluates the expansion at one normal quantile and then subtracts the tails at symmetric quantiles. Section 7.19 Edgeworth Expansion. Source passage: Ch_07/Ch_07.md, lines 1227-1227, 1238-1238, 1240-1240, 1251-1251; proof lines 1228-1236, 1241-1249; manuscript p. 187.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2523-L2941)

---

### Theorem 7.16

**Depends on:** Assumption 7.2, Theorem 7.3, Theorem 6.15

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix and finite rth regressor moment. Inherited: Assumption 7.2.

**Delivers.** Uniform little-o probability bound for the difference between OLS residuals and projection errors.

**Statement.**
**Theorem 7.16** Under Assumption 7.2 and $𝔼\Vert X\Vert^{r}\lt\infty$, then

$$
    \max _ {1 \leq i \leq n}\left\vert\widehat{e} _ {i}-e _ {i}\right\vert=o _ {p}\left(n^{-1 / 2+1 / r}\right) . \qquad (7.41)
$$

**Referenced equations:**

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert . \qquad (\text{B.12})
$$

**Proof.**
We can write the residual as

$$
    \widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}=e _ {i}-X _ {i}^{\prime}(\widehat{\beta}-\beta) . \qquad (7.39)
$$

Since $\widehat{\beta}-\beta \xrightarrow[p]{ } 0$ it seems reasonable to guess that $\widehat{e} _ {i}$ will be close to $e _ {i}$ if $n$ is large.

We can bound the difference in (7.39) using the Schwarz inequality (B.12) to find

$$
    \left\vert\widehat{e} _ {i}-e _ {i}\right\vert=\left\vert X _ {i}^{\prime}(\widehat{\beta}-\beta)\right\vert \leq\left\Vert X _ {i}\right\Vert\Vert\widehat{\beta}-\beta\Vert . \qquad (7.40)
$$

To bound (7.40) we can use $\Vert\widehat{\beta}-\beta\Vert=O _ {p}\left(n^{-1 / 2}\right)$ from Theorem 7.3. We also need to bound the random variable $\left\Vert X _ {i}\right\Vert$. If the regressor is bounded, that is, $\left\Vert X _ {i}\right\Vert \leq B\lt\infty$, then $\left\vert\widehat{e} _ {i}-e _ {i}\right\vert \leq B\Vert\widehat{\beta}-\beta\Vert=O _ {p}\left(n^{-1 / 2}\right)$. However if the regressor does not have bounded support then we have to be more careful.

The key is Theorem 6.15 which shows that $𝔼\Vert X\Vert^{r}\lt\infty$ implies $X _ {i}=o _ {p}\left(n^{1 / r}\right)$ uniformly in $i$, or

$$
    n^{-1 / r} \max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert \xrightarrow[p]{ } 0 \text {. }
$$

Applied to (7.40) we obtain

$$
    \max _ {1 \leq i \leq n}\left\vert\widehat{e} _ {i}-e _ {i}\right\vert \leq \max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert\Vert\widehat{\beta}-\beta\Vert=o _ {p}\left(n^{-1 / 2+1 / r}\right) .
$$

We have shown the following.

**Note (addendum).** Mathematical completion: Requires $r \gt 0$ (under `Assumption 7.2` where $𝔼\Vert X\Vert^{4} \lt \infty$ is already maintained, the nontrivial regime is $r \ge 4$, yielding at least $o _ {p}(n^{-1/4})$, while uniform consistency $\max _ {1 \le i \le n}\vert\widehat{e} _ {i} - e _ {i}\vert = o _ {p}(1)$ holds under the weaker hypotheses $𝔼\Vert X\Vert^{r} \lt \infty$ for $r \ge 2$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$). Because $(X _ {i}) _ {i \ge 1}$ are identically distributed with $𝔼\Vert X\Vert^{r} \lt \infty$, the Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`) implies $\lim _ {M \to \infty}\sup _ {i \ge 1}𝔼[\Vert X _ {i}\Vert^{r}\mathbb{1}\lbrace\Vert X _ {i}\Vert^{r} \gt M\rbrace] = \lim _ {M \to \infty}𝔼[\Vert X\Vert^{r}\mathbb{1}\lbrace\Vert X\Vert^{r} \gt M\rbrace] = 0$, verifying uniform integrability (`Definition 6.4`) for `Theorem 6.15` (`hansen_2022_probabilitystatistics :: Theorem 9.7`) to give $n^{-1/r}\max _ {1 \le i \le n}\Vert X _ {i}\Vert = o _ {p}(1)$; multiplying by $\sqrt{n}\Vert\widehat{\beta} - \beta\Vert = O _ {p}(1)$ (`Theorem 7.3`) via `Result (6.7 stochastic order arithmetic)` proves (7.41). The polynomial exponent $-1/2 + 1/r$ is sharp across $L^{r}$ designs: if $\Vert X _ {i}\Vert$ has Pareto tail $ℙ(\Vert X _ {i}\Vert \gt t) = t^{-\alpha}$ (${\alpha \gt 4}$, so $𝔼\Vert X\Vert^{r} \lt \infty \iff r \lt \alpha$), $\max _ {1 \le i \le n}\Vert X _ {i}\Vert$ has exact order $n^{1/\alpha}$.

**Note.** Section 7.20 combines a bound for each residual with the maximum regressor norm and the root-n coefficient rate. Section 7.20 defines the residual–error difference by (7.39). Section 7.20 Uniformly Consistent Residuals. Source passage: Ch_07/Ch_07.md, lines 1287-1291; proof lines 1257-1285; manuscript p. 188.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2945-L3079)

---

### Definition (7.21 leverage)

**Depends on:** Definition (7.2 OLS sample moments)

**Statement.**
Recall the definition of leverage from (3.40) $h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i}$. These are the diagonal elements of the projection matrix $𝑷$ and appear in the formula for leave-one-out prediction errors and HC2 and HC3 covariance matrix estimators. We can show that under i.i.d. sampling the leverage values are uniformly asymptotically small.

**Referenced equations:**

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

**Note (addendum).** Mathematical completion: Formula (3.40) requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($\det\widehat{𝑸} _ {XX} \gt 0$, holding w.p.a. 1 when $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝑸 _ {XX} \gt 0$); for arbitrary $𝑿 \in ℝ^{n \times k}$, defining $𝑷 = 𝑿(𝑿'𝑿)^{+}𝑿'$ as the orthogonal projection onto $\mathop{\mathrm{col}}\nolimits(𝑿)$ makes $h _ {ii} = P _ {ii} = \Vert 𝑷e _ {i}\Vert^{2}$ globally defined on $\Omega$, satisfying $0 \le h _ {ii} \le 1$ and $\sum _ {i=1}^{n} h _ {ii} = \mathop{\mathrm{rank}}\nolimits(𝑿)$ (`Theorem 3.3`, equal to $k$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$).

**Note.** Equation (3.40) supplies the diagonal projection-matrix representation. Section 7.21 Asymptotic Leverage. Source passage: Ch_07/Ch_07.md, lines 1308-1308; manuscript p. 188.

---

### Theorem 7.17

**Depends on:** Definition (7.21 leverage), Theorem 6.15

**Regime.** i.i.d. regressors, positive definite second moment matrix and finite rth moment for r at least two.

**Delivers.** Uniform little-o probability rate for maximum leverage.

**Statement.**
**Theorem 7.17** If $X _ {i}$ is i.i.d., $𝑸 _ {X X}\gt0$, and $𝔼\Vert X\Vert^{r}\lt\infty$ for some $r \geq 2$, then $\max _ {1 \leq i \leq n} h _ {i i}=o _ {p}\left(n^{2 / r-1}\right)$.

**Referenced equations:**

$$
    𝒃^{\prime} 𝑨 𝒃 \leq\Vert 𝑨\Vert 𝒃^{\prime} 𝒃 . \qquad (\text{B.18})
$$

**Proof.**
Let $\lambda _ {\text {min }}(𝑨)$ and $\lambda _ {\text {max }}(𝑨)$ denote the smallest and largest eigenvalues of a symmetric square matrix $𝑨$ and note that $\lambda _ {\text {max }}\left(𝑨^{-1}\right)=\left(\lambda _ {\text {min }}(𝑨)\right)^{-1}$.

Since $\frac{1}{n} 𝑿^{\prime} 𝑿 \underset{p}{\longrightarrow} 𝑸 _ {X X}\gt0$, by the CMT $\lambda _ {\text {min }}\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right) \xrightarrow[p]{ } \lambda _ {\text {min }}\left(𝑸 _ {X X}\right)\gt0$. (The latter is positive since $𝑸 _ {X X}$ is positive definite and thus all its eigenvalues are positive.) Then by the Quadratic Inequality (B.18)

$$
    \begin{aligned}
    h _ {i i} & =X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \cr
    & \leq \lambda _ {\max }\left(\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(X _ {i}^{\prime} X _ {i}\right) \cr
    & =\left(\lambda _ {\min }\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)\right)^{-1} \frac{1}{n}\left\Vert X _ {i}\right\Vert^{2} \cr
    & \leq\left(\lambda _ {\min }\left(𝑸 _ {X X}\right)+o _ {p}(1)\right)^{-1} \frac{1}{n} \max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert^{2} . \qquad (7.42)
    \end{aligned}
$$

Theorem 6.15 shows that $𝔼\Vert X\Vert^{r}\lt\infty$ implies $\max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert^{2}=\left(\max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert\right)^{2}=o _ {p}\left(n^{2 / r}\right)$ and thus (7.42) is $o _ {p}\left(n^{2 / r-1}\right)$.

**Note (addendum).** Mathematical completion: Complete self-contained proof without bounded-regressor assumptions: Assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. Borel-measurable $ℝ^{k}$-valued random vectors with $𝔼\Vert X\Vert^{r} \lt \infty$ for some $r \ge 2$ and $𝑸 _ {XX} = 𝔼[XX'] \gt 0$. (1) *WLLN and Weyl eigenvalue lower bound*: By Lyapunov's inequality, $𝔼\Vert X\Vert^{2} \le (𝔼\Vert X\Vert^{r})^{2/r} \lt \infty$, so `Theorem 6.1` gives $\widehat{𝑸} _ {XX} := n^{-1}𝑿'𝑿 \xrightarrow{p} 𝑸 _ {XX} \gt 0$. By Weyl's perturbation bound $\vert\lambda _ {\min}(\widehat{𝑸} _ {XX}) - \lambda _ {\min}(𝑸 _ {XX})\vert \le \Vert\widehat{𝑸} _ {XX} - 𝑸 _ {XX}\Vert _ {F}$ (Horn and Johnson (2012, Corollary 6.3.8)) and `Theorem 6.6`, $\lambda _ {\min}(\widehat{𝑸} _ {XX}) \xrightarrow{p} \lambda _ {0} := \lambda _ {\min}(𝑸 _ {XX}) \gt 0$, so $E _ {n} := \lbrace\lambda _ {\min}(\widehat{𝑸} _ {XX}) \ge \lambda _ {0}/2\rbrace$ satisfies $ℙ(E _ {n}) \to 1$. (2) *Rayleigh–Ritz bound*: On $E _ {n}$, $𝑿'𝑿 = n\widehat{𝑸} _ {XX} \gt 0$ is invertible, and by the Rayleigh–Ritz theorem (Horn and Johnson (2012, Theorem 4.2.2), corresponding to the spectral norm $\Vert 𝑨\Vert _ {\mathrm{op}} = \lambda _ {\max}(𝑨)$ in (B.18)), $h _ {ii} = n^{-1}X _ {i}'\widehat{𝑸} _ {XX}^{-1}X _ {i} \le n^{-1}\lambda _ {\max}(\widehat{𝑸} _ {XX}^{-1})\Vert X _ {i}\Vert^{2} = (\lambda _ {\min}(\widehat{𝑸} _ {XX}))^{-1}n^{-1}\Vert X _ {i}\Vert^{2} \le 2\lambda _ {0}^{-1}n^{-1}\max _ {1 \le j \le n}\Vert X _ {j}\Vert^{2}$. (3) *Truncated-Markov bound for* $\max _ {1 \le i \le n}\Vert X _ {i}\Vert^{2}$ (including $r = 2$, i.e., $W _ {i} = \Vert X _ {i}\Vert^{2} \in L^{1}$): Fix any ${\eta \gt 0}$ and set $W _ {i} := \Vert X _ {i}\Vert^{r} \in L^{1}(ℙ)$. By Boole's union bound, identical distributions, and Markov's inequality (`hansen_2022_probabilitystatistics :: Theorem 7.3`), $ℙ[n^{-2/r}\max _ {1 \le i \le n}\Vert X _ {i}\Vert^{2} \gt \eta]$ ${} = ℙ[\bigcup _ {i=1}^{n}\lbrace W _ {i} \gt n\eta^{r/2}\rbrace]$ ${} \le \sum _ {i=1}^{n}ℙ[W _ {i} \gt n\eta^{r/2}]$ ${} \le (n\eta^{r/2})^{-1}\sum _ {i=1}^{n}𝔼[W _ {i}\mathbb{1}\lbrace W _ {i} \gt n\eta^{r/2}\rbrace]$ ${} = \eta^{-r/2}𝔼[\Vert X\Vert^{r}\mathbb{1}\lbrace\Vert X\Vert^{r} \gt n\eta^{r/2}\rbrace]$ ${} \to 0$ as $n \to \infty$ by the Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`). Thus $n^{-1}\max _ {1 \le i \le n}\Vert X _ {i}\Vert^{2} = o _ {p}(n^{2/r - 1})$, and combining with $ℙ(E _ {n}^{c}) \to 0$ yields $\max _ {1 \le i \le n} h _ {ii} = o _ {p}(n^{2/r - 1})$ (in particular $o _ {p}(1)$ at $r = 2$ under $𝔼\Vert X\Vert^{2} \lt \infty$ alone; note also $\max _ {1 \le i \le n} h _ {ii} \ge n^{-1}\sum _ {i=1}^{n} h _ {ii} = k/n$ on $E _ {n}$). Finite second moments are indispensable: for $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$ ($k = 1$), $\max _ {1 \le i \le n} h _ {ii} = \max _ {1 \le i \le n} X _ {i}^{2}/\sum _ {j=1}^{n} X _ {j}^{2}$ converges in distribution to a nondegenerate random variable on $(0, 1)$ rather than ${0}$.

**Note.** Section 7.21 uses eigenvalue convergence to bound each leverage and applies the moment bound for the maximum regressor norm. Section 7.21 Asymptotic Leverage. Source passage: Ch_07/Ch_07.md, lines 1325-1325; proof lines 1310-1323; manuscript p. 189.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L2091-L2227)

---

[Previous part](part_04.md) · End of [`ch07`](../ch07.md)
