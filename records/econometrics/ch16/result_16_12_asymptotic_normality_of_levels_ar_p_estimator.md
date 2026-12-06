[Econometrics: records](../README.md) / [`ch16`](README.md)

### Result (16.12 asymptotic normality of levels AR(p) estimator)

**Depends on:** Definition (16.12 unit root AR(p) reparameterization), Theorem 16.13

**Regime.** Unit root AR(p) model (16.6) under the assumptions of Theorem 16.13 with $p \geq 2$.

**Delivers.** Degenerate $\text{rank-}(p-1)$ asymptotic normal distribution $\sqrt{n}(\widehat{a} - a) \xrightarrow{d} \mathrm{N}(0, 𝑮V𝑮')$ (16.9) for the levels AR(p) OLS estimator, justifying standard normal inference on linear combinations that exclude the sum of AR coefficients.

**Statement.**
The estimator of the representation (16.6) is the linear transformation $B^{\prime}\left(\widehat{\rho}, \widehat{\beta}^{\prime}\right)^{\prime}$, and therefore its asymptotic distribution is the transformation $B^{\prime}$ of (16.8). Since the unit root component converges at a faster $O _ {p}\left(n^{-1}\right)$ rate than the stationary component it drops out of the asymptotic distribution. We obtain

$$
    \sqrt{n}(\widehat{a}-a) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑮 V 𝑮^{\prime}\right) \qquad (16.9)
$$

where, in the $p=3$ case

$$
    𝑮=\left[\begin{array}{cc}
    1 & 0 \cr
    -1 & 1 \cr
    0 & -1
    \end{array}\right] .
$$

The asymptotic covariance matrix $𝑮 V 𝑮^{\prime}$ is deficient with rank $p-1$. Hence this is only a partial characterization of the asymptotic distribution; equation (16.8) is a complete first-order characterization. The implication of (16.9) is that individual coefficient estimators and standard errors of (16.6) have conventional asymptotic interpretations. This extends to conventional hypothesis tests which do not include the sum of the coefficients. For most purposes (except testing the unit root hypothesis) this means that asymptotic inference on the coefficients of (16.6) can be based on the conventional normal approximation and can ignore the possible presence of unit roots.

**Referenced equations:**

$$
    Y _ {t}=a _ {1} Y _ {t-1}+\cdots+a _ {p} Y _ {t-p}+e _ {t} \qquad (16.6)
$$

$$
    \binom{n(\widehat{\rho}-1)}{\sqrt{n}(\widehat{\beta}-\beta)} \xrightarrow[d]{ }\binom{a(1) \frac{\int _ {0}^{1} W d W}{\int _ {0}^{1} W^{2}}}{\mathrm{\nobreakspace N}(0, V)} \qquad (16.8)
$$

**Proof.** Not proved separately in source; deduced directly in the statement by applying the linear transformation $B'$ to Theorem 16.13.

**Note (addendum).** Mathematical completion (omitted proof and exact rank-deficiency characterization): For general $p \ge 2$, the levels-from-differences map $a = 𝑯(\rho, \beta^{\prime})^{\prime}$ (printed as $B^{\prime}$ in the statement) has first column $𝒉 _ {1} := (1, 0, \dots, 0)^{\prime} \in ℝ^{p}$ and remaining $p \times (p - 1)$ block $𝑮$ with entries $𝑮 _ {1,1} = 1$, $𝑮 _ {k,k} = 1$ and $𝑮 _ {k,k-1} = -1$ for $2 \le k \le p - 1$, $𝑮 _ {p,p-1} = -1$, and ${0}$ elsewhere (so $𝟏 _ {p}^{\prime}𝒉 _ {1} = 1$ and $𝟏 _ {p}^{\prime}𝑮 = 0$, where $𝟏 _ {p} = (1, \dots, 1)^{\prime} \in ℝ^{p}$). Subtracting $a = 𝒉 _ {1}\cdot 1 + 𝑮\beta$ from $\widehat{a} = 𝒉 _ {1}\widehat{\rho} + 𝑮\widehat{\beta}$ and multiplying by $\sqrt{n}$ gives $\sqrt{n}(\widehat{a} - a) = n^{-1/2}[n(\widehat{\rho} - 1)]𝒉 _ {1} + 𝑮[\sqrt{n}(\widehat{\beta} - \beta)] = o _ {p}(1) + 𝑮\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑮V𝑮^{\prime})$ by `Theorem 16.13` and Slutsky (`Theorem 6.7`). Because $𝑮$ has full column rank $p - 1$ (its top $(p - 1) \times (p - 1)$ submatrix is unit lower bidiagonal with determinant ${1}$), if ${\Omega \gt 0}$ (e.g., $\Omega = \sigma^{2}𝑸$ under conditional homoskedasticity with $\sigma^{2} \gt 0$) then $V \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑮V𝑮^{\prime}) = p - 1$, with one-dimensional null space $\ker(𝑮^{\prime}) = \mathop{\mathrm{span}}\nolimits(𝟏 _ {p})$. Consequently (Sims, Stock, and Watson (1990, Theorem 1)), for any $q \times p$ linear restriction matrix $𝑹$ of rank $q \le p - 1$, $\sqrt{n}(𝑹\widehat{a} - 𝑹a) \xrightarrow{d} \mathrm{N}(0, 𝑹𝑮V𝑮^{\prime}𝑹^{\prime})$ is *non-degenerate* (so Wald/t statistics using standard OLS or Eicker–Huber–White covariance estimators have conventional $\chi _ {q}^{2}$ / $\mathrm{N}(0, 1)$ limits!) *if and only if* $𝟏 _ {p} \notin \mathop{\mathrm{col}}\nolimits(𝑹^{\prime})$—that is, no nonzero linear combination of the rows of $𝑹$ tests the sum of AR coefficients $\sum _ {j=1}^{p}a _ {j}$. For each individual lag $j \in \lbrace1, \dots, p\rbrace$ (when $p \ge 2$), the coordinate vector $e _ {j}$ is not proportional to $𝟏 _ {p}$, so every individual $t$-statistic has a standard $\mathrm{N}(0, 1)$ limit; conversely, for $𝑹 = 𝟏 _ {p}^{\prime}$, $\sqrt{n}(𝟏 _ {p}^{\prime}\widehat{a} - 1) = n^{-1/2}[n(\widehat{\rho} - 1)] \xrightarrow{p} 0$ degenerates at $\sqrt{n}$ and requires $n$-scaling (`Theorem 16.13`). The transformation uses the stationary-causal solution convention in Theorem 16.13. Under its scalar transient example, premultiplication and postmultiplication by the nonzero map $G=(1,-1)^\prime$ preserve the difference between the date-zero and forward-sample covariance. The covariance may be singular under finite fourth moments. For example, let $A _ t$ be i.i.d. $\text{Bernoulli}(1/2)$ and $S _ t$ be independent i.i.d. symmetric random signs. Then $e _ t=S _ t A _ t(1-A _ {t-1})$ is a bounded stationary ergodic martingale difference, and $e _ t e _ {t-1}=0$ identically. For the first-order difference regression at the true coefficient zero, this makes the lagged score variance zero. Positive definiteness requires the additional score covariance rank condition.

**Note.** Section 16.12 AR(p) Models with a Unit Root. Source passage: Ch_16/Ch_16.md, lines 629-645; manuscript p. 566.

**Note (references).** (1) Sims, C. A., Stock, J. H., and Watson, M. W. (1990), "Inference in Linear Time Series Models with Some Unit Roots", Econometrica 58(1), 113-144. · [DOI 10.2307/2938337](https://doi.org/10.2307/2938337)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch16/ADFLevelsResult.lean#L85-L109). Added: the differenced series is the stationary solution of its recursion. For the statements on rank and on restrictions, also: the short-run covariance is positive definite and the restriction matrix has full row rank.
