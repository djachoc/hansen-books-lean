[Econometrics: records](../README.md) / [`ch10`](../ch10.md) / part 1 of 7

### Definition (10.1 resampling)

**Depends on:** none

**Statement.**
In this chapter we introduce a set of alternative inference methods which are based around the concept of resampling - which means using sampling information extracted from the empirical distribution of the data.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ carrying the observed sample $𝒳 _ n = (Y _ 1, \dots, Y _ n)$ valued in a measurable space $(𝒴^n, ℬ(𝒴)^{\otimes n})$, a resampling method augments $(\Omega, ℱ, ℙ)$ with an independent auxiliary probability space $(\Omega^\ast, ℱ^\ast, ℙ^\ast)$ (or a deterministic finite index family in the jackknife) and constructs pseudo-samples $𝒳 _ n^\ast(\omega, \omega^\ast)$ measurable with respect to $ℱ \otimes ℱ^\ast$; deterministic subset-deletion schemes (jackknife) require no auxiliary randomness, whereas randomized resampling schemes (bootstrap) induce a regular conditional distribution $ℒ(\widehat{\theta}^\ast \mid 𝒳 _ n = 𝐲)$ approximated numerically via $B$ conditionally i.i.d. draws on $(\Omega^\ast, ℱ^\ast, ℙ^\ast)$.

**Note.** Section 10.1 Introduction. Source passage: Ch_10/Ch_10.md, lines 9-9; manuscript p. 257.

---

### Definition (10.1 jackknife)

**Depends on:** Definition (10.1 resampling)

**Statement.**
The **jackknife** is the distribution obtained from the $n$ leave-one-out estimators (see Section 3.20). The jackknife is most commonly used for variance estimation.

**Note (addendum).** Mathematical completion: Beyond variance estimation (Tukey (1958)), Quenouille (1949) and Quenouille (1956) introduced the delete-1 jackknife to eliminate $O(n^{-1})$ estimator bias: if a symmetric statistic $\widehat{\theta} _ n = T _ n(Y _ 1, \dots, Y _ n)$ on i.i.d. data admits the bias expansion $𝔼[\widehat{\theta} _ n] = \theta _ 0 + \frac{c _ 1}{n} + \frac{c _ 2}{n^2} + O(n^{-3})$ for constants $c _ 1, c _ 2$ independent of $n$, then each leave-one-out estimate $\widehat{\theta} _ {(-i)}$ is computed on an i.i.d. sample of size $n - 1 \ge 1$ so $𝔼[\bar{\theta}] = \frac{1}{n}\sum _ {i=1}^n 𝔼[\widehat{\theta} _ {(-i)}] = \theta _ 0 + \frac{c _ 1}{n-1} + \frac{c _ 2}{(n-1)^2} + O(n^{-3})$; consequently the jackknife bias estimator $\widehat{\mathrm{bias}}^{\mathrm{jack}} = (n-1)(\bar{\theta} - \widehat{\theta} _ n)$ satisfies $𝔼[\widehat{\mathrm{bias}}^{\mathrm{jack}}] = \frac{c _ 1}{n} + \frac{(2n-1)c _ 2}{n(n-1)} + O(n^{-2})$, and the bias-corrected jackknife estimator $\widehat{\theta}^{\mathrm{jack}} = n\widehat{\theta} _ n - (n-1)\bar{\theta} = \frac{1}{n}\sum _ {i=1}^n \widetilde{\theta} _ i$ (the average of Tukey's pseudo-values $\widetilde{\theta} _ i = n\widehat{\theta} _ n - (n-1)\widehat{\theta} _ {(-i)}$) satisfies $𝔼[\widehat{\theta}^{\mathrm{jack}}] = \theta _ 0 + n\left(\frac{c _ 1}{n} + \frac{c _ 2}{n^2}\right) - (n-1)\left(\frac{c _ 1}{n-1} + \frac{c _ 2}{(n-1)^2}\right) + O(n^{-3}) = \theta _ 0 - \frac{c _ 2}{n(n-1)} + O(n^{-3}) = \theta _ 0 + O(n^{-2})$, algebraically cancelling the $c _ 1/n$ term.

**Note.** Section 10.1 Introduction. Source passage: Ch_10/Ch_10.md, lines 14-14; manuscript p. 257.

**Note (references).** (1) Quenouille, M. H. (1949): “Approximate tests of correlation in time series,” *Journal of the Royal Statistical Society Series B*, 11, 18-84. · [DOI 10.1111/j.2517-6161.1949.tb00023.x](https://doi.org/10.1111/j.2517-6161.1949.tb00023.x) (2) Quenouille, M. H. (1956): “Notes on bias in estimation,” *Biometrika*, 43, 353-360. · [DOI 10.1093/biomet/43.3-4.353](https://doi.org/10.1093/biomet/43.3-4.353) (3) Tukey, John (1958): “Bias and confidence in not quite large samples,” *Annals of Mathematical Statistics*, 29, 614. · [JSTOR: 2237363](https://www.jstor.org/stable/2237363) (in *Abstracts of Papers*)

---

### Definition (10.1 bootstrap)

**Depends on:** Definition (10.1 resampling)

**Statement.**
The **bootstrap** is the distribution obtained by estimation on samples created by i.i.d. sampling with replacement from the dataset. (There are other variants of bootstrap sampling, including parametric sampling and residual sampling.) The bootstrap is commonly used for variance estimation, confidence interval construction, and hypothesis testing.

**Note (addendum).** Mathematical completion: Well-posedness of the i.i.d. nonparametric bootstrap requires that the sampling units resampled with replacement are at least approximately independent and identically distributed (or independent clusters resampled at the cluster level); if $(Y _ 1, \dots, Y _ n)$ is a strictly stationary dependent time series with nonzero autocovariances $\gamma _ j = \mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-j})$ for $j \ge 1$, naive i.i.d. observation resampling makes $Y _ 1^\ast, \dots, Y _ n^\ast$ conditionally independent with $\mathop{\mathrm{cov}}\nolimits^\ast(Y _ t^\ast, Y _ {t-j}^\ast) = 0$ for $j \neq 0$, so $n\mathop{\mathrm{var}}\nolimits^\ast(\bar{Y}^\ast) = \widehat{\gamma} _ 0 \xrightarrow{p} \gamma _ 0$ fails to capture the long-run variance $\omega^2 = \gamma _ 0 + 2\sum _ {j=1}^\infty \gamma _ j$ whenever $\sum _ {j=1}^\infty \gamma _ j \neq 0$; for weakly dependent time series one must instead use block resampling schemes such as the moving block bootstrap (Künsch (1989, Section 2)) or stationary bootstrap (Politis and Romano (1994, Theorem 1)) with block length $\ell _ n \to \infty$ and $\ell _ n / n \to 0$ (with MSE-optimal variance block rate $\ell _ n \asymp n^{1/3}$).

**Note.** Section 10.1 Introduction. Source passage: Ch_10/Ch_10.md, lines 16-16; manuscript p. 257.

**Note (references).** (1) Künsch, Hans R. (1989): “The jackknife and the bootstrap for general stationary observations,” *The Annals of Statistics*, 17, 1217-1241. · [DOI 10.1214/aos/1176347265](https://doi.org/10.1214/aos/1176347265) (2) Politis, Dimitris N. and Joseph P. Romano (1994): “The stationary bootstrap,” *Journal of the American Statistical Association*, 89, 1303-1313. · [DOI 10.1080/01621459.1994.10476870](https://doi.org/10.1080/01621459.1994.10476870)

---

### Definition (10.1 sub-sampling)

**Depends on:** Definition (10.1 resampling)

**Statement.**
There is a third category of resampling methods known as **sub-sampling** which we will not cover in this textbook. Sub-sampling is the distribution obtained by estimation on sub-samples (sampling without replacement) of the dataset. Sub-sampling can be used for most of same purposes as the bootstrap. See the excellent monograph by Politis, Romano and Wolf (1999).

**Note (addendum).** Mathematical completion: Formally (Politis, Romano, and Wolf (1999, Theorem 2.2.1)), for i.i.d. observations $(Y _ 1, \dots, Y _ n)$, subsampling draws subsets of size $b _ n \lt n$ *without* replacement across the $N _ n = \binom{n}{b _ n}$ subsets (or contiguous blocks of length $b _ n$ for stationary mixing time series) and evaluates the empirical distribution of $a _ {b _ n}(\widehat{\theta} _ {n,b _ n,j} - \widehat{\theta} _ n)$; whenever $b _ n \to \infty$, $b _ n / n \to 0$, $a _ {b _ n}/a _ n \to 0$, and $a _ n(\widehat{\theta} _ n - \theta _ 0) \xrightarrow{d} J(P)$ for any non-degenerate limit law $J(P)$, U-statistic Hoeffding/Bernstein concentration of the $N _ n$ subsample indicators yields conditional consistency at every continuity point of $J(P)$ under minimal weak-convergence assumptions alone, thereby succeeding in non-regular problems—such as extreme order statistics, cube-root $n^{1/3}$ asymptotics, heavy-tailed $\alpha$-stable domains (Athreya (1987)), and boundary parameters (Andrews (2000))—where the $n\text{-out-of-}n$ nonparametric bootstrap is inconsistent, at the cost of a slower finite-sample approximation error governed by $b _ n^{-1/2} + (b _ n/n)^{1/2}$ rather than $n^{-1/2}$.

**Note.** Section 10.1 Introduction. Source passage: Ch_10/Ch_10.md, lines 18-18; manuscript p. 257.

**Note (references).** (1) Andrews, Donald W. K. (2000): “Inconsistency of the bootstrap when a parameter is on the boundary of the parameter space,” *Econometrica*, 68, 399-405. · [DOI 10.1111/1468-0262.00114](https://doi.org/10.1111/1468-0262.00114) (2) Athreya, Krishna B. (1987): “Bootstrap of the mean in the infinite variance case,” *The Annals of Statistics*, 15, 724-731. · [DOI 10.1214/aos/1176350371](https://doi.org/10.1214/aos/1176350371) (3) Politis, Dimitris N., Joseph P. Romano, and Michael Wolf (1999): *Subsampling*, Springer. · [DOI 10.1007/978-1-4612-1554-7](https://doi.org/10.1007/978-1-4612-1554-7)

---

### Definition (10.3 jackknife variance estimator)

**Depends on:** Definition (10.1 jackknife)

**Statement.**
Let $\widehat{\theta}$ be any estimator of a vector-valued parameter $\theta$ which is a function of a random sample of size $n$. Let $𝑽 _ {\widehat{\theta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ be the variance of $\widehat{\theta}$. Define the leave-one-out estimators $\widehat{\theta} _ {(-i)}$ which are computed using the formula for $\widehat{\theta}$ except that observation $i$ is deleted. Tukey's jackknife estimator for $𝑽 _ {\widehat{\theta}}$ is defined as a scale of the sample variance of the leave-one-out estimators:

$$
    \widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}}=\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \qquad (10.1)
$$

where $\bar{\theta}$ is the sample mean of the leave-one-out estimators $\bar{\theta}=n^{-1} \sum _ {i=1}^{n} \widehat{\theta} _ {(-i)}$. For scalar estimators $\widehat{\theta}$ the jackknife standard error is the square root of (10.1): $s _ {\widehat{\theta}}^{\text {jack }}=\sqrt{\widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }}}$.

**Note (addendum).** Mathematical completion: Well-posedness of (10.1) requires $n \ge 2$ and every leave-one-out estimator $\widehat{\theta} _ {(-i)} \in ℝ^q$ ($i = 1, \dots, n$) to exist and be finite, yielding a symmetric positive semidefinite matrix $\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}} \ge 0$ of rank at most $\min(q, n-1)$ since $\sum _ {i=1}^n (\widehat{\theta} _ {(-i)} - \bar{\theta}) = 0$. Crucially, for any scalar statistic $S _ {n-1} = S(Y _ 1, \dots, Y _ {n-1})$ symmetric in its $n-1$ arguments on i.i.d. observations $Y _ 1, \dots, Y _ n$ with $𝔼[S _ {(-i)}^2] \lt \infty$, the Efron–Stein ANOVA variance inequality (Efron and Stein (1981, Theorem 1 and Theorem 2)) proves that the unscaled sum $\sum _ {i=1}^n (S _ {(-i)} - \bar{S})^2$ (Efron and Stein's estimate, i.e. (10.1) without the factor $(n-1)/n$) is conservatively upward biased for $\mathop{\mathrm{var}}\nolimits(S _ {n-1})$: expanding $S _ {(-i)} = \mu + \sum _ {m=1}^{n-1} \sum _ {\vert A\vert=m,\thinspace i \notin A} \alpha _ m(Y _ A)$ in its $L^2(ℙ)$-orthogonal Hoeffding decomposition with centered orthogonal components of variances $\sigma _ m^2 = 𝔼[\alpha _ m^2]$, one has $\mathop{\mathrm{var}}\nolimits(S _ {n-1}) = \sum _ {m=1}^{n-1} \binom{n-1}{m} \sigma _ m^2$, whereas for each subset $A \subset \lbrace1, \dots, n\rbrace$ of size $\vert A\vert = m$ the centered inclusion indicator $\mathbb{1}\lbrace i \notin A\rbrace - \frac{n-m}{n}$ satisfies $\sum _ {i=1}^n \negthinspace\left(\mathbb{1}\lbrace i \notin A\rbrace - \frac{n-m}{n}\right)^2 = (n-m)\frac{m^2}{n^2} + m\frac{(n-m)^2}{n^2} = \frac{m(n-m)}{n}$, so summing over all $\binom{n}{m}$ subsets $A$ and using $\binom{n}{m}\frac{n-m}{n} = \binom{n-1}{m}$ yields $𝔼\negthinspace\left[\sum _ {i=1}^n (S _ {(-i)} - \bar{S})^2\right] = \sum _ {m=1}^{n-1} m \binom{n-1}{m} \sigma _ m^2 \ge \sum _ {m=1}^{n-1} \binom{n-1}{m} \sigma _ m^2 = \mathop{\mathrm{var}}\nolimits(S _ {n-1})$ (and for $S _ n$ at sample size $n$, Efron and Stein (1981, Section 4) show $𝔼[\widehat{V} _ {S _ n}^{\mathrm{jack}}] \ge \mathop{\mathrm{var}}\nolimits(S _ n)$ identically for all Hoeffding U-statistics and up to $O(n^{-2})$ for smooth functionals). By contrast, consistency of the delete-1 jackknife (10.1) requires Hadamard/Fréchet smoothness of $\widehat{\theta} _ n$ and fails for non-smooth statistics such as the sample median $\widehat{\theta} _ n = \mathop{\mathrm{med}}\nolimits(Y _ 1, \dots, Y _ n)$ when $Y _ i$ has positive continuous density $f(\theta _ 0) \gt 0$ (Miller (1974); Efron (1979, Section 5)): for even $n = 2m$, $\widehat{\theta} _ {(-i)} \in \lbrace Y _ {(m)}, Y _ {(m+1)}\rbrace$ takes only *two* values across $i = 1, \dots, n$ depending on whether $Y _ i$ lies below or above the median, separated by the spacing $Y _ {(m+1)} - Y _ {(m)} \approx [n f(\theta _ 0)]^{-1} \cdot \frac{1}{2}\chi _ 2^2$ (an $\mathop{\mathrm{Exp}}\nolimits(1) \stackrel{d}{=} \frac{1}{2}\chi _ 2^2$ spacing), so $n\widehat{V}^{\mathrm{jack}} \xrightarrow{d} [4f(\theta _ 0)^2]^{-1} (\chi _ 2^2 / 2)^2$, a non-degenerate random variable with expectation $2/[4f(\theta _ 0)^2]$ equal to twice the true asymptotic variance $[4f(\theta _ 0)^2]^{-1}$, whereas the $\text{delete-}d$ jackknife with $n^{1/2}/d _ n \to 0$ and $n - d _ n \to \infty$ (Shao and Wu (1989, Theorem 2)) restores consistency.

**Note.** Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 66-72; manuscript p. 258-259.

**Note (references).** (1) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462) (2) Efron, Bradley (1979): “Bootstrap methods: Another look at the jackknife,” *Annals of Statistics*, 7, 1-26. · [DOI 10.1214/aos/1176344552](https://doi.org/10.1214/aos/1176344552) (3) Miller, Rupert G. (1974): “The jackknife: A review,” *Biometrika*, 61, 1-15. · [DOI 10.1093/biomet/61.1.1](https://doi.org/10.1093/biomet/61.1.1) (4) Shao, Jun and C. F. J. Wu (1989): “A general theory for jackknife variance estimation,” *The Annals of Statistics*, 17, 1176-1197. · [DOI 10.1214/aos/1176347263](https://doi.org/10.1214/aos/1176347263)

---

### Result (10.3 jackknife variance of the mean)

**Depends on:** Definition (10.3 jackknife variance estimator)

**Regime.** Random sample, arithmetic mean and leave-one-out means.

**Delivers.** Equality with the conventional variance estimator for the sample mean.

**Statement.**
The jackknife estimate of variance (10.1) is then

$$
    \begin{aligned}
    \widehat{𝑽} _ {\bar{Y}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\frac{1}{n-1}\right)^{2}\left(\bar{Y}-Y _ {i}\right)\left(\bar{Y}-Y _ {i}\right)^{\prime} \cr
    & =\frac{1}{n}\left(\frac{1}{n-1}\right) \sum _ {i=1}^{n}\left(\bar{Y}-Y _ {i}\right)\left(\bar{Y}-Y _ {i}\right)^{\prime}. \qquad (10.3)
    \end{aligned}
$$

This is identical to the conventional estimator for the variance of $\bar{Y}$. Indeed, Tukey proposed the $(n-1) / n$ scaling in (10.1) so that $\widehat{𝑽} _ {\bar{Y}}^{\text {jack }}$ precisely equals the conventional estimator.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}}=\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \qquad (10.1)
$$

**Proof.**
The formula (10.1) is not immediately intuitive so may benefit from some motivation. We start by examining the sample mean $\bar{Y}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}$ for $Y \in ℝ^{m}$. The leave-one-out estimator is

$$
    \bar{Y} _ {(-i)}=\frac{1}{n-1} \sum _ {j \neq i} Y _ {j}=\frac{n}{n-1} \bar{Y}-\frac{1}{n-1} Y _ {i} . \qquad (10.2)
$$

The sample mean of the leave-one-out estimators is

$$
    \frac{1}{n} \sum _ {i=1}^{n} \bar{Y} _ {(-i)}=\frac{n}{n-1} \bar{Y}-\frac{1}{n-1} \bar{Y}=\bar{Y}.
$$

The difference is

$$
    \bar{Y} _ {(-i)}-\bar{Y}=\frac{1}{n-1}\left(\bar{Y}-Y _ {i}\right) .
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.3 jackknife variance of the mean)`): For vector-valued observations $Y _ i \in ℝ^q$ with $n \ge 2$, the algebraic identity $\widehat{𝑽} _ {\bar{Y}}^{\mathrm{jack}} = \frac{1}{n(n-1)}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})'$ holds deterministically for every sample $(Y _ 1, \dots, Y _ n) \in (ℝ^q)^n$ without distributional assumptions because $\bar{Y} _ {(-i)} - \bar{Y} = \frac{1}{n-1}(n\bar{Y} - Y _ i) - \bar{Y} = -\frac{1}{n-1}(Y _ i - \bar{Y})$ implies $\bar{\theta} = \frac{1}{n}\sum _ {i=1}^n \bar{Y} _ {(-i)} = \bar{Y} - \frac{1}{n(n-1)}\sum _ {i=1}^n (Y _ i - \bar{Y}) = \bar{Y}$ and hence $\frac{n-1}{n}\sum _ {i=1}^n (\bar{Y} _ {(-i)} - \bar{\theta})(\bar{Y} _ {(-i)} - \bar{\theta})' = \frac{n-1}{n}\cdot \frac{1}{(n-1)^2}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})' = \frac{1}{n} s _ Y^2$; if in addition $Y _ 1, \dots, Y _ n$ are i.i.d. in $L^2(ℙ)$ with $𝔼[\Vert Y _ i\Vert^2] \lt \infty$ and $\Sigma = \mathop{\mathrm{var}}\nolimits(Y _ i)$, then $𝔼[\widehat{𝑽} _ {\bar{Y}}^{\mathrm{jack}}] = \frac{1}{n}\Sigma = \mathop{\mathrm{var}}\nolimits(\bar{Y})$ exactly in finite samples and $n\widehat{𝑽} _ {\bar{Y}}^{\mathrm{jack}} = s _ Y^2 \xrightarrow{p} \Sigma$ by `Theorem 6.1` (dropping $𝔼[\Vert Y _ i\Vert^2] \lt \infty$, e.g. i.i.d. Cauchy $Y _ i$, leaves the algebraic identity intact while $n\widehat{𝑽} _ {\bar{Y}}^{\mathrm{jack}}$ diverges in probability).

**Note.** The argument is in the running text on working-copy lines 78–94. Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 96-105; proof lines 78-94; manuscript p. 259.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L291-L363)

---

### Result (10.3 jackknife and HC3)

**Depends on:** Definition (10.3 jackknife variance estimator)

**Regime.** Least squares with the indicated leave-one-out fits and leverages.

**Delivers.** Algebraic relation between the jackknife and HC3 covariance estimators.

**Statement.**
The jackknife estimate of variance for $\widehat{\beta}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\beta} _ {(-i)}-\bar{\beta}\right)\left(\widehat{\beta} _ {(-i)}-\bar{\beta}\right)^{\prime} \cr
    & =\frac{n-1}{n}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}-n \widetilde{\mu} \widetilde{\mu}^{\prime}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\frac{n-1}{n} \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3}-(n-1)\left(𝑿^{\prime} 𝑿\right)^{-1} \widetilde{\mu} \widetilde{\mu}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (10.5)
    \end{aligned}
$$

where $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3}$ is the HC3 covariance estimator (4.39) based on prediction errors. The second term in (10.5) is typically quite small since $\widetilde{\mu}$ is typically small in magnitude. Thus $\widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} \simeq \widehat{𝑽} _ {\widehat{\beta}}^{\text {HC3 }}$. Indeed the HC3 estimator was originally motivated as a simplification of the jackknife estimator. This shows that for regression coefficients the jackknife estimator of variance is similar to a conventional robust estimator. This is accomplished without the user "knowing" the form of the asymptotic covariance matrix. This is further confirmation that the jackknife is making a reasonable calculation.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.39)
    \end{aligned}
$$

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (3.43)
$$

**Proof.**
We next examine the case of least squares regression coefficient estimator. Recall from (3.43) that the leave-one-out OLS estimator equals

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (10.4)
$$

where $\widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i}$ and $h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i}$. The sample mean of the leave-one-out estimators is $\bar{\beta}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} \widetilde{\mu}$ where $\widetilde{\mu}=n^{-1} \sum _ {i=1}^{n} X _ {i} \widetilde{e} _ {i}$. Thus $\widehat{\beta} _ {(-i)}-\bar{\beta}=-\left(𝑿^{\prime} 𝑿\right)^{-1}\left(X _ {i} \widetilde{e} _ {i}-\widetilde{\mu}\right)$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.3 jackknife and HC3)`): Existence of every leave-one-out OLS estimator $\widehat{\beta} _ {(-i)} = (𝑿 _ {(-i)}'𝑿 _ {(-i)})^{-1}𝑿 _ {(-i)}'𝒀 _ {(-i)}$ requires both $𝑿'𝑿 \gt 0$ and $h _ {ii} = X _ i'(𝑿'𝑿)^{-1}X _ i \lt 1$ for all $i = 1, \dots, n$ (by the Sherman–Morrison determinant identity $\det(𝑿 _ {(-i)}'𝑿 _ {(-i)}) = \det(𝑿'𝑿)(1 - h _ {ii})$ in `Theorem 3.7`; counterexample: if $X _ i = (0, \dots, 0, 1)'$ is a singleton dummy equal to ${1}$ only for observation $i$, then $h _ {i i} = 1$, $𝑿 _ {(-i)}'𝑿 _ {(-i)}$ is singular, and $\widehat{\beta} _ {(-i)}$ does not exist). Under $𝑿'𝑿 \gt 0$ and $\max _ {1 \le i \le n} h _ {ii} \lt 1$, substituting $\widehat{\beta} _ {(-i)} - \widehat{\beta} = -(𝑿'𝑿)^{-1}X _ i \widetilde{e} _ i$ with $\widetilde{e} _ i = (1 - h _ {ii})^{-1}\widehat{e} _ i$ (`Theorem 3.7`) and $\bar{\beta} - \widehat{\beta} = \frac{1}{n}\sum _ {j=1}^n (\widehat{\beta} _ {(-j)} - \widehat{\beta}) = -(𝑿'𝑿)^{-1}\widetilde{\mu}$ where $\widetilde{\mu} = \frac{1}{n}\sum _ {j=1}^n X _ j\widetilde{e} _ j$ gives $\widehat{\beta} _ {(-i)} - \bar{\beta} = -(𝑿'𝑿)^{-1}(X _ i\widetilde{e} _ i - \widetilde{\mu})$; expanding $\sum _ {i=1}^n (X _ i\widetilde{e} _ i - \widetilde{\mu})(X _ i\widetilde{e} _ i - \widetilde{\mu})' = \sum _ {i=1}^n X _ i X _ i' \widetilde{e} _ i^2 - n\widetilde{\mu}\widetilde{\mu}'$ and multiplying by $\frac{n-1}{n}$ establishes (10.5) identically (MacKinnon and White (1985)), showing in particular the finite-sample Loewner ordering $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}} \le \frac{n-1}{n}\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} \le \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$. To prove asymptotic equivalence $n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}} - n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} \xrightarrow{p} 0$ under `Assumption 7.2` (i.i.d. $(Y _ i, X _ i)$ with $𝔼[Y^4] \lt \infty$, $𝔼[\Vert X\Vert^4] \lt \infty$, $𝑸 _ {XX} = 𝔼[XX'] \gt 0$), apply `Theorem 6.15` to $\Vert X _ i\Vert^4$ to obtain $n^{-1/2}\max _ {1 \le i \le n}\Vert X _ i\Vert^2 \xrightarrow{p} 0$, whence $\max _ {1 \le i \le n} h _ {ii} \le \lambda _ {\min}(n^{-1}𝑿'𝑿)^{-1}(n^{-1}\max _ {1 \le i \le n}\Vert X _ i\Vert^2) = o _ p(n^{-1/2})$; using the OLS normal equations $\sum _ {i=1}^n X _ i\widehat{e} _ i = 0$, rewrite $\widetilde{\mu} = \frac{1}{n}\sum _ {i=1}^n \frac{1}{1-h _ {ii}}X _ i\widehat{e} _ i - \frac{1}{n}\sum _ {i=1}^n X _ i\widehat{e} _ i = \frac{1}{n}\sum _ {i=1}^n \frac{h _ {ii}}{1-h _ {ii}}X _ i\widehat{e} _ i$, so on $\lbrace\max _ i h _ {ii} \le 1/2\rbrace$ we have $\Vert\widetilde{\mu}\Vert \le 2(\max _ {1 \le i \le n} h _ {ii})\frac{1}{n}\sum _ {i=1}^n \Vert X _ i\Vert \vert\widehat{e} _ i\vert = o _ p(n^{-1/2}) O _ p(1) = o _ p(n^{-1/2})$, implying $n(n-1)(𝑿'𝑿)^{-1}\widetilde{\mu}\widetilde{\mu}'(𝑿'𝑿)^{-1} = (1 - n^{-1})(n^{-1}𝑿'𝑿)^{-1}\widetilde{\mu}\widetilde{\mu}'(n^{-1}𝑿'𝑿)^{-1} = O _ p(1) o _ p(1) O _ p(1) = o _ p(1)$, while $n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} - n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \xrightarrow{p} 0$ since $\max _ i \vert(1 - h _ {ii})^{-2} - 1\vert = o _ p(1)$ and `Theorem 7.6` gives $n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \xrightarrow{p} 𝑽 _ \beta$.

**Note.** The argument is in the running text on working-copy lines 107–113. Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 114-124; proof lines 107-113; manuscript p. 259-260.

**Note (references).** (1) MacKinnon, James G. and Halbert White (1985): “Some heteroskedasticity-consistent covariance matrix estimators with improved finite sample properties,” *Journal of Econometrics*, 29, 305-325. · [DOI 10.1016/0304-4076(85)90158-7](https://doi.org/10.1016/0304-4076%2885%2990158-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L476-L864). Also: [`result_10_3_jackknife_hc3_le_scaled`](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L866-L884)

---

### Result (10.3 jackknife for transformed OLS)

**Depends on:** Result (10.3 jackknife and HC3)

**Regime.** Least squares, differentiable function of the coefficient vector and the displayed mean-value approximation.

**Delivers.** Delta-method approximation to the jackknife covariance.

**Statement.**
This shows that the jackknife estimator of variance for $\widehat{\theta}$ is approximately an asymptotic delta-method estimator. While this is an asymptotic approximation, it again shows that the jackknife produces an estimator which is asymptotically similar to one produced by asymptotic methods. This is despite the fact that the jackknife estimator is calculated without reference to asymptotic theory and does not require calculation of the derivatives of $r(\beta)$.

**Referenced equations:**

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (10.4)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.39)
    \end{aligned}
$$

**Proof.**
Third, we examine the jackknife estimator for a function $\widehat{\theta}=r(\widehat{\beta})$ of a least squares estimator. The leave-one-out estimator of $\theta$ is

$$
    \begin{aligned}
    \widehat{\theta} _ {(-i)} & =r\left(\widehat{\beta} _ {(-i)}\right) \cr
    & =r\left(\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i}\right) \cr
    & \simeq \widehat{\theta}-\widehat{𝑹}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} .
    \end{aligned}
$$

The second equality is (10.4). The final approximation is obtained by a mean-value expansion, using $r(\widehat{\beta})=\widehat{\theta}$ and setting $\widehat{𝑹}=(\partial / \partial \beta) r(\widehat{\beta})^{\prime}$. This approximation holds in large samples because $\widehat{\beta} _ {(-i)}$ are uniformly consistent for $\beta$. The jackknife variance estimator for $\widehat{\theta}$ thus equals

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \cr
    & \simeq \frac{n-1}{n} \widehat{𝑹}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}-n \widetilde{\mu} \widetilde{\mu}^{\prime}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{𝑹} \cr
    & =\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} \widehat{𝑹} \cr
    & \simeq \widehat{𝑹}^{\prime} \widetilde{𝑽} _ {\widehat{\beta}} \widehat{𝑹}.
    \end{aligned}
$$

The final line equals a delta-method estimator for the variance of $\widehat{\theta}$ constructed with the covariance estimator (4.39).

**Note (addendum).** Mathematical completion (valid proof of `Result (10.3 jackknife for transformed OLS)`): Rigorous justification of the uniform remainder in $\widehat{\theta} _ {(-i)} \simeq \widehat{\theta} + 𝑹'(\widehat{\beta} _ {(-i)} - \widehat{\beta})$ across all $i = 1, \dots, n$ simultaneously under `Assumption 7.2` and `Assumption 7.3` (strengthened slightly so $r : ℝ^k \to ℝ^q$ is $C^1$ on an open neighborhood $U$ of the true $\beta$) proceeds as follows: first, $\max _ {1 \le i \le n} \Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert \le \Vert(n^{-1}𝑿'𝑿)^{-1}\Vert (1 - \max _ i h _ {ii})^{-1} n^{-1} \max _ {1 \le i \le n} (\Vert X _ i\Vert \vert\widehat{e} _ i\vert)$; since $𝔼[\Vert X _ i\Vert^4] \lt \infty$ and $𝔼[e _ i^4] \lt \infty$, Cauchy–Schwarz gives $𝔼[\Vert X _ i\Vert^2 e _ i^2] \lt \infty$, so `Theorem 6.15` yields $n^{-1/2}\max _ i (\Vert X _ i\Vert \vert e _ i\vert) \xrightarrow{p} 0$ and $n^{-1/2}\max _ i \Vert X _ i\Vert^2 \xrightarrow{p} 0$, whence $\max _ {1 \le i \le n}\Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert = o _ p(n^{-1/2})$. Consequently, with probability approaching ${1}$, $\widehat{\beta}$ and all $\widehat{\beta} _ {(-i)}$ lie in a compact ball $B(\beta, \delta) \subset U$ on which $𝑹(b) = \frac{\partial}{\partial b} r(b)'$ is uniformly continuous. Applying the componentwise Mean Value Theorem to $r _ j(\widehat{\beta} _ {(-i)}) - r _ j(\widehat{\beta}) = \nabla r _ j(\zeta _ {ij})'(\widehat{\beta} _ {(-i)} - \widehat{\beta})$ gives $\widehat{\theta} _ {(-i)} - \widehat{\theta} = \widehat{𝑹}'(\widehat{\beta} _ {(-i)} - \widehat{\beta}) + d _ i$ where $\widehat{𝑹} = 𝑹(\widehat{\beta})$ and $\Vert d _ i\Vert \le \Delta _ n \Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert$ with $\Delta _ n = \max _ {1 \le i \le n} \sup _ {\zeta \in [\widehat{\beta}, \widehat{\beta} _ {(-i)}]} \Vert 𝑹(\zeta) - 𝑹(\widehat{\beta})\Vert = o _ p(1)$. Letting $u _ i = \widehat{\beta} _ {(-i)} - \bar{\beta}$ and $\bar{d} = n^{-1}\sum _ {i=1}^n d _ i$, we have $\sum _ {i=1}^n \Vert d _ i - \bar{d}\Vert^2 \le \sum _ {i=1}^n \Vert d _ i\Vert^2 \le \Delta _ n^2 \sum _ {i=1}^n \Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert^2$; since $\frac{n-1}{n}\sum _ {i=1}^n \Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert^2 = \mathop{\mathrm{tr}}\nolimits(\frac{n-1}{n}\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}) = O _ p(n^{-1})$, it follows that $n\frac{n-1}{n}\sum _ {i=1}^n \Vert d _ i - \bar{d}\Vert^2 = o _ p(1) O _ p(1) = o _ p(1)$, and Cauchy–Schwarz on the cross-terms proves $n\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}} = \widehat{𝑹}'(n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}})\widehat{𝑹} + o _ p(1) \xrightarrow{p} 𝑹'𝑽 _ \beta 𝑹 = 𝑽 _ \theta$ (Shao and Tu (1995, Theorem 2.3)).

**Note.** The argument is in the running text on working-copy lines 126–147. Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 148-148; proof lines 126-147; manuscript p. 260.

**Note (references).** (1) Shao, Jun and Dongsheng Tu (1995): *The Jackknife and Bootstrap*, Springer. · [DOI 10.1007/978-1-4612-0795-5](https://doi.org/10.1007/978-1-4612-0795-5)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L1095-L1473)

---

### Result (10.3 smooth functions of sample means)

**Depends on:** Definition (10.3 jackknife variance estimator), Result (10.3 jackknife variance of the mean)

**Regime.** Random sample, smooth function of a sample mean and first-order expansion.

**Delivers.** Approximate equality of the jackknife and delta-method variance estimators.

**Statement.**
Thus $\widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }}$ is approximately the delta-method estimator. Once again, we see that the jackknife estimator automatically calculates what is effectively the delta-method variance estimator, but without requiring the user to explicitly calculate the derivative of $g(x)$.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}}=\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \qquad (10.1)
$$

$$
    \bar{Y} _ {(-i)}=\frac{1}{n-1} \sum _ {j \neq i} Y _ {j}=\frac{n}{n-1} \bar{Y}-\frac{1}{n-1} Y _ {i} . \qquad (10.2)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\bar{Y}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\frac{1}{n-1}\right)^{2}\left(\bar{Y}-Y _ {i}\right)\left(\bar{Y}-Y _ {i}\right)^{\prime} \cr
    & =\frac{1}{n}\left(\frac{1}{n-1}\right) \sum _ {i=1}^{n}\left(\bar{Y}-Y _ {i}\right)\left(\bar{Y}-Y _ {i}\right)^{\prime}. \qquad (10.3)
    \end{aligned}
$$

**Proof.**
This argument extends directly to any "smooth function" estimator. Most of the estimators discussed so far in this textbook take the form $\widehat{\theta}=g(\bar{W})$ where $\bar{W}=n^{-1} \sum _ {i=1}^{n} W _ {i}$ and $W _ {i}$ is some vector-valued function of the data. For any such estimator $\widehat{\theta}$ the leave-one-out estimator equals $\widehat{\theta} _ {(-i)}=g\left(\bar{W} _ {(-i)}\right)$ and its jackknife estimator of variance is (10.1). Using (10.2) and a mean-value expansion we have the large-sample approximation

$$
    \begin{aligned}
    \widehat{\theta} _ {(-i)} & =g\left(\bar{W} _ {(-i)}\right) \cr
    & =g\left(\frac{n}{n-1} \bar{W}-\frac{1}{n-1} W _ {i}\right) \cr
    & \simeq g(\bar{W})-\frac{1}{n-1} 𝑮(\bar{W})^{\prime} W _ {i}
    \end{aligned}
$$

where $𝑮(x)=(\partial / \partial x) g(x)^{\prime}$. Thus

$$
    \widehat{\theta} _ {(-i)}-\bar{\theta} \simeq-\frac{1}{n-1} 𝑮(\bar{W})^{\prime}\left(W _ {i}-\bar{W}\right)
$$

and the jackknife estimator of the variance of $\widehat{\theta}$ approximately equals

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\widehat{\theta} _ {(\cdot)}\right)\left(\widehat{\theta} _ {(-i)}-\widehat{\theta} _ {(\cdot)}\right)^{\prime} \cr
    & \simeq \frac{n-1}{n} 𝑮(\bar{W})^{\prime}\left(\frac{1}{(n-1)^{2}} \sum _ {i=1}^{n}\left(W _ {i}-\bar{W}\right)\left(W _ {i}-\bar{W}\right)^{\prime}\right) 𝑮(\bar{W}) \cr
    & =𝑮(\bar{W})^{\prime} \widehat{𝑽} _ {\bar{W}}^{\text {jack }} 𝑮(\bar{W})
    \end{aligned}
$$

where $\widehat{𝑽} _ {\bar{W}}^{\text {jack }}$ as defined in (10.3) is the conventional (and jackknife) estimator for the variance of $\bar{W}$.

**Note (printed slip).** The third line of the mean-value expansion of $\widehat{\theta} _ {(-i)}$ prints $g(\bar{W})-\frac{1}{n-1} 𝑮(\bar{W})^{\prime} W _ {i}$. Since $\frac{n}{n-1} \bar{W}-\frac{1}{n-1} W _ {i}=\bar{W}-\frac{1}{n-1}\left(W _ {i}-\bar{W}\right)$, the expansion is $g(\bar{W})-\frac{1}{n-1} 𝑮(\bar{W})^{\prime}\left(W _ {i}-\bar{W}\right)$. The omitted term is the same for every $i$, so the next display, for $\widehat{\theta} _ {(-i)}-\bar{\theta}$, is correct as printed.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.3 smooth functions of sample means)`): Let $W _ 1, \dots, W _ n \in ℝ^m$ be i.i.d. with $𝔼[\Vert W _ i\Vert^2] \lt \infty$, $\mu = 𝔼[W _ i]$, and $\Sigma = \mathop{\mathrm{var}}\nolimits(W _ i)$, and let $g : U \to ℝ^q$ be continuously differentiable ($C^1$) on an open neighborhood $U \subset ℝ^m$ of $\mu$ with Jacobian $𝑮(w) = \frac{\partial}{\partial w} g(w)' \in ℝ^{m \times q}$ (extending $g(\bar{W} _ {(-i)})$ measurably on the vanishing-probability event $\lbrace\bar{W} _ {(-i)} \notin U\rbrace$). Since $\bar{W} _ {(-i)} - \bar{W} = -\frac{1}{n-1}(W _ i - \bar{W})$, `Theorem 6.15` applied to the integrable sequence $\Vert W _ i - \mu\Vert^2$ gives $\max _ {1 \le i \le n} \Vert\bar{W} _ {(-i)} - \bar{W}\Vert \le \frac{1}{n-1}(\max _ {1 \le i \le n}\Vert W _ i - \mu\Vert + \Vert\bar{W} - \mu\Vert) = o _ p(n^{-1/2}) + O _ p(n^{-1}) = o _ p(n^{-1/2})$, while $\bar{W} \xrightarrow{p} \mu$ by `Theorem 6.1`; hence $ℙ(\lbrace\bar{W}\rbrace \cup \lbrace\bar{W} _ {(-i)} : 1 \le i \le n\rbrace \subset B(\mu, \delta)) \to 1$ for any closed ball $B(\mu, \delta) \subset U$. On this event, componentwise Mean Value Theorem expansion yields $\widehat{\theta} _ {(-i)} - \widehat{\theta} = -\frac{1}{n-1}𝑮(\bar{W})'(W _ i - \bar{W}) + r _ i$ where $\Vert r _ i\Vert \le \frac{\omega _ n}{n-1}\Vert W _ i - \bar{W}\Vert$ and $\omega _ n = \max _ {1 \le i \le n} \sup _ {\zeta \in [\bar{W}, \bar{W} _ {(-i)}]} \Vert 𝑮(\zeta) - 𝑮(\bar{W})\Vert \xrightarrow{p} 0$ by continuity of $𝑮$ at $\mu$. Because $\sum _ {i=1}^n (W _ i - \bar{W}) = 0$, the linear part averages to zero, so $\widehat{\theta} _ {(-i)} - \bar{\theta} = -\frac{1}{n-1}𝑮(\bar{W})'(W _ i - \bar{W}) + (r _ i - \bar{r})$ with $n\frac{n-1}{n}\sum _ {i=1}^n \Vert r _ i - \bar{r}\Vert^2 \le \frac{\omega _ n^2}{n-1}\sum _ {i=1}^n \Vert W _ i - \bar{W}\Vert^2 = o _ p(1) O _ p(1) = o _ p(1)$; Cauchy–Schwarz then yields $n\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}} = 𝑮(\bar{W})'\negthinspace\left(\frac{1}{n-1}\sum _ {i=1}^n (W _ i - \bar{W})(W _ i - \bar{W})'\right)\negthinspace 𝑮(\bar{W}) + o _ p(1) \xrightarrow{p} 𝑮(\mu)'\Sigma 𝑮(\mu)$ by `Theorem 6.1` and `Theorem 6.6` (Shao and Wu (1989, Theorem 1)). Notice that $C^1$ regularity of $g$ at $\mu$ is indispensable: if $g(w) = \vert w\vert$ at $\mu = 0$ with $\mathop{\mathrm{var}}\nolimits(W _ i) = \sigma^2 \gt 0$, then with probability approaching one every $\bar{W} _ {(-i)}$ has the sign of $\bar{W}$ (because $\max _ {1 \le i \le n}\vert\bar{W} _ {(-i)} - \bar{W}\vert = o _ p(n^{-1/2})$ while $\sqrt{n}\thinspace\bar{W} \xrightarrow{d} \mathrm{N}(0, \sigma^2){}$), so on that event $n\widehat{V}^{\mathrm{jack}} = \frac{1}{n-1}\sum _ {i=1}^n (W _ i - \bar{W})^2 \xrightarrow{p} \sigma^2$, whereas $\sqrt{n}\thinspace\vert\bar{W}\vert \xrightarrow{d} \vert\mathrm{N}(0, \sigma^2)\vert$ has variance $\sigma^2(1 - 2/\pi)$: the jackknife converges to the wrong constant.

**Note.** The argument is in the running text on working-copy lines 150–176. Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 177-177; proof lines 150-176; manuscript p. 261.

**Note (references).** (1) Shao, Jun and C. F. J. Wu (1989): “A general theory for jackknife variance estimation,” *The Annals of Statistics*, 17, 1176-1197. · [DOI 10.1214/aos/1176347263](https://doi.org/10.1214/aos/1176347263)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L1475-L1765)

---

### Definition (10.5 cluster-robust jackknife variance)

**Depends on:** Definition (10.1 jackknife)

**Statement.**
In Section 4.21 we introduced the clustered regression model, cluster-robust variance estimators, and cluster-robust standard errors. Jackknife variance estimation can also be used for clustered samples but with some natural modifications. Recall that the least squares estimator in the clustered sample context can be written as

$$
    \widehat{\beta}=\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒀 _ {g}\right)
$$

where $g=1, \ldots, G$ indexes the cluster. Instead of leave-one-out estimators, it is natural to use delete-cluster estimators, which delete one cluster at a time. They take the form (4.58):

$$
    \widehat{\beta} _ {(-g)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿 _ {g}^{\prime} \widetilde{𝒆} _ {g}
$$

where

$$
    \begin{aligned}
    & \widetilde{𝒆} _ {g}=\left(𝑰 _ {n _ {g}}-𝑿 _ {g}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿 _ {g}^{\prime}\right)^{-1} \widehat{𝒆} _ {g} \cr
    & \widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta} .
    \end{aligned}
$$

The delete-cluster jackknife estimator of the variance of $\widehat{\beta}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} & =\frac{G-1}{G} \sum _ {g=1}^{G}\left(\widehat{\beta} _ {(-g)}-\bar{\beta}\right)\left(\widehat{\beta} _ {(-g)}-\bar{\beta}\right)^{\prime} \cr
    \bar{\beta} & =\frac{1}{G} \sum _ {g=1}^{G} \widehat{\beta} _ {(-g)} .
    \end{aligned}
$$

We call $\widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }}$ a **cluster-robust jackknife estimator of variance**.

**Referenced equations:**

$$
    \widehat{\beta} _ {(-g)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿 _ {g}^{\prime} \widetilde{𝒆} _ {g} . \qquad (4.58)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the delete-cluster jackknife variance estimator requires $G \ge 2$ mutually independent clusters and existence of every leave-one-cluster-out estimator $\widehat{\theta} _ {(-g)} \in ℝ^q$ ($g = 1, \dots, G$); for clustered OLS $\widehat{\beta} _ {(-g)} = (𝑿 _ {(-g)}'𝑿 _ {(-g)})^{-1}𝑿 _ {(-g)}'𝒀 _ {(-g)}$, the Woodbury determinant identity $\det(𝑿 _ {(-g)}'𝑿 _ {(-g)}) = \det(𝑿'𝑿)\det(𝑰 _ {n _ g} - 𝑯 _ {gg})$ with cluster leverage block $𝑯 _ {g g} = 𝑿 _ g(𝑿'𝑿)^{-1}𝑿 _ g'$ (`Result (4.21 leave-one-cluster-out identities)`) shows that $\widehat{\beta} _ {(-g)}$ exists for all $g = 1, \dots, G$ iff $𝑿'𝑿 \gt 0$ and $\lambda _ {\max}(𝑯 _ {gg}) \lt 1$ for every $g = 1, \dots, G$, which fails whenever a regressor is supported exclusively inside a single cluster (e.g. treatment assigned to only one cluster, `Example (4.22 single treated cluster)`, or cluster-specific fixed effects not absorbed prior to checking invertibility).

**Note.** Section 10.5 Jackknife for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 228-258; manuscript p. 262-263.

---

[Next part](part_02.md)
