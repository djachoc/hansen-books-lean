[Probability and Statistics: records](../README.md) / [`ch06`](../ch06.md) / part 2 of 3

### Definition (6.13 variance estimator with known mean)

**Depends on:** Definition 6.7, Definition (6.9 population mean and variance)

**Statement.**
Define

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2},
$$

the estimator we would use if $\mu$ were known.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$. Note that $\widetilde{\sigma}^{2} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2}$ is a bona fide statistic (`Definition 6.5`) only in models where $\mu \in ℝ$ is a known constant; when $\mu = 𝔼 _ {F}[X]$ is unknown, $\widetilde{\sigma}^{2}$ is an unobservable auxiliary random variable (the intercept-only counterpart of the infeasible error-variance average in `hansen_2022_econometrics :: Result (3.13 feasible and infeasible error variance comparison)`).

**Note.** Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 463-469; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (6.13 unbiased variance estimator with known mean)

**Depends on:** Definition (6.13 variance estimator with known mean), Theorem 6.1

**Regime.** i.i.d. observations with known mean and finite variance.

**Delivers.** Unbiasedness of the average squared deviation from the population mean.

**Statement.**
Thus $\widetilde{\sigma}^{2}$ is unbiased for $\sigma^{2}$.

**Proof.**
This is a sample average of the i.i.d. variables $\left(X _ {i}-\mu\right)^{2}$. Hence it has expectation

$$
    𝔼\left[\widetilde{\sigma}^{2}\right]=𝔼\left[\left(X _ {i}-\mu\right)^{2}\right]=\sigma^{2} .
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and identically distributed observations with $𝔼[X^{2}] \lt \infty$, which ensures $\mu = 𝔼[X] \in ℝ$ is finite and $(X _ {i} - \mu)^{2} \in L^{1}(ℙ)$ with $𝔼[(X _ {i} - \mu)^{2}] = \sigma^{2} \lt \infty$; by `Result (6.2 transformations of an i.i.d. sample)` and Theorem 6.1 (or finite-sum linearity in Bass (2024, Theorem 7.4) without needing mutual independence), $𝔼[\widetilde{\sigma}^{2}] = \sigma^{2}$ (moreover, under $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \sigma^{2})$ with *known* $\mu$, $\widetilde{\sigma}^{2}$ attains the Cramér-Rao lower bound $2\sigma^{4}/n$ of Theorem 10.6 and `hansen_2022_econometrics :: Result (5.14 Cramér-Rao lower bound)`).

**Note.** The text identifies an i.i.d. average and computes its expectation. Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 476-476; proof lines 470-474; manuscript p. 139.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L72-L93)

---

### Result (6.13 decomposition of the sample variance)

**Depends on:** Definition (6.7 plug-in variance and standard deviation), Definition (6.13 variance estimator with known mean), Exercise 6.8

**Regime.** Deterministic identity for sample and population centering, no moment condition in the algebra.

**Delivers.** Exact adjustment for estimating the mean.

**Statement.**
Next, we introduce an algebraic trick. Rewrite the expression for $\widehat{\sigma}^{2}$ as

$$
    \begin{aligned}
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)\right)^{2} \cr
    & =\widetilde{\sigma}^{2}-\left(\bar{X} _ {n}-\mu\right)^{2}
    \end{aligned}
    \qquad (6.1)
$$

(see Exercise 6.8). This shows that the sample variance estimator equals the idealized estimator minus an adjustment for estimation of $\mu$.

**Proof.** Not proved in source. The book says: "(see Exercise 6.8)."

**Note (addendum).** Mathematical completion (omitted proof of `Result (6.13 decomposition of the sample variance)`): Equation (6.1) holds deterministically for every integer $n \ge 1$, every tuple $(X _ {1}, \dots, X _ {n}) \in ℝ^{n}$, and every real scalar $\mu \in ℝ$ (requiring no randomness or moment conditions, and making Theorems 6.8, 6.9, 6.12, and 6.13 independent of unsolved Exercise 6.8; compare the regression residual decomposition in `hansen_2022_econometrics :: Result (3.13 feasible and infeasible error variance comparison)` and `hansen_2022_econometrics :: Result (4.11 bias of the residual variance estimator)`). Writing $X _ {i} - \bar{X} _ {n} = (X _ {i} - \mu) - (\bar{X} _ {n} - \mu)$ and noting $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu) = \bar{X} _ {n} - \mu$, expanding the square gives $\widehat{\sigma}^{2}$ ${} = \frac{1}{n}\sum _ {i=1}^{n}((X _ {i} - \mu) - (\bar{X} _ {n} - \mu))^{2}$ ${} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} - 2(\bar{X} _ {n} - \mu)\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu) + (\bar{X} _ {n} - \mu)^{2}$ ${} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} - (\bar{X} _ {n} - \mu)^{2}$ ${} = \widetilde{\sigma}^{2} - (\bar{X} _ {n} - \mu)^{2}$. (In $ℝ^{m}$, the identical outer-product expansion yields $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)(X _ {i} - \mu)^{\prime} - (\bar{X} _ {n} - \mu)(\bar{X} _ {n} - \mu)^{\prime}$.)

**Note.** The book defers the algebra to Exercise 6.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 478-488; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L135-L141)

---

### Theorem 6.8

**Depends on:** Result (6.13 decomposition of the sample variance), Result (6.13 unbiased variance estimator with known mean), Theorem 6.3, Theorem 6.1

**Regime.** i.i.d. observations with finite second moment.

**Delivers.** Expectation and downward bias of the plug-in sample variance.

**Statement.**
**Theorem 6.8** If $𝔼\left[X^{2}\right]\lt\infty$ then $𝔼\left[\widehat{\sigma}^{2}\right]=\left(1-\frac{1}{n}\right) \sigma^{2}$.

**Proof.**
We can see immediately that $\widehat{\sigma}^{2}$ is biased towards zero.
Furthermore we can calculate the exact bias. Since $𝔼\left[\widetilde{\sigma}^{2}\right]=\sigma^{2}$ and $𝔼\left[\left(\bar{X} _ {n}-\mu\right)^{2}\right]=\sigma^{2} / n$ we find the following.

$$
    𝔼\left[\widehat{\sigma}^{2}\right]=\sigma^{2}-\frac{\sigma^{2}}{n}=\left(1-\frac{1}{n}\right) \sigma^{2}\lt\sigma^{2} .
$$

**Note (addendum).** Mathematical completion: Holds for every $n \ge 1$ and any pairwise uncorrelated observations $X _ {1}, \dots, X _ {n}$ with common mean $\mu$ and common finite variance $\sigma^{2} \lt \infty$ (at $n = 1$, $\widehat{\sigma}^{2} = 0$ identically and $(1 - \frac{1}{1})\sigma^{2} = 0$; this is the $k = 1$ intercept case of $𝔼[\widehat{\sigma}^{2} \mid 𝑿] = (1 - \frac{k}{n})\sigma^{2}$ in `hansen_2022_econometrics :: Result (4.11 bias of the residual variance estimator)`). Note that the strict inequality $(1 - \frac{1}{n})\sigma^{2} \lt \sigma^{2}$ printed at the end of the proof holds if and only if $\sigma^{2} \gt 0$: when $\sigma^{2} = 0$ ($X = \mu$ a.s.), $\widehat{\sigma}^{2} = 0$ a.s. and $𝔼[\widehat{\sigma}^{2}] = 0 = \sigma^{2}$ is unbiased. Notice also the finite-sample bias-variance tradeoff (Theorem 6.5): under $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \sigma^{2})$ ($n \ge 2$, Theorem 6.12), $\mathop{\mathrm{mse}}\nolimits[\widehat{\sigma}^{2}] = \frac{2(n - 1)}{n^{2}}\sigma^{4} + \frac{1}{n^{2}}\sigma^{4} = \frac{2n - 1}{n^{2}}\sigma^{4} \lt \frac{2}{n - 1}\sigma^{4} = \mathop{\mathrm{mse}}\nolimits[s^{2}]$, and among all scale multiples $c\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ the unique MSE minimizer is $c = \frac{1}{n + 1}$ with MSE $\frac{2}{n + 1}\sigma^{4}$.

**Note.** Immediately before the theorem, the book takes expectations in the decomposition. The variance decomposition used in this calculation is tied to Exercise 6.8, which is UNVERIFIED as a posed exercise. Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 496-496; proof lines 489-494; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L150-L171). Also: [`theorem_6_8_uncorrelated`](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L636-L666)

---

### Definition (6.13 bias-corrected variance estimator)

**Depends on:** Definition (6.7 plug-in variance and standard deviation)

**Statement.**
We define

$$
    s^{2}=\frac{n}{n-1} \widehat{\sigma}^{2}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2} .
$$

It is common to call $s^{2}$ the **bias-corrected variance estimator**.

**Note (addendum).** Mathematical completion: Well-definedness of $s^{2} = \frac{1}{n - 1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ requires $n \ge 2$ (companion `hansen_2022_econometrics :: Definition (4.11 bias-corrected error variance estimator)`, where $k$ regressors require $n \gt k$); at $n = 1$, both numerator and denominator vanish (${0}/0$). Fundamentally, when $n = 1$ no unbiased estimator $g(X _ {1})$ of $\sigma^{2}$ exists over $\lbrace F : 𝔼 _ {F}[X^{2}] \lt \infty\rbrace$, because testing point-mass laws $F = \delta _ {\mu}$ forces $g(\mu) = \sigma^{2}(\delta _ {\mu}) = 0$ for every $\mu \in ℝ$, hence $𝔼 _ {F}[g(X _ {1})] = 0 \ne \sigma^{2}(F)$ whenever $\sigma^{2}(F) \gt 0$ (reflecting Lee (1990, Theorem 1.1.1): $\sigma^{2}(F) = \iint \frac{1}{2}(x _ {1} - x _ {2})^{2}\thinspace dF(x _ {1})\thinspace dF(x _ {2})$ has degree ${2 \gt 1}$).

**Note.** Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 501-505, 508-508; manuscript p. 139-140.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lee, A. J. (1990): *U-Statistics: Theory and Practice*, Marcel Dekker. · [ISBN 0-8247-8253-4](https://openlibrary.org/isbn/0824782534)

---

### Theorem 6.9

**Depends on:** Definition (6.13 bias-corrected variance estimator), Theorem 6.8

**Regime.** i.i.d. observations with finite second moment, bias-corrected sample variance.

**Delivers.** Unbiasedness of the bias-corrected sample variance.

**Statement.**
**Theorem 6.9** If $𝔼\left[X^{2}\right]\lt\infty$ then $𝔼\left[s^{2}\right]=\sigma^{2}$ so $s^{2}$ is unbiased for $\sigma^{2}$.

**Proof.**
Since $\widehat{\sigma}^{2}$ is proportionately biased it can be corrected by rescaling.
We define

$$
    s^{2}=\frac{n}{n-1} \widehat{\sigma}^{2}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2} .
$$

It is straightforward to see that $s^{2}$ is unbiased for $\sigma^{2}$.

**Note (addendum).** Mathematical completion: Omitted hypothesis: requires $n \ge 2$ (at $n = 1$, $s^{2} = \frac{1}{1 - 1}\sum _ {i=1}^{1}(X _ {i} - \bar{X} _ {1})^{2} = 0/0$ is undefined, and under the formal convention ${0}/0 = 0$ one gets $𝔼[s^{2}] = 0 \ne \sigma^{2}$ whenever $\sigma^{2} \gt 0$). Three key structural and moment derivations complete Theorem 6.9: (1) *Unbiasedness*: For $n \ge 2$ and pairwise uncorrelated equal-mean, equal-variance observations with $𝔼[X^{2}] \lt \infty$, Theorem 6.8 and Theorem 6.2 give $𝔼[s^{2}] = \frac{n}{n - 1}𝔼[\widehat{\sigma}^{2}] = \frac{n}{n - 1}\frac{n - 1}{n}\sigma^{2} = \sigma^{2}$ (companion `hansen_2022_econometrics :: Result (4.11 unbiasedness of the bias-corrected variance estimator)`). (2) *Order-*${2}$ *U-statistic identity and UMVUE optimality*: For every $(X _ {1}, \dots, X _ {n}) \in ℝ^{n}$ ($n \ge 2$), expanding $\sum _ {i=1}^{n}\sum _ {j=1}^{n}(X _ {i} - X _ {j})^{2} = \sum _ {i=1}^{n}\sum _ {j=1}^{n}((X _ {i} - \bar{X} _ {n}) - (X _ {j} - \bar{X} _ {n}))^{2} = 2n\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ yields $s^{2} = \frac{1}{n(n - 1)}\sum _ {1 \le i \lt j \le n}(X _ {i} - X _ {j})^{2} = \binom{n}{2}^{-1}\sum _ {1 \le i \lt j \le n}h(X _ {i}, X _ {j})$ with symmetric $\text{degree-}{2}$ kernel $h(x _ {1}, x _ {2}) = \frac{1}{2}(x _ {1} - x _ {2})^{2}$ (Hoeffding (1948); van der Vaart (1998, Example 12.2)). Consequently, by Halmos (1946, Theorem 5) and Lee (1990, Theorem 1.1.3), $s^{2}$ is the unique symmetric unbiased estimator and the *uniformly minimum-variance unbiased estimator* (UMVUE) of $\sigma^{2}$ across $ℱ _ {4} = \lbrace F : 𝔼 _ {F}[X^{4}] \lt \infty\rbrace$ (and under normality $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \sigma^{2})$, $s^{2}$ is UMVUE by Lehmann and Scheffé (1950, Theorem 3.1) with variance $\frac{2\sigma^{4}}{n - 1} \gt \frac{2\sigma^{4}}{n}$, strictly exceeding the Cramér-Rao bound as shown in `hansen_2022_econometrics :: Result (5.14 inefficiency of the unbiased variance estimator)`). (3) *Exact third- and fourth-moment sampling formulas*: Under i.i.d. sampling ($n \ge 2$, $Y _ {i} := X _ {i} - \mu$), $𝔼\vert X\vert^{3} \lt \infty$ gives $\mathop{\mathrm{cov}}\nolimits(\bar{X} _ {n}, s^{2}) = \frac{1}{n(n - 1)}𝔼[(\sum _ {k=1}^{n}Y _ {k})(\sum _ {i=1}^{n}Y _ {i}^{2} - n\bar{Y} _ {n}^{2})] = \frac{1}{n(n - 1)}(n\mu _ {3} - n\frac{\mu _ {3}}{n}) = \frac{\mu _ {3}}{n}$ (using `Result (6.17 third moment of the normalized sample mean)`), while under $𝔼[X^{4}] \lt \infty$, the U-statistic kernel projections $h _ {1}(x _ {1}) = 𝔼[h(x _ {1}, X _ {2})] - \sigma^{2} = \frac{1}{2}((x _ {1} - \mu)^{2} - \sigma^{2})$ and $h(X _ {1}, X _ {2}) = \frac{1}{2}(Y _ {1} - Y _ {2})^{2}$ have variances $\zeta _ {1} = \mathop{\mathrm{var}}\nolimits[h _ {1}(X _ {1})] = \frac{1}{4}(\mu _ {4} - \sigma^{4})$ and $\zeta _ {2} = \frac{1}{4}𝔼[(Y _ {1} - Y _ {2})^{4}] - \sigma^{4} = \frac{1}{4}(2\mu _ {4} + 6\sigma^{4}) - \sigma^{4} = \frac{1}{2}(\mu _ {4} + \sigma^{4})$, so Hoeffding's exact U-statistic variance formula (Hoeffding (1948); Lee (1990, Theorem 1.3.3); van der Vaart (1998, Theorem 12.3)) yields $\mathop{\mathrm{var}}\nolimits[s^{2}] = \binom{n}{2}^{-1}(2(n - 2)\zeta _ {1} + \zeta _ {2}) = \frac{2}{n(n - 1)}(\frac{n - 2}{2}(\mu _ {4} - \sigma^{4}) + \frac{1}{2}(\mu _ {4} + \sigma^{4})) = \frac{1}{n}(\mu _ {4} - \frac{n - 3}{n - 1}\sigma^{4}) = \frac{\mu _ {4} - \sigma^{4}}{n} + \frac{2\sigma^{4}}{n(n - 1)} \ge \frac{2\sigma^{4}}{n(n - 1)}$.

**Note.** The paragraph across folios 139–140 uses the rescaling displayed in the definition of the bias-corrected estimator to establish unbiasedness. The bias calculation in Theorem 6.8 uses the identity posed in Exercise 6.8, which is UNVERIFIED as a posed exercise. Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 510-510; proof lines 500-505, 507-507; manuscript p. 140.

**Note (references).** (1) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Hoeffding, Wassily (1948): “A class of statistics with asymptotically normal distribution,” *The Annals of Mathematical Statistics*, 19, 293-325. · [DOI 10.1214/aoms/1177730196](https://doi.org/10.1214/aoms/1177730196) (4) Lee, A. J. (1990): *U-Statistics: Theory and Practice*, Marcel Dekker. · [ISBN 0-8247-8253-4](https://openlibrary.org/isbn/0824782534) (5) Lehmann, Erich L. and Henry Scheffé (1950): “Completeness, similar regions, and unbiased estimation: Part I,” *Sankhyā*, 10, 305-340. · [JSTOR 25048038](https://www.jstor.org/stable/25048038) (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L173-L191). Also: [`theorem_6_9_uncorrelated`](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L668-L688)

---

### Definition 6.11

**Depends on:** Definition (6.10 sampling variance), Definition 6.6

**Statement.**
**Definition 6.11** A **standard error** $s(\widehat{\theta})=\widehat{V}^{1 / 2}$ for an estimator $\widehat{\theta}$ of a parameter $\theta$ is the square root of an estimator $\widehat{V}$ of $V=\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$.

**Note (addendum).** Mathematical completion: Well-definedness of $s(\widehat{\theta}) = \widehat{V}^{1/2} \in [0, \infty)$ requires $𝔼[\widehat{\theta}^{2}] \lt \infty$ (so $V = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \lt \infty$ exists) and nonnegativity $\widehat{V} \ge 0$ almost surely so the real square root is defined (companion `hansen_2022_econometrics :: Result (4.15 coefficient standard errors)`).

**Note.** Section 6.14 Standard Error. Source passage: Ch_06/Ch_06.md, lines 530-530; manuscript p. 140.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (6.14 standard error of the sample mean)

**Depends on:** Theorem 6.3, Theorem 6.9, Definition 6.11, Definition (6.13 bias-corrected variance estimator)

**Regime.** i.i.d. observations with finite variance, using the bias-corrected sample variance.

**Delivers.** Estimated standard error of the mean and an unbiased estimator of its sampling variance.

**Statement.**
The standard error for $\bar{X} _ {n}$ is the square root of this estimator, or

$$
    s\left(\bar{X} _ {n}\right)=\frac{s}{\sqrt{n}} .
$$

**Proof.**
For the estimator $\bar{X} _ {n}$ of the population expectation $\mu$ the exact variance is $\sigma^{2} / n$. If we use the unbiased estimator $s^{2}$ for $\sigma^{2}$ then an unbiased estimator of $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]$ is $s^{2} / n$.

**Note (addendum).** Mathematical completion: Requires $n \ge 2$ (so $s^{2}$ and $s = \sqrt{s^{2}} \ge 0$ are well-defined) and i.i.d. observations with $𝔼[X^{2}] \lt \infty$, under which Theorem 6.3, Theorem 6.4, and Theorem 6.9 give $𝔼[s^{2}/n] = \frac{1}{n}𝔼[s^{2}] = \frac{\sigma^{2}}{n} = \mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}]$ (companion `hansen_2022_econometrics :: Result (4.15 coefficient standard errors)`). Notably, for every sample $(X _ {1}, \dots, X _ {n}) \in ℝ^{n}$ ($n \ge 2$), the leave-one-out means $\bar{X} _ {(-i)} = \frac{1}{n - 1}(n\bar{X} _ {n} - X _ {i})$ satisfy $\bar{X} _ {(-i)} - \bar{X} _ {n} = -\frac{1}{n - 1}(X _ {i} - \bar{X} _ {n})$, so Tukey's $\text{delete-}{1}$ jackknife variance estimator $\widehat{V}^{\mathrm{jack}}(\bar{X} _ {n}) = \frac{n - 1}{n}\sum _ {i=1}^{n}(\bar{X} _ {(-i)} - \bar{X} _ {n})^{2}$ equals $\frac{s^{2}}{n}$ identically (`hansen_2022_econometrics :: Definition (10.3 jackknife variance estimator)` and `hansen_2022_econometrics :: Result (10.3 jackknife variance of the mean)`; for general nonlinear symmetric statistics, Efron and Stein (1981, Theorem 1) and Efron and Stein (1981, Theorem 2) prove finite-sample upward-bias conservativeness of the $\text{delete-}{1}$ sum of squares).

**Note.** The same paragraph substitutes the unbiased variance estimator into the sampling variance and takes the square root. Section 6.14 Standard Error. Source passage: Ch_06/Ch_06.md, lines 535-539; proof lines 534-534; manuscript p. 140.

**Note (references).** (1) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L193-L208)

---

### Result (6.14 bias of the standard error)

**Depends on:** Definition 6.11, Definition 6.9, Result (6.9 bias under nonlinear transformations)

**Regime.** The variance estimator is unbiased for the variance.

**Delivers.** Downward bias bound for its square root.

**Statement.**
It is useful to observe at this point that there is no reason to expect a standard error to be unbiased for its target $V^{1 / 2}$.

**Proof.**
In fact, if $\widehat{V}$ is unbiased for $V$ then $s(\widehat{\theta})=\widehat{V}^{1 / 2}$ is biased downwards by Jensen's inequality.

**Note (addendum).** Mathematical completion: Assume $\widehat{V} \ge 0$ almost surely with finite expectation $𝔼[\widehat{V}] = V \in [0, \infty)$ (which automatically implies $𝔼[\widehat{V}^{1/2}] \le \frac{1}{2}(1 + 𝔼[\widehat{V}]) \lt \infty$, so $s(\widehat{\theta}) \in L^{1}(ℙ){}$). When $V = 0$, $\widehat{V} = 0$ a.s. and $s(\widehat{\theta}) = 0$ is unbiased. When $V \gt 0$, strict concavity of $u \mapsto u^{1/2}$ on $[0, \infty)$ (Theorem 2.9; Bass (2024, Proposition 21.6); Davidson (1994, Theorem 9.12); companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)` and `hansen_2022_econometrics :: Result (4.15 coefficient standard errors)`) is captured directly by the exact tangent-line algebraic identity $u^{1/2} - V^{1/2} - \frac{u - V}{2V^{1/2}} = -\frac{(u^{1/2} - V^{1/2})^{2}}{2V^{1/2}} \le 0$ for all $u \ge 0$: evaluating at $u = \widehat{V}$ and taking expectations (using $𝔼[\widehat{V} - V] = 0$) yields $𝔼[\widehat{V}^{1/2}] - V^{1/2} = -\frac{𝔼[(\widehat{V}^{1/2} - V^{1/2})^{2}]}{2V^{1/2}} \le 0$, proving strict downward bias $𝔼[\widehat{V}^{1/2}] \lt V^{1/2}$ if and only if $ℙ(\widehat{V} = V) \lt 1$ (equivalently $0 \lt \mathop{\mathrm{var}}\nolimits[\widehat{V}] \le \infty$). In particular, for $\widehat{V} = s^{2}$ on an i.i.d. sample with $n \ge 2$ and $0 \lt \sigma^{2} \lt \infty$, $\mathop{\mathrm{var}}\nolimits[s^{2}] \gt 0$ always holds (by Theorem 6.9 when $𝔼[X^{4}] \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[s^{2}] = +\infty$ when $𝔼[X^{4}] = \infty$), so $𝔼[s] \lt \sigma$ and $𝔼[s(\bar{X} _ {n})] \lt \sigma/\sqrt{n}$ strictly; under $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \sigma^{2})$, Theorem 6.12 gives the exact factor $𝔼[s] = \sqrt{\frac{2}{n - 1}}\frac{\Gamma(n/2)}{\Gamma((n - 1)/2)}\sigma \lt \sigma$, illustrating why the multiplicative bias depends on the unknown law $F$.

**Note.** The next sentence applies Jensen’s inequality to the square root of the variance estimator. Section 6.14 Standard Error. Source passage: Ch_06/Ch_06.md, lines 541-541; proof lines 542-542; manuscript p. 140.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L226-L300)

---

### Definition (6.15 multivariate sample mean)

**Depends on:** Definition 6.2, Definition 6.7

**Statement.**
Let $X \in ℝ^{m}$ be random vector and $\mu=𝔼[X] \in ℝ^{m}$ be its mean. Given a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ the moment estimator for $\mu$ is the $m \times 1$ multivariate sample mean

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}=\left(\begin{array}{c}
    \bar{X} _ {1 n} \cr
    \bar{X} _ {2 n} \cr
    \vdots \cr
    \bar{X} _ {m n}
    \end{array}\right) .
$$

We can write the estimator as $\widehat{\mu}=\bar{X} _ {n}$. In our empirical example $X _ {1}=\mathit{wage}$ and $X _ {2}=\mathit{education}$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ for $\bar{X} _ {n}$ to be defined and $𝔼\Vert X\Vert \lt \infty$ (equivalently coordinatewise integrability $𝔼\vert X _ {j}\vert \lt \infty$ for every $j = 1, \dots, m$ since $\max _ {j}\vert X _ {j}\vert \le \Vert X\Vert \le \sum _ {j=1}^{m}\vert X _ {j}\vert$, Theorem 4.23) for the population expectation $\mu = 𝔼[X] \in ℝ^{m}$ to exist (Definition 4.20; companion `hansen_2022_econometrics :: Definition (3.3 sample mean)`).

**Note.** Section 6.15 Multivariate Means. Source passage: Ch_06/Ch_06.md, lines 553-564; manuscript p. 141.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (6.15 properties of multivariate sample means)

**Depends on:** Definition (6.15 multivariate sample mean), Theorem 6.1, Theorem 6.2, Theorem 6.3, Theorem 6.5, Theorem 6.7, Definition (6.13 bias-corrected variance estimator)

**Regime.** Random sample of vectors, using the population covariance matrix for the variance and MSE claims.

**Delivers.** Unbiasedness, covariance and MSE matrices, best unbiased estimation, and the sample covariance bias correction.

**Statement.**
Most properties of the univariate sample mean extend to the multivariate mean.

1. The multivariate mean is unbiased for the population expectation: $𝔼\left[\bar{X} _ {n}\right]=\mu$ since each element is unbiased.
2. Affine functions of the sample mean are unbiased: The estimator $\widehat{\beta}=𝑨 \bar{X} _ {n}+𝒄$ is unbiased for $\beta=𝑨 \mu+𝒄$.
3. The exact covariance matrix of $\bar{X} _ {n}$ is var $\left[\bar{X} _ {n}\right]=𝔼\left[\left(\bar{X} _ {n}-𝔼\left[\bar{X} _ {n}\right]\right)\left(\bar{X} _ {n}-𝔼\left[\bar{X} _ {n}\right]\right)^{\prime}\right]=n^{-1} \Sigma$ where $\Sigma=\mathop{\mathrm{var}}\nolimits[X]$.
4. The MSE matrix of $\bar{X} _ {n}$ is mse $\left[\bar{X} _ {n}\right]=𝔼\left[\left(\bar{X} _ {n}-\mu\right)\left(\bar{X} _ {n}-\mu\right)^{\prime}\right]=n^{-1} \Sigma$.
5. $\bar{X} _ {n}$ is the best unbiased estimator for $\mu$.
6. The analog plug-in estimator for $\Sigma$ is $n^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)\left(X _ {i}-\bar{X} _ {n}\right)^{\prime}$.
7. This estimator is biased for $\Sigma$.
8. An unbiased covariance matrix estimator is $\widehat{\Sigma}=(n-1)^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)\left(X _ {i}-\bar{X} _ {n}\right)^{\prime}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (6.15 properties of multivariate sample means)`): Let $X _ {1}, \dots, X _ {n} \in ℝ^{m}$ ($m \ge 1$) be i.i.d. with law $P$. Exact hypotheses, proofs, and admissibility/rank qualifications for items 1-8 are: *(1)-(2)* Assuming $n \ge 1$, $𝔼\Vert X\Vert \lt \infty$, and deterministic $𝑨 \in ℝ^{k \times m}$, $𝒄 \in ℝ^{k}$, Theorem 6.1 applied coordinatewise gives $𝔼[\bar{X} _ {an}] = \mu _ {a}$, so $𝔼[\bar{X} _ {n}] = \mu$, and linearity of the integral (`Theorem A.17`; `ContinuousLinearMap.integral_comp_comm` in `Mathlib`) gives $𝔼[𝑨\bar{X} _ {n} + 𝒄] = 𝑨\mu + 𝒄$. *(3)-(4)* Assuming $n \ge 1$ and $𝔼\Vert X\Vert^{2} \lt \infty$, Cauchy-Schwarz (Theorem 4.11; Davidson (1994, Theorem 9.20)) ensures $(X _ {1a} - \mu _ {a})(X _ {1b} - \mu _ {b}) \in L^{1}$, so $\Sigma = 𝔼[(X - \mu)(X - \mu)^{\prime}]$ is finite. Setting $Y _ {i} = X _ {i} - \mu$, mutual independence and Bass (2024, Theorem 21.10) give $𝔼[Y _ {i}Y _ {j}^{\prime}] = 𝔼[Y _ {i}]𝔼[Y _ {j}]^{\prime} = 𝟎$ for $i \ne j$, hence $\mathop{\mathrm{mse}}\nolimits[\bar{X} _ {n}] = \mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = \frac{1}{n^{2}}\sum _ {i=1}^{n}\sum _ {j=1}^{n}𝔼[Y _ {i}Y _ {j}^{\prime}] = \frac{1}{n}\Sigma$. *(5)* Assume $n \ge 1$ and $𝔼\Vert X\Vert^{2} \lt \infty$. For vector estimators, "best unbiased" means Loewner positive-semidefinite dominance $\mathop{\mathrm{var}}\nolimits _ {P^{\otimes n}}[T] - \frac{1}{n}\Sigma \ge 𝟎$ (`Definition (A.11 positive definite matrix and matrix ordering)`; Horn and Johnson (2012, Definition 7.7.1)) among all $T : (ℝ^{m})^{n} \to ℝ^{m}$ unbiased for $\mu(Q)$ across $ℱ _ {2,m} = \lbrace Q \text{ on } ℝ^{m} : 𝔼 _ {Q}\Vert X\Vert^{2} \lt \infty\rbrace$ (Halmos (1946, Theorem 5); Lee (1990, Theorem 1.1.3)). Fix any $v \in ℝ^{m}$ with $𝔼 _ {P^{\otimes n}}[(v^{\prime}T)^{2}] \lt \infty$ (if infinite, $\mathop{\mathrm{var}}\nolimits[v^{\prime}T] = \infty \ge \frac{1}{n}v^{\prime}\Sigma v$). Applying the bounded-tilting proof of Theorem 6.7 with $g _ {K}(x) = v^{\prime}(x - \mu)\mathbb{1}\lbrace\vert v^{\prime}(x - \mu)\vert \le K\rbrace$, $\psi _ {K}(x) = g _ {K}(x) - 𝔼 _ {P}[g _ {K}(X)]$, and $dP _ {t} = (1 + t\psi _ {K})\thinspace dP \in ℱ _ {2,m}$ yields $\mathop{\mathrm{cov}}\nolimits _ {P^{\otimes n}}(v^{\prime}T, v^{\prime}\bar{X} _ {n}) = \frac{1}{n}v^{\prime}\Sigma v$, so $\mathop{\mathrm{var}}\nolimits _ {P^{\otimes n}}(v^{\prime}T) = \frac{1}{n}v^{\prime}\Sigma v + \mathop{\mathrm{var}}\nolimits _ {P^{\otimes n}}(v^{\prime}(T - \bar{X} _ {n})) \ge \frac{1}{n}v^{\prime}\Sigma v$ for all $v \in ℝ^{m}$ (with equality $\mathop{\mathrm{var}}\nolimits _ {P^{\otimes n}}[T] = \frac{1}{n}\Sigma \iff T = \bar{X} _ {n}$ $P^{\otimes n}$-a.s.). Crucially, restricting to *unbiased* estimators is indispensable when $m \ge 3$: under $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N} _ {m}(\mu, \Sigma)$ (${\Sigma \gt 0}$) and weighted scalar risk $𝔼[(T - \mu)^{\prime}\Sigma^{-1}(T - \mu)]$, $\bar{X} _ {n}$ is admissible for $m \in \lbrace1, 2\rbrace$ by Stein (1956) yet *inadmissible* for $m \ge 3$, where biased James-Stein estimators achieve strictly smaller risk for *every* $\mu \in ℝ^{m}$ (James and Stein (1961); Theorem 15.3; Theorem 15.6; `hansen_2022_econometrics :: Theorem 28.12`). *(6)-(8)* Writing $X _ {i} - \bar{X} _ {n} = Y _ {i} - \bar{Y} _ {n}$ gives $\widetilde{\Sigma} _ {n} := \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} = \frac{1}{n}\sum _ {i=1}^{n}Y _ {i}Y _ {i}^{\prime} - \bar{Y} _ {n}\bar{Y} _ {n}^{\prime}$. Under $𝔼\Vert X\Vert^{2} \lt \infty$ ($n \ge 1$), $𝔼[\widetilde{\Sigma} _ {n}] = (1 - \frac{1}{n})\Sigma$ (biased iff $\Sigma \ne 𝟎$), whereas for $n \ge 2$, $\widehat{\Sigma} = \frac{1}{n(n - 1)}\sum _ {1 \le i \lt j \le n}(X _ {i} - X _ {j})(X _ {i} - X _ {j})^{\prime}$ satisfies $𝔼[\widehat{\Sigma}] = \Sigma$ (companion `hansen_2022_econometrics :: Definition (11.17 bias-corrected sample covariance matrix)`), has $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \le \min(m, n - 1)$ (singular whenever $n \le m$), is a.s. positive definite when $n \gt m$ and $X$ has a Lebesgue density on $ℝ^{m}$ (by Fubini, $X _ {1}, \dots, X _ {m+1}$ are then a.s. affinely independent, since every proper affine subspace of $ℝ^{m}$ is Lebesgue-null), and has finite $\mathop{\mathrm{var}}\nolimits[\mathop{\mathrm{vec}}\nolimits(\widehat{\Sigma})]$ under $𝔼\Vert X\Vert^{4} \lt \infty$.

**Note.** Item 1 gives the componentwise reason for unbiasedness. The section lists the remaining properties as extensions of the univariate results. Section 6.15 Multivariate Means. Source passage: Ch_06/Ch_06.md, lines 566-575; manuscript p. 141.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (5) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (6) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (7) Lee, A. J. (1990): *U-Statistics: Theory and Practice*, Marcel Dekker. · [ISBN 0-8247-8253-4](https://openlibrary.org/isbn/0824782534) (8) Stein, Charles (1956): “Inadmissibility of the usual estimator for the mean of a multivariate normal distribution,” in *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, *Volume 1: Contributions to the Theory of Statistics*, Jerzy Neyman (editor), 197-206. University of California Press. · [DOI 10.1525/9780520313880-018](https://doi.org/10.1525/9780520313880-018)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L614-L634)

---

### Definition (6.15 sample covariance and correlation)

**Depends on:** Definition (6.15 multivariate sample mean), Definition (6.13 bias-corrected variance estimator)

**Statement.**
Recall that the covariances between random variables are the off-diagonal elements of the covariance matrix. Therefore an unbiased sample covariance estimator is an off-diagonal element of $\widehat{\Sigma}$.
We can write this as

$$
    s _ {X Y}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)\left(Y _ {i}-\bar{Y} _ {n}\right) .
$$

The sample correlation between $X$ and $Y$ is

$$
    \widehat{\rho} _ {X Y}=\frac{s _ {X Y}}{s _ {X} s _ {Y}}=\frac{\sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)\left(Y _ {i}-\bar{Y} _ {n}\right)}{\sqrt{\sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}} \sqrt{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y} _ {n}\right)^{2}}} .
$$

**Note (addendum).** Mathematical completion: Defining $s _ {X Y}$ requires $n \ge 2$ (with unbiasedness $𝔼[s _ {XY}] = \mathop{\mathrm{cov}}\nolimits(X, Y)$ under i.i.d. sampling of $(X _ {i}, Y _ {i}) \in ℝ^{2}$ when $𝔼[X^{2}] \lt \infty$ and $𝔼[Y^{2}] \lt \infty$, as the off-diagonal $(1, 2)$ entry of $\widehat{\Sigma}$ in `Result (6.15 properties of multivariate sample means)`). Defining $\widehat{\rho} _ {XY}$ additionally requires strictly positive sample standard deviations $s _ {X} \gt 0$ and $s _ {Y} \gt 0$ (neither sample coordinate is constant), under which cancelling $(n - 1)^{-1}$ from numerator and denominator proves equality of the two displayed expressions for $\widehat{\rho} _ {XY}$, and the finite-sum Cauchy-Schwarz inequality in $ℝ^{n}$ (Davidson (1994, Corollary 9.25)) guarantees $\widehat{\rho} _ {XY} \in [-1, 1]$ (note that as a nonlinear ratio, $\widehat{\rho} _ {XY}$ is generally biased for $\rho _ {XY}$ in finite samples when $\rho _ {XY} \notin \lbrace-1, 0, 1\rbrace$).

**Note.** The off-diagonal sample covariance comes from the bias-corrected covariance matrix in item 8 of the preceding list. Section 6.15 Multivariate Means. Source passage: Ch_06/Ch_06.md, lines 577-588; manuscript p. 141.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition 6.12

**Depends on:** Definition (6.2 observation and sample)

**Statement.**
**Definition 6.12** The **order statistics** of $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ are the ordered values sorted in ascending order. They are denoted by $\left\lbrace X _ {(1)}, \ldots, X _ {(n)}\right\rbrace$.

**Note (addendum).** Mathematical completion: Order statistics require $n \ge 1$ and real-valued scalar observations $X _ {1}, \dots, X _ {n} \in ℝ$ (David and Nagaraja (2003, Section 2.1)). Allowing ties, ascending order means non-decreasing inequalities $X _ {(1)} \le X _ {(2)} \le \dots \le X _ {(n)}$ preserving multiplicities. Each $X _ {(j)}$ ($1 \le j \le n$) is a Borel-measurable random variable via the explicit min-max formula $X _ {(j)} = \min _ {S \subseteq \lbrace1,\dots,n\rbrace,\thinspace \vert S\vert = j}\max _ {i \in S}X _ {i}$, equivalently via the empirical-distribution switching identity $\lbrace X _ {(j)} \le x\rbrace = \lbrace\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \le x\rbrace \ge j\rbrace = \lbrace\widehat{F} _ {n}(x) \ge j/n\rbrace$ for all $x \in ℝ$ (cf. van der Vaart (1998, Lemma 21.1) and `Definition (11.12 empirical distribution function)`).

**Note.** Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 603-603; manuscript p. 142.

**Note (references).** (1) David, Herbert A. and Haikady N. Nagaraja (2003): *Order Statistics*, Third Edition, Wiley. · [DOI 10.1002/0471722162](https://doi.org/10.1002/0471722162) · [ISBN 0-471-38926-9](https://openlibrary.org/isbn/0471389269) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Result (6.16 distribution of the sample maximum)

**Depends on:** Definition 6.1, Definition 6.12

**Regime.** i.i.d. observations with common distribution function F, no moment condition.

**Delivers.** Distribution function of the largest order statistic.

**Statement.**

$$
    ℙ\left[X _ {(n)} \leq x\right]=ℙ\left[\bigcap _ {i=1}^{n}\left\lbrace X _ {i} \leq x\right\rbrace\right]=\prod _ {i=1}^{n} ℙ\left[X _ {i} \leq x\right]=F(x)^{n} .
$$

**Proof.**
The easiest to analyze is the maximum $X _ {(n)}$.
Since $\left\lbrace X _ {(n)} \leq x\right\rbrace$ is the same as $\left\lbrace X _ {i} \leq x\right\rbrace$ for all $i$,

$$
    ℙ\left[X _ {(n)} \leq x\right]=ℙ\left[\bigcap _ {i=1}^{n}\left\lbrace X _ {i} \leq x\right\rbrace\right]=\prod _ {i=1}^{n} ℙ\left[X _ {i} \leq x\right]=F(x)^{n} .
$$

**Note (addendum).** Mathematical completion: Holds for any $n \ge 1$ and any real-valued i.i.d. sample with arbitrary distribution function $F$ (Bass (2024, Definition (i.i.d.)); David and Nagaraja (2003, Equation (2.1.1))), requiring neither continuity of $F$ nor finite moments, since $\lbrace X _ {(n)} \le x\rbrace = \bigcap _ {i=1}^{n}\lbrace X _ {i} \le x\rbrace$ holds pointwise even in the presence of ties; symmetrically, for the sample minimum $X _ {(1)}$, $\lbrace X _ {(1)} \gt x\rbrace = \bigcap _ {i=1}^{n}\lbrace X _ {i} \gt x\rbrace$ gives $ℙ[X _ {(1)} \le x] = 1 - (1 - F(x))^{n}$ for every real distribution function $F$.

**Note.** The preceding sentence identifies the maximum event with an intersection of sample events. The display factors its probability. Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 612-614; proof lines 609-614; manuscript p. 142.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) David, Herbert A. and Haikady N. Nagaraja (2003): *Order Statistics*, Third Edition, Wiley. · [DOI 10.1002/0471722162](https://doi.org/10.1002/0471722162) · [ISBN 0-471-38926-9](https://openlibrary.org/isbn/0471389269)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L120-L147). Also: [`result_6_16_distribution_sample_maximum_orderStat`](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L149-L173)

---

### Result (6.16 second-largest order statistic)

**Depends on:** Definition 6.1, Definition 6.12

**Regime.** i.i.d. observations with common distribution function F, no moment condition.

**Delivers.** The probability that exactly one observation exceeds x, which the text prints as the distribution function of the second-largest order statistic.

**Statement.**

$$
    ℙ\left[X _ {(n-1)} \leq x\right]=n ℙ\left[\bigcap _ {i=1}^{n-1}\left\lbrace X _ {i} \leq x\right\rbrace \cap\left\lbrace X _ {n}\gt x\right\rbrace\right]=n \prod _ {i=1}^{n-1} ℙ\left[X _ {i} \leq x\right] \times ℙ\left[X _ {n} \leq x\right]=n F(x)^{n-1}(1-F(x)) .
$$

**Proof.**
Next, observe that the $n-1$ order statistic satisfies $X _ {(n-1)} \leq x$ if $\left\lbrace X _ {i} \leq x\right\rbrace$ for $n-1$ observations and $\left\lbrace X _ {i}\gt x\right\rbrace$ for one observation.
As there are exactly $n$ such configurations

$$
    ℙ\left[X _ {(n-1)} \leq x\right]=n ℙ\left[\bigcap _ {i=1}^{n-1}\left\lbrace X _ {i} \leq x\right\rbrace \cap\left\lbrace X _ {n}\gt x\right\rbrace\right]=n \prod _ {i=1}^{n-1} ℙ\left[X _ {i} \leq x\right] \times ℙ\left[X _ {n} \leq x\right]=n F(x)^{n-1}(1-F(x)) .
$$

**Note (printed slip).** In the middle expression of the display the last factor is printed as P[Xₙ ≤ x]; read P[Xₙ > x], the probability of the event {Xₙ > x} that stands in the expression before it.

**Note (addendum).** The display gives n F(x)ⁿ⁻¹(1 − F(x)) as the distribution function of the second-largest order statistic, but that is the probability that exactly one observation exceeds x. The case in which no observation exceeds x, of probability F(x)ⁿ, must be added: the distribution function is n F(x)ⁿ⁻¹(1 − F(x)) + F(x)ⁿ, which is Theorem 6.10 at j = n − 1.

**Note (addendum).** Mathematical completion: Requires $n \ge 2$ so $X _ {(n-1)}$ is defined. Complementing the addendum on the omitted $F(x)^{n}$ event: for *any* real distribution function $F$ (even with atoms/ties; David and Nagaraja (2003, Equation (2.1.2))), the event $\lbrace X _ {(n-1)} \le x\rbrace$ means at most one observation exceeds $x$, which decomposes into the $n + 1$ pairwise disjoint events $E _ {0} = \bigcap _ {i=1}^{n}\lbrace X _ {i} \le x\rbrace$ and $E _ {m} = \lbrace X _ {m} \gt x\rbrace \cap \bigcap _ {i \ne m}\lbrace X _ {i} \le x\rbrace$ ($m = 1, \dots, n$; disjoint because on $E _ {m}$ index $m$ is the unique index strictly exceeding $x$, while on $E _ {0}$ none exceeds $x$). Finite additivity and mutual independence therefore give $ℙ[X _ {(n-1)} \le x] = ℙ(E _ {0}) + \sum _ {m=1}^{n}ℙ(E _ {m}) = F(x)^{n} + nF(x)^{n-1}(1 - F(x))$.

**Note.** The preceding paragraph counts the possible positions of the single observation above the threshold. Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 619-621; proof lines 616-621; manuscript p. 142.

**Note (references).** (1) David, Herbert A. and Haikady N. Nagaraja (2003): *Order Statistics*, Third Edition, Wiley. · [DOI 10.1002/0471722162](https://doi.org/10.1002/0471722162) · [ISBN 0-471-38926-9](https://openlibrary.org/isbn/0471389269)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L302-L325)

---

### Theorem 6.10

**Depends on:** Definition 6.1, Definition 6.12

**Regime.** i.i.d. observations with continuous distribution function F and density f for the density formula, no moment condition.

**Delivers.** Distribution function and density of the jth order statistic.

**Statement.**
**Theorem 6.10** If $X _ {i}$ are i.i.d with a continuous distribution $F(x)$ then the distribution of $X _ {(j)}$ is

$$
    ℙ\left[X _ {(j)} \leq x\right]=\sum _ {k=j}^{n}\binom{n}{k} F(x)^{k}(1-F(x))^{n-k} .
$$

The density of $X _ {(j)}$ is

$$
    f _ {(j)}(x)=\frac{n!}{(j-1)!(n-j)!} F(x)^{j-1}(1-F(x))^{n-j} f(x) .
$$

**Proof.**
Let $Y$ be the number of $X _ {i}$ less than or equal to $x$. Since $X _ {i}$ are i.i.d., $Y$ is a binomial random variable with $p=F(x)$. The event $\left\lbrace X _ {(j)} \leq x\right\rbrace$ is the same as the event $\lbrace Y \geq j\rbrace$; that is, at least $j$ of the $X _ {i}$ are less than or equal to $x$. Applying the binomial model

$$
    ℙ\left[X _ {(j)} \leq x\right]=ℙ[Y \geq j]=\sum _ {k=j}^{n}\binom{n}{k} F(x)^{k}(1-F(x))^{n-k}
$$

which is the stated distribution. The density is found by differentiation and a tedious collection of terms. See Casella and Berger (2002, Theorem 5.4.4) for a complete derivation.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $j \in \lbrace1, \dots, n\rbrace$, using the convention $0^{0} = 1$ whenever $F(x) \in \lbrace0, 1\rbrace$. Two hypothesis refinements and the complete Beta-integral / Lebesgue-FTC density derivation (replacing the deferral to Casella and Berger (2002, Theorem 5.4.4); cf. David and Nagaraja (2003, Section 2.1)) are needed: (1) *Arbitrary-*$F$ *CDF vs. absolutely continuous PDF*: The binomial-tail CDF formula $ℙ[X _ {(j)} \le x] = \sum _ {k=j}^{n}\binom{n}{k}F(x)^{k}(1 - F(x))^{n-k}$ holds for *every* real distribution function $F$ without assuming continuity of $F$, because $\lbrace X _ {(j)} \le x\rbrace = \lbrace\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \le x\rbrace \ge j\rbrace$ holds pointwise regardless of ties (van der Vaart (1998, Lemma 21.1)). By contrast, existence of the marginal Lebesgue density $f _ {(j)}(x)$ requires $F$ to be *absolutely continuous* on $ℝ$ with density $f$ ($F(x) = \int _ {-\infty}^{x}f(t)\thinspace dt$; mere continuity of $F$, such as the Cantor singular distribution in Bass (2024, Definition (absolutely continuous function)), gives zero tie probability $ℙ(\bigcup _ {i \ne k}\lbrace X _ {i} = X _ {k}\rbrace) = 0$ yet admits no density, whereas absolute continuity also yields the joint simplex density $n!\prod _ {i=1}^{n}f(x _ {i})\thinspace\mathbb{1}\lbrace x _ {1} \lt \dots \lt x _ {n}\rbrace$). (2) *Complete Beta-integral identity and density proof*: Define the polynomial $G _ {j}(u) = \sum _ {k=j}^{n}\binom{n}{k}u^{k}(1 - u)^{n-k}$ on $[0, 1]$. For $u \in (0, 1)$, differentiating via the product rule (noting the $k = n$ term $u^{n}$ contributes only $n u^{n-1}$ to the first sum) gives $G _ {j}^{\prime}(u) = \sum _ {k=j}^{n}\binom{n}{k}ku^{k-1}(1 - u)^{n-k} - \sum _ {k=j}^{n-1}\binom{n}{k}(n - k)u^{k}(1 - u)^{n-k-1}$. Using $\binom{n}{k}k = \frac{n!}{(k-1)!(n-k)!}$ and $\binom{n}{k}(n - k) = \frac{n!}{k!(n-k-1)!}$ and re-indexing the second sum by $m = k + 1$ ($m = j + 1, \dots, n$) produces the telescoping cancellation $G _ {j}^{\prime}(u)$ ${} = \sum _ {k=j}^{n}\frac{n!}{(k-1)!(n-k)!}u^{k-1}(1 - u)^{n-k} - \sum _ {m=j+1}^{n}\frac{n!}{(m-1)!(n-m)!}u^{m-1}(1 - u)^{n-m}$ ${} = n\binom{n-1}{j-1}u^{j-1}(1 - u)^{n-j}$ ${} = \frac{1}{B(j, n - j + 1)}u^{j-1}(1 - u)^{n-j}$ (`Definition (3.20 beta distribution and beta function)`). Since $G _ {j}(0) = 0$, integrating over $[0, u]$ gives the exact incomplete-Beta CDF identity $ℙ[X _ {(j)} \le x] = G _ {j}(F(x)) = n\binom{n-1}{j-1}\int _ {0}^{F(x)}t^{j-1}(1 - t)^{n-j}\thinspace dt$ for *all* $F$ (David and Nagaraja (2003, Equation (2.1.3))). When $F$ is absolutely continuous with $F^{\prime} = f$ Lebesgue-a.e. (Bass (2024, Theorem 14.16)), $G _ {j} \in C^{1}([0, 1])$ is Lipschitz with $\vert G _ {j}(b) - G _ {j}(a)\vert \le (\max _ {[0,1]}G _ {j}^{\prime})\vert b - a\vert$, so $F _ {(j)} = G _ {j} \circ F$ is absolutely continuous on every compact interval $[A, x]$ with chain-rule derivative $F _ {(j)}^{\prime}(t) = G _ {j}^{\prime}(F(t))f(t)$ a.e.; applying Bass (2024, Theorem 14.16) on $[A, x]$ and letting $A \to -\infty$ via Monotone Convergence (Bass (2024, Theorem 7.1)) proves $F _ {(j)}(x) = \int _ {-\infty}^{x}\frac{n!}{(j-1)!(n-j)!}F(t)^{j-1}(1 - F(t))^{n-j}f(t)\thinspace dt$ (for large-sample central order-statistic normality when $j _ {n}/n \to p \in (0, 1)$, see Theorem 11.9 and van der Vaart (1998, Corollary 21.5)).

**Note.** The proof refers to Casella and Berger (2002, Theorem 5.4.4) for the details of differentiating the CDF. Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 625-635; proof lines 639-645; manuscript p. 142.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Casella, George and Roger L. Berger (2002): *Statistical Inference*, Second Edition, Duxbury Press. · [Second-edition reprint DOI 10.1201/9781003456285](https://doi.org/10.1201/9781003456285) · [Print ISBN 0-534-24312-6](https://openlibrary.org/isbn/0534243126) (3) David, Herbert A. and Haikady N. Nagaraja (2003): *Order Statistics*, Third Edition, Wiley. · [DOI 10.1002/0471722162](https://doi.org/10.1002/0471722162) · [ISBN 0-471-38926-9](https://openlibrary.org/isbn/0471389269) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L753-L771). Also: [`theorem_6_10_cdf`](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L175-L300), [`theorem_6_10_pdf`](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L599-L751)

---

### Definition (6.17 normalized sample mean)

**Depends on:** Definition 6.7, Definition (6.9 population mean and variance)

**Statement.**
Define $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$,
which has mean 0 and variance $\sigma^{2}$.

**Note (addendum).** Mathematical completion: Defining $Z _ {n} = \sqrt{n}(\bar{X} _ {n} - \mu)$ with $𝔼[Z _ {n}] = 0$ requires $n \ge 1$ and $𝔼\vert X\vert \lt \infty$ (by Theorem 6.1 and Theorem 6.2), and $\mathop{\mathrm{var}}\nolimits[Z _ {n}] = \sigma^{2} \lt \infty$ additionally requires i.i.d. (or pairwise uncorrelated equal-mean, equal-variance) observations with $𝔼[X^{2}] \lt \infty$, giving $\mathop{\mathrm{var}}\nolimits[Z _ {n}] = (\sqrt{n})^{2}(\sigma^{2}/n) = \sigma^{2}$ by Theorem 6.3 and Theorem 6.4.

**Note.** Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 650-651; manuscript p. 142.

---

[Previous part](part_01.md) · [Next part](part_03.md)
