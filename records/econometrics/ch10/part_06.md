[Econometrics: records](../README.md) / [`ch10`](../ch10.md) / part 6 of 7

### Result (10.20 accelerated interval refinement)

**Depends on:** Definition (10.18 accelerated bias-corrected percentile interval), Definition (10.19 percentile-t interval), Definition (10.20 asymptotic refinement)

**Regime.** Smooth-function expansion setting for the accelerated and studentized intervals.

**Delivers.** Asymptotic equivalence and refinement for the accelerated interval.

**Statement.**
The $\mathrm{BC} _ {a}$ interval, however, can be shown to be asymptotically equivalent to the percentile-t interval, and thus achieves an asymptotic refinement. We do not make this demonstration here as it is advanced. See Section 3.10.4 of Hall (1992).

**Proof.** Not proved in source. The book says: "We do not make this demonstration here as it is advanced." It points to Hall (1992), Section 3.10.4, a monograph on the bootstrap that this chapter also cites earlier; the argument lies outside both books.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.20 accelerated interval refinement)`): Following Hall (1992, Section 3.10.4, eqs. 3.85–3.96), assume the smooth function model $\widehat{\theta} = g(\bar{h})$ under `Theorem 10.15` ($𝔼[\Vert h(Y _ 1)\Vert^6] \lt \infty$, $g \in C^3$ near $\mu$, $V _ \theta = \sigma^2 \gt 0$, and Cramér's condition), with nonparametric delta-method scale $\widehat{\sigma}$ and linear influence function $\psi _ i = 𝑮'(h(Y _ i) - \mu)$ of standardized skewness $\gamma _ \psi = 𝔼[\psi _ 1^3]/\sigma^3$. Writing $n^{-1/2}b$ for the leading mean bias of $S = n^{1/2}(\widehat{\theta} - \theta)/\sigma$ and $\beta _ 2$ for the standardized quadratic curvature of $g$ (Hall (1992, eqs. 3.85–3.89)), the Edgeworth polynomials of $S$ and $T = n^{1/2}(\widehat{\theta} - \theta)/\widehat{\sigma}$ are $p _ 1(x) = -b - \frac{1}{6}(\gamma _ \psi + 3\beta _ 2)(x^2 - 1)$ and $q _ 1(x) = -b + \frac{1}{6}(2\gamma _ \psi + 3\beta _ 2)x^2 + \frac{1}{6}(\gamma _ \psi + 3\beta _ 2)$. Evaluating at $x = 0$ gives $z _ 0^\ast = \Phi^{-1}(ℙ^\ast(S^\ast \le 0)) = n^{-1/2}\widehat{p} _ 1(0) + o _ p(n^{-1/2}) = n^{-1/2}(-b + \frac{1}{6}\gamma _ \psi + \frac{1}{2}\beta _ 2) + o _ p(n^{-1/2})$, while Efron's jackknife acceleration satisfies $\widehat{a} = \frac{1}{6}n^{-1/2}\gamma _ \psi + o _ p(n^{-1/2})$. Expanding the $\mathrm{BC} _ a$ normal quantile $z _ {x(1-\alpha)} = z _ 0^\ast + \frac{z _ {1-\alpha} + z _ 0^\ast}{1 - \widehat{a}(z _ {1-\alpha} + z _ 0^\ast)} = z _ {1-\alpha} + 2z _ 0^\ast + \widehat{a} z _ {1-\alpha}^2 + o _ p(n^{-1/2})$ and substituting into $q _ \beta^\ast(\widehat{\theta}^\ast) = \widehat{\theta} + n^{-1/2}\widehat{\sigma}[z _ \beta - n^{-1/2}\widehat{p} _ 1(z _ \beta) + o _ p(n^{-1/2})]$ at $\beta = x(1 - \alpha)$ yields $q _ {x(1-\alpha)}^\ast = \widehat{\theta} + n^{-1/2}\widehat{\sigma}[z _ {1-\alpha} + 2z _ 0^\ast + \widehat{a} z _ {1-\alpha}^2 - n^{-1/2}\widehat{p} _ 1(z _ {1-\alpha}) + o _ p(n^{-1/2})]$. Computing the $n^{-1/2}$ coefficient identically gives $2(-b + \frac{1}{6}\gamma _ \psi + \frac{1}{2}\beta _ 2) + \frac{1}{6}\gamma _ \psi z^2 - [-b - \frac{1}{6}(\gamma _ \psi + 3\beta _ 2)(z^2 - 1)] = -b + \frac{1}{6}(2\gamma _ \psi + 3\beta _ 2)z^2 + \frac{1}{6}(\gamma _ \psi + 3\beta _ 2) = q _ 1(z)$! Hence $q _ {x(1-\alpha)}^\ast = \widehat{\theta} - n^{-1/2}\widehat{\sigma} q _ \alpha^\ast(T^\ast) + o _ p(n^{-1})$ matches the one-sided $\text{percentile-}t$ endpoint to second order, yielding one-sided coverage $1 - \alpha + o(n^{-1/2})$ ($O(n^{-1})$ under 8th moments; note that equal-tailed two-sided $C^{\mathrm{bca}}$ retains $O(n^{-1})$ error, unlike symmetric $\text{percentile-}t$'s $O(n^{-2}){}$).

**Note.** Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1167-1167; manuscript p. 286.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L1867-L2016). Proved: the result, given the Edgeworth expansions of the statistic and of its bootstrap version, and that the chance of a zero standard error vanishes faster than one over the square root of n. Not proved: those expansions. Also: [`result_10_20_accelerated_interval_refinement_op`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L2053-L2094)

---

### Procedure (10.21 bootstrap t-test)

**Depends on:** Definition (10.19 bootstrap t-ratio)

**Statement.**
To test the hypothesis $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ the most common approach is a t-test. We reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ for large absolute values of the t-statistic $T=\left(\widehat{\theta}-\theta _ {0}\right) / s(\widehat{\theta})$ where $\widehat{\theta}$ is an estimator of $\theta$ and $s(\widehat{\theta})$ is a standard error for $\widehat{\theta}$. For a bootstrap test we use the bootstrap algorithm to calculate the critical value.

The bootstrap algorithm samples with replacement from the dataset. Given a bootstrap sample the bootstrap estimator $\widehat{\theta}^{\ast}$ and standard error $s\left(\widehat{\theta}^{\ast}\right)$ are calculated. Given these values the bootstrap t-statistic is $T^{\ast}=\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) / s\left(\widehat{\theta}^{\ast}\right)$. There are two important features about the bootstrap t-statistic. First, $T^{\ast}$ is centered at the sample estimate $\widehat{\theta}$, not at the hypothesized value $\theta _ {0}$. This is done because $\widehat{\theta}$ is the true value in the bootstrap universe, and the distribution of the t-statistic must be centered at the true value within the bootstrap sampling framework. Second, $T^{\ast}$ is calculated using the bootstrap standard error $s\left(\widehat{\theta}^{\ast}\right)$. This allows the bootstrap to incorporate the randomness in standard error estimation.

The failure to properly center the bootstrap statistic at $\widehat{\theta}$ is a common error in applications. Often this is because the hypothesis to be tested is $ℍ _ {0}: \theta=0$, so the test statistic is $T=\widehat{\theta} / s(\widehat{\theta})$. This intuitively suggests the bootstrap statistic $T^{\ast}=\widehat{\theta}^{\ast} / s\left(\widehat{\theta}^{\ast}\right)$, but this is wrong. The correct bootstrap statistic is $T^{\ast}= \left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) / s\left(\widehat{\theta}^{\ast}\right)$.

The bootstrap algorithm creates $B$ draws $T^{\ast}(b)=\left(\widehat{\theta}^{\ast}(b)-\widehat{\theta}\right) / s\left(\widehat{\theta}^{\ast}(b)\right), b=1, \ldots, B$. The bootstrap $100 \alpha {\char"25}$ critical value is $q _ {1-\alpha}^{\ast}$, where $q _ {\alpha}^{\ast}$ is the $\alpha^{th}$ quantile of the absolute values of the bootstrap t-ratios $\left\vert T^{\ast}(b)\right\vert$. For a $100 \alpha {\char"25}$ test we reject $ℍ _ {0}: \theta=\theta _ {0}$ in favor of $ℍ _ {1}: \theta \neq \theta _ {0}$ if $\vert T\vert\gt q _ {1-\alpha}^{\ast}$ and fail to reject if $\vert T\vert \leq q _ {1-\alpha}^{\ast}$.

**Note (addendum).** Mathematical completion: Centering $T^\ast = (\widehat{\theta}^\ast - \widehat{\theta})/s(\widehat{\theta}^\ast)$ at $\widehat{\theta}$ rather than $\theta _ 0$ implements Hall and Wilson (1991)'s first guideline for bootstrap hypothesis testing: under the alternative $\theta \neq \theta _ 0$ (or local Pitman alternatives $\theta _ n = \theta _ 0 + n^{-1/2}\delta$), $T^\ast \xrightarrow{d^\ast} \mathrm{N}(0, 1)$ still replicates the *null* asymptotic law so $\vert T\vert \to \infty$ achieves asymptotic power ${1}$ (and optimal local Pitman power $ℙ(\vert Z + \delta/\sigma _ \theta\vert \gt z _ {1-\alpha/2}){}$), whereas centering at $\theta _ 0$ via $\widetilde{T}^\ast = (\widehat{\theta}^\ast - \theta _ 0)/s(\widehat{\theta}^\ast) = T^\ast + \frac{s(\widehat{\theta})}{s(\widehat{\theta}^\ast)} T$ shifts $\widetilde{T}^\ast$ by the random test statistic $T$ itself, inflating $\bar{q} _ {1-\alpha}^\ast(\vert\widetilde{T}^\ast\vert)$ alongside $\vert T\vert$ and destroying test power (Hall (1992, Section 3.12)). Note also that rejecting when $\vert T\vert \gt \bar{q} _ {1-\alpha}^\ast$ is strictly dual to $\theta _ 0 \notin [\widehat{\theta} - s(\widehat{\theta})\bar{q} _ {1-\alpha}^\ast, \widehat{\theta} + s(\widehat{\theta})\bar{q} _ {1-\alpha}^\ast]$, the *symmetric* $\text{percentile-}t$ confidence interval.

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1175-1181; manuscript p. 286-287.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hall, Peter and Susan R. Wilson (1991): “Two guidelines for bootstrap hypothesis testing,” *Biometrics*, 47, 757-762. · [DOI 10.2307/2532163](https://doi.org/10.2307/2532163)

---

### Definition (10.21 bootstrap p-value)

**Depends on:** Definition (10.19 bootstrap t-ratio)

**Statement.**
It is generally better to report p-values rather than critical values. Recall that a p-value is $p=1- G _ {n}(\vert T\vert)$ where $G _ {n}(u)$ is the null distribution of the statistic $\vert T\vert$. The bootstrap p-value is defined as $p^{\ast}=1-G _ {n}^{\ast}(\vert T\vert)$, where $G _ {n}^{\ast}(u)$ is the bootstrap distribution of $\left\vert T^{\ast}\right\vert$. This is estimated from the bootstrap algorithm as

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\left\vert T^{\ast}(b)\right\vert\gt\vert T\vert\right\rbrace,
$$

the percentage of bootstrap t-statistics that are larger than the observed t-statistic. Intuitively, we want to know how "unusual" is the observed statistic $T$ when the null hypothesis is true. The bootstrap algorithm generates a large number of independent draws from the distribution $T^{\ast}$ (which is an approximation to the unknown distribution of $T$ ). If the percentage of the $\left\vert T^{\ast}\right\vert$ that exceed $\vert T\vert$ is very small (say 1\%) this tells us that $\vert T\vert$ is an unusually large value. However, if the percentage is larger, say 15\%, then we cannot interpret $\vert T\vert$ as unusually large.

**Note (addendum).** Mathematical completion: Conditional on $𝒳 _ n$ (and hence on $T$), $B p^\ast = \sum _ {b=1}^B \mathbb{1}\lbrace\vert T^\ast(b)\vert \gt \vert T\vert\rbrace \sim \mathop{\mathrm{Binomial}}\nolimits(B, p _ \infty^\ast)$ where $p _ \infty^\ast = ℙ^\ast(\vert T^\ast\vert \gt \vert T\vert \mid 𝒳 _ n) = 1 - G _ {\vert T^\ast\vert}^\ast(\vert T\vert)$ is the ideal bootstrap $p$-value, so $𝔼^\ast[p^\ast \mid 𝒳 _ n] = p _ \infty^\ast$ and $\mathop{\mathrm{var}}\nolimits^\ast(p^\ast \mid 𝒳 _ n) = p _ \infty^\ast(1 - p _ \infty^\ast)/B \le 1/(4B)$. In $\text{finite-}B$ Monte Carlo testing (Hall (1986); Davison and Hinkley (1997, Section 4.2); MacKinnon (2009)), when $(B + 1)\alpha$ is an integer (e.g. $B = 999$ or $B = 9999$ at $\alpha = 0.05$ or ${0.01}$), replacing $p^\ast$ by the $(B+1)$-adjusted $p$-value $\widetilde{p} _ B^\ast = \frac{1 + \sum _ {b=1}^B \mathbb{1}\lbrace\vert T^\ast(b)\vert \ge \vert T\vert\rbrace}{B + 1}$ eliminates $\text{finite-}B$ size distortion whenever $(\vert T\vert, \vert T^\ast(1)\vert, \dots, \vert T^\ast(B)\vert)$ are exchangeable (or i.i.d. up to higher-order Edgeworth error, where rank uniformity among $B + 1$ continuous i.i.d. draws gives $ℙ(\widetilde{p} _ B^\ast \le \alpha) = \frac{\lfloor (B+1)\alpha \rfloor}{B + 1} = \alpha$ without requiring $B \to \infty$!).

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1183-1189; manuscript p. 287.

**Note (references).** (1) Davison, A. C. and D. V. Hinkley (1997): *Bootstrap Methods and their Application*, Cambridge University Press. · [DOI 10.1017/cbo9780511802843](https://doi.org/10.1017/cbo9780511802843) (2) Hall, Peter (1986): “On the number of bootstrap simulations required to construct a confidence interval,” *The Annals of Statistics*, 14, 1453-1462. · [DOI 10.1214/aos/1176350169](https://doi.org/10.1214/aos/1176350169) (3) MacKinnon, James G. (2009): “Bootstrap hypothesis testing,” in David A. Belsley and Erricos John Kontoghiorghes (editors) *Handbook of Computational Econometrics*, 183-213, Wiley. · [DOI 10.1002/9780470748916.ch6](https://doi.org/10.1002/9780470748916.ch6)

---

### Procedure (10.21 one-sided bootstrap test)

**Depends on:** Procedure (10.21 bootstrap t-test)

**Statement.**
If desired, the bootstrap test can be implemented as a one-sided test. In this case the statistic is the signed version of the t-ratio, and bootstrap critical values are calculated from the upper tail of the distribution for the alternative $ℍ _ {1}: \theta\gt\theta _ {0}$, and from the lower tail for the alternative $ℍ _ {1}: \theta\lt\theta _ {0}$. There is a connection between the one-sided tests and the percentile-t confidence interval. The latter is the set of parameter values $\theta$ which are not rejected by either one-sided $100 \alpha / 2 {\char"25}$ bootstrap t-test.

**Note (addendum).** Mathematical completion: Beware the direction sign when inverting one-sided bootstrap $t$-tests into one-sided $\text{percentile-}t$ confidence intervals: rejecting $ℍ _ 0 : \theta = \theta _ 0$ against $ℍ _ 1 : \theta \gt \theta _ 0$ when $T(\theta _ 0) = (\widehat{\theta} - \theta _ 0)/s(\widehat{\theta}) \gt q _ {1-\alpha}^\ast$ inverts to the lower one-sided confidence interval $\lbrace\theta _ 0 : T(\theta _ 0) \le q _ {1-\alpha}^\ast\rbrace = [\widehat{\theta} - s(\widehat{\theta}) q _ {1-\alpha}^\ast, \infty)$, whereas rejecting against $ℍ _ 1 : \theta \lt \theta _ 0$ when $T(\theta _ 0) \lt q _ \alpha^\ast$ inverts to the upper one-sided confidence interval $(-\infty, \widehat{\theta} - s(\widehat{\theta}) q _ \alpha^\ast]$.

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1191-1191; manuscript p. 287.

---

### Procedure (10.21 nonstudentized bootstrap test)

**Depends on:** Definition (10.21 bootstrap p-value)

**Statement.**
Bootstrap tests can also be conducted with other statistics. When standard errors are not available or are not reliable we can use the non-studentized statistic $T=\widehat{\theta}-\theta _ {0}$. The bootstrap version is $T^{\ast}=\widehat{\theta}^{\ast}-\widehat{\theta}$. Let $q _ {\alpha}^{\ast}$ be the $\alpha^{th}$ quantile of the bootstrap statistics $\left\vert\widehat{\theta}^{\ast}(b)-\widehat{\theta}\right\vert$. A bootstrap $100 \alpha {\char"25}$ test rejects $ℍ _ {0}: \theta=\theta _ {0}$ if $\left\vert\widehat{\theta}-\theta _ {0}\right\vert\gt q _ {1-\alpha}^{\ast}$. The bootstrap p-value is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\left\vert\widehat{\theta}^{\ast}(b)-\widehat{\theta}\right\vert\gt\left\vert\widehat{\theta}-\theta _ {0}\right\vert\right\rbrace .
$$

**Note (addendum).** Mathematical completion: Notice that rejecting $ℍ _ 0 : \theta = \theta _ 0$ against $ℍ _ 1 : \theta \gt \theta _ 0$ when $\widehat{\theta} - \theta _ 0 \gt q _ {1-\alpha}^\ast(\widehat{\theta}^\ast - \widehat{\theta})$ is dual to $\theta _ 0 \notin [2\widehat{\theta} - q _ {1-\alpha}^\ast(\widehat{\theta}^\ast), \infty)$—that is, **Hall's basic (reverse) percentile interval**, *not* Efron's percentile interval $[q _ \alpha^\ast(\widehat{\theta}^\ast), \infty)$ (Hall (1992, Section 3.2))! Because $\widehat{\theta} - \theta _ 0$ is not studentized, its limiting $\mathrm{N}(0, V _ \theta)$ distribution depends on the nuisance variance $V _ \theta \gt 0$ (not asymptotically pivotal), so the test is first-order valid (`Theorem 10.16`) but achieves no higher-order Edgeworth size refinement over asymptotic normal tests.

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1193-1197; manuscript p. 287.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

---

### Theorem 10.16

**Depends on:** Procedure (10.21 bootstrap t-test), Definition 10.2

**Regime.** Under the null, common continuous limiting law in (10.30) and (10.31).

**Delivers.** Critical-value consistency and asymptotic size α.

**Statement.**
**Theorem 10.16** If (10.30) and (10.31) hold where $\xi$ is continuously distributed, then the bootstrap critical value satisfies $q _ {1-\alpha}^{\ast} \xrightarrow[p]{ } q _ {1-\alpha}$ where $q _ {1-\alpha}$ is the $1-\alpha^{th}$ quantile of $\vert\xi\vert$. The bootstrap test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt q _ {1-\alpha}^{\ast}$ " has asymptotic size $\alpha: ℙ\left[\vert T\vert\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right] \longrightarrow \alpha$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \begin{gathered}
    T \underset{d}{\longrightarrow} \xi  \qquad (10.30)
    \end{gathered}
$$

$$
    \begin{gathered}
    T^{\ast} \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.31)
    \end{gathered}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.16`): Under the hypotheses of `Theorem 10.7` ($Y _ i$ i.i.d., $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$, $g : U \to ℝ$ $C^1$ near $\mu$), one must also adjoin the **omitted non-degeneracy hypothesis $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$** (and $B = B _ n \to \infty$ for empirical $\text{quantiles/}p$-values; counterexample when $V _ \theta = 0$: if $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $\theta = \mu^2$, $\theta _ 0 = 0$, and $\widehat{\theta} = \bar{Y}^2$, `Theorem 10.7` holds with $\mathrm{N}(0, 0) = \delta _ 0$, yet $n(\widehat{\theta} - 0) \xrightarrow{d} \chi _ 1^2 \gt 0$ while $n(\widehat{\theta}^\ast - \widehat{\theta}) = 2(\sqrt{n}\bar{Y})\sqrt{n}(\bar{Y}^\ast - \bar{Y}) + n(\bar{Y}^\ast - \bar{Y})^2 \Rightarrow 2 Z Z^\ast + Z^{\ast2}$ has a random $\text{non-}\chi _ 1^2$ conditional law so size does not converge to $\alpha$!). Under $V _ \theta = \sigma _ \theta^2 \gt 0$ and $ℍ _ 0 : \theta = \theta _ 0$: (1) **Studentized $t$-tests:** `Theorem 6.10` / `Theorem 7.11` gives $T = (\widehat{\theta} - \theta _ 0)/s(\widehat{\theta}) \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$ and `Theorem 6.7` gives $\vert T\vert \xrightarrow{d} \vert Z\vert$ (continuous CDF $2\Phi(x) - 1$ on $x \ge 0$, strictly increasing on $(0, \infty){}$), while `Result (10.19 bootstrap t-ratio normal limit)` and `Theorem 10.5` give $T^\ast \xrightarrow{d^\ast} Z$ and $\vert T^\ast\vert \xrightarrow{d^\ast} \vert Z\vert$; quantile convergence (van der Vaart (1998, Lemma 21.2)) yields $q _ \alpha^\ast \xrightarrow{p^\ast} z _ \alpha$, $q _ {1-\alpha}^\ast \xrightarrow{p^\ast} z _ {1-\alpha}$, and $\bar{q} _ {1-\alpha}^\ast \xrightarrow{p^\ast} z _ {1-\alpha/2}$, whence Slutsky gives $ℙ(T \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) \to 1 - \Phi(z _ {1-\alpha}) = \alpha$, $ℙ(T \lt q _ \alpha^\ast \mid ℍ _ 0) \to \Phi(z _ \alpha) = \alpha$, and $ℙ(\vert T\vert \gt \bar{q} _ {1-\alpha}^\ast \mid ℍ _ 0) \to ℙ(\vert Z\vert \gt z _ {1-\alpha/2}) = \alpha$ (and equivalently $ℙ(p^\ast \lt \alpha \mid ℍ _ 0) \to \alpha$ since $p^\ast = 1 - \Phi(\vert T\vert) + o _ {p^\ast}(1) \xrightarrow{d} \mathop{\mathrm{Uniform}}\nolimits(0, 1){}$). (2) **Nonstudentized tests:** Rescale both sides of the rejection event by $\sqrt{n}$: under $ℍ _ 0$, $\sqrt{n}(\widehat{\theta} - \theta _ 0) \xrightarrow{d} \sigma _ \theta Z$ (`Theorem 6.10`), while `Theorem 10.7` gives $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \sigma _ \theta Z$ and $\vert\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta})\vert \xrightarrow{d^\ast} \sigma _ \theta \vert Z\vert$; since $\sigma _ \theta \gt 0$ makes both limit CDFs continuous and strictly increasing on $ℝ$ and $(0, \infty)$ respectively, $\sqrt{n} q _ {1-\alpha}^\ast(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{p^\ast} \sigma _ \theta z _ {1-\alpha}$, $\sqrt{n} q _ \alpha^\ast(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{p^\ast} \sigma _ \theta z _ \alpha$, and $\sqrt{n}\bar{q} _ {1-\alpha}^\ast(\vert\widehat{\theta}^\ast - \widehat{\theta}\vert) \xrightarrow{p^\ast} \sigma _ \theta z _ {1-\alpha/2}$, so Slutsky gives $ℙ(\widehat{\theta} - \theta _ 0 \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) = ℙ(\sqrt{n}(\widehat{\theta} - \theta _ 0) \gt \sqrt{n}q _ {1-\alpha}^\ast \mid ℍ _ 0) \to ℙ(\sigma _ \theta Z \gt \sigma _ \theta z _ {1-\alpha}) = \alpha$ and $ℙ(\vert\widehat{\theta} - \theta _ 0\vert \gt \bar{q} _ {1-\alpha}^\ast \mid ℍ _ 0) \to ℙ(\sigma _ \theta \vert Z\vert \gt \sigma _ \theta z _ {1-\alpha/2}) = \alpha$.

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1199-1199; manuscript p. 287.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L2271-L2306). Also: [`theorem_10_16_size`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L2308-L2411)

---

### Theorem 10.17

**Depends on:** Definition (10.19 bootstrap t-ratio), Procedure (10.21 bootstrap t-test), hansen_2022_probabilitystatistics :: Theorem 9.11, hansen_2022_probabilitystatistics :: Theorem 9.12

**Regime.** i.i.d. smooth-function studentized statistic; inherited: Theorem 9.11 of the companion volume.

**Delivers.** Higher-order accuracy of the bootstrap critical value and of the null rejection probabilities of the asymptotic and bootstrap two-sided t-tests.

**Statement.**
**Theorem 10.17** Under the assumptions of Theorem 9.11 of *Probability and Statistics for Economists*,

$$
    q _ {1-\alpha}^{\ast}=\bar{z} _ {1-\alpha}+o _ {p}\left(n^{-1}\right)
$$

where $\bar{z} _ {\alpha}=\Phi^{-1}((1+\alpha) / 2)$ is the $\alpha^{th}$ quantile of $\vert Z\vert$. The asymptotic test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt\bar{z} _ {1-\alpha}$ " has accuracy

$$
    ℙ\left[\vert T\vert\gt\bar{z} _ {1-\alpha} \mid ℍ _ {0}\right]=1-\alpha+O\left(n^{-1}\right)
$$

and the bootstrap test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt q _ {1-\alpha}^{\ast}$ " has accuracy

$$
    ℙ\left[\vert T\vert\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right]=1-\alpha+o\left(n^{-1}\right) .
$$

**Proof.**
The reasoning is as follows. We have shown that the Edgeworth expansion for the absolute t-ratio takes the form

$$
    ℙ[\vert T\vert \leq x]=2 \Phi(x)-1+n^{-1} 2 p _ {2}(x)+o\left(n^{-1}\right) .
$$

This means the asymptotic test has accuracy of order $O\left(n^{-1}\right)$.

Given the Edgeworth expansion, the Cornish-Fisher expansion for the $\alpha^{th}$ quantile $q _ {\alpha}$ of the distribution of $\vert T\vert$ takes the form

$$
    q _ {\alpha}=\bar{z} _ {\alpha}+n^{-1} p _ {21}\left(\bar{z} _ {\alpha}\right)+o\left(n^{-1}\right) .
$$

The bootstrap quantile $q _ {\alpha}^{\ast}$ has the Cornish-Fisher expansion

$$
    \begin{aligned}
    q _ {\alpha}^{\ast} & =\bar{z} _ {\alpha}+n^{-1} p _ {21}^{\ast}\left(\bar{z} _ {\alpha}\right)+o\left(n^{-1}\right) \cr
    & =\bar{z} _ {\alpha}+n^{-1} p _ {21}\left(\bar{z} _ {\alpha}\right)+o _ {p}\left(n^{-1}\right) \cr
    & =q _ {\alpha}+o _ {p}\left(n^{-1}\right)
    \end{aligned}
$$

where $p _ {21}^{\ast}(x)$ is the same as $p _ {21}(x)$ except that the population moments are replaced by the corresponding sample moments. The bootstrap test has rejection probability, using the Edgeworth expansion Delta method (Theorem 11.12 of of *Probability and Statistics for Economists*)

$$
    \begin{aligned}
    ℙ\left[\vert T\vert\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right] & =ℙ\left[\vert T\vert+\left(q _ {1-\alpha}-q _ {1-\alpha}^{\ast}\right)\gt q _ {1-\alpha}\right] \cr
    & =ℙ\left[\vert T\vert\gt q _ {1-\alpha}\right]+o\left(n^{-1}\right) \cr
    & =1-\alpha+o\left(n^{-1}\right)
    \end{aligned}
$$

as claimed.

**Note (printed slip).** The two accuracy displays of the theorem print the null rejection probabilities as $1-\alpha+O\left(n^{-1}\right)$ and $1-\alpha+o\left(n^{-1}\right)$, and the last line of the argument prints $1-\alpha+o\left(n^{-1}\right)$. Each is the probability that $\vert T\vert$ exceeds a $(1-\alpha)$ quantile, whose leading term is $\alpha$, as in Theorem 10.16: read $\alpha+O\left(n^{-1}\right)$ and $\alpha+o\left(n^{-1}\right)$.

**Note (printed slip).** The argument cites “the Edgeworth expansion Delta method (Theorem 11.12 of Probability and Statistics for Economists)”, while Section 10.20 cites the same result as Theorem 9.12. In the companion manuscript of *Probability and Statistics for Economists* used here, the Delta Method for Edgeworth expansions is Theorem 9.13, in Chapter 9; the numbers printed in this chapter may follow another version of that book.

**Note (addendum).** The first display of the theorem prints $q _ {1-\alpha}^{\ast}=\bar{z} _ {1-\alpha}+o _ {p}\left(n^{-1}\right)$. The argument that follows gives $q _ {\alpha}^{\ast}=\bar{z} _ {\alpha}+n^{-1} p _ {21}\left(\bar{z} _ {\alpha}\right)+o _ {p}\left(n^{-1}\right)=q _ {\alpha}+o _ {p}\left(n^{-1}\right)$, where $q _ {\alpha}$ is the exact quantile of $\vert T\vert$. So the bootstrap critical value is within $o _ {p}\left(n^{-1}\right)$ of the exact quantile $q _ {1-\alpha}$, but only within $O _ {p}\left(n^{-1}\right)$ of the normal quantile $\bar{z} _ {1-\alpha}$. Were it within $o _ {p}\left(n^{-1}\right)$ of $\bar{z} _ {1-\alpha}$, the bootstrap and asymptotic tests would have the same accuracy and there would be no refinement.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.17`): In addition to repairing the three printed slips already flagged in the notes (null rejection probabilities $\alpha + O(n^{-1})$ and $\alpha + o(n^{-1})$ rather than $1 - \alpha + \dots$, companion-book reference `hansen_2022_probabilitystatistics :: Theorem 9.13` rather than Hansen (2022, printed Theorem 11.12), and $\bar{q} _ {1-\alpha}^\ast = \bar{z} _ {1-\alpha} + O _ p(n^{-1}){}$), adjoin $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$, $B = \infty$ (or $B _ n / n^2 \to \infty$ for the two-sided test), and **Cramér's condition** $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(i t' \widetilde{h}(Y _ 1))]\vert \lt 1$ (Hall (1992, Section 3.6 and Theorem 5.2)). For part 1 (one-sided test under $𝔼[\Vert h(Y _ 1)\Vert^6] \lt \infty$ and $g \in C^3$ near $\mu$), $ℙ(T \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) = 1 - ℙ(T \le q _ {1-\alpha}^\ast \mid ℍ _ 0) = 1 - (1 - \alpha + o(n^{-1/2})) = \alpha + o(n^{-1/2})$ directly by `Theorem 10.15` (and $\alpha + O(n^{-1})$ under 8th moments). For part 2 (symmetric two-sided test $\vert T\vert \gt \bar{q} _ {1-\alpha}^\ast$ under $𝔼[\Vert h(Y _ 1)\Vert^8] \lt \infty$ and $g \in C^4$ near $\mu$), `hansen_2022_probabilitystatistics :: Theorem 9.12` gives $ℙ(T \le x \mid ℍ _ 0) = \Phi(x) + n^{-1/2} p _ 1(x)\phi(x) + n^{-1} p _ 2(x)\phi(x) + o(n^{-1})$ uniformly in $x$, where $p _ 1(-x) = p _ 1(x)$ is even and $p _ 2(-x) = -p _ 2(x)$ is odd; hence for $x \gt 0$, $ℙ(\vert T\vert \le x \mid ℍ _ 0) = ℙ(T \le x) - ℙ(T \lt -x) = 2\Phi(x) - 1 + 2 n^{-1} p _ 2(x)\phi(x) + o(n^{-1})$, with the $n^{-1/2}$ term cancelling identically! By Hall (1992, Theorem 5.1 and Section 3.6), conditional on $𝒳 _ n$, $ℙ^\ast(\vert T^\ast\vert \le x) = 2\Phi(x) - 1 + 2 n^{-1} p _ 2^\ast(x)\phi(x) + o _ p(n^{-1})$, so Cornish–Fisher inversion (Hall (1992, eqs. 3.55–3.58)) gives $\bar{q} _ {1-\alpha} = \bar{z} _ {1-\alpha} - n^{-1} p _ 2(\bar{z} _ {1-\alpha}) + o(n^{-1})$ and $\bar{q} _ {1-\alpha}^\ast = \bar{z} _ {1-\alpha} - n^{-1} p _ 2^\ast(\bar{z} _ {1-\alpha}) + o _ p(n^{-1})$ where $\bar{z} _ {1-\alpha} = z _ {1-\alpha/2}$. Because $p _ 2^\ast(\bar{z} _ {1-\alpha}) - p _ 2(\bar{z} _ {1-\alpha}) = O _ p(n^{-1/2})$ enters multiplied by $n^{-1}$ (not $n^{-1/2}$!), we obtain $\Delta _ n = \bar{q} _ {1-\alpha}^\ast - \bar{q} _ {1-\alpha} = o _ p(n^{-1})$; assuming in addition the moderate-deviation tail $ℙ(\vert\Delta _ n\vert \gt n^{-1}\epsilon) = o(n^{-1})$, `hansen_2022_probabilitystatistics :: Theorem 9.13` at rate $a _ n = n$ yields $ℙ(\vert T\vert \gt \bar{q} _ {1-\alpha}^\ast \mid ℍ _ 0) = \alpha + o(n^{-1})$.

**Note.** The argument is in the running text on working-copy lines 1223–1257. Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1203-1219; proof lines 1223-1257; manuscript p. 288.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L896-L1075). Proved: the result, given the Edgeworth expansions of the statistic and of its bootstrap version. Not proved: those expansions. Also: [`theorem_10_17_of_tail`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L1606-L1670), [`theorem_10_17_quantiles`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L1077-L1215)

---

### Procedure (10.22 bootstrap Wald test)

**Depends on:** Definition (10.21 bootstrap p-value)

**Statement.**
If $\theta$ is a vector then to test $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ at size $\alpha$, a common test is based on the Wald statistic $W=\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)$ where $\widehat{\theta}$ is an estimator of $\theta$ and $\widehat{𝑽} _ {\widehat{\theta}}$ is a covariance matrix estimator. For a bootstrap test we use the bootstrap algorithm to calculate the critical value.

The bootstrap algorithm samples with replacement from the dataset. Given a bootstrap sample the bootstrap estimator $\widehat{\theta}^{\ast}$ and covariance matrix estimator $\widehat{𝑽} _ {\widehat{\theta}}^{\ast}$ are calculated. Given these values the bootstrap Wald statistic is

$$
    W^{\ast}=\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{\ast-1}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) .
$$

As for the t-test it is essential that the bootstrap Wald statistic $W^{\ast}$ is centered at the sample estimator $\widehat{\theta}$ instead of the hypothesized value $\theta _ {0}$. This is because $\widehat{\theta}$ is the true value in the bootstrap universe.

Based on $B$ bootstrap replications we calculate the $\alpha^{th}$ quantile $q _ {\alpha}^{\ast}$ of the distribution of the bootstrap Wald statistics $W^{\ast}$. The bootstrap test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $W\gt q _ {1-\alpha}^{\ast}$. More commonly, we calculate a bootstrap p-value. This is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace W^{\ast}(b)\gt W\right\rbrace .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $W^\ast$ on each bootstrap draw requires $\widehat{𝑽} _ {\widehat{\theta}}^\ast \gt 0$ (strictly positive definite $q \times q$ covariance estimator; on finite-sample draws where $\widehat{𝑽} _ {\widehat{\theta}}^\ast$ is singular, define $W^\ast$ via the Moore–Penrose pseudoinverse $(\widehat{𝑽} _ {\widehat{\theta}}^\ast)^+$ or design trimming (10.34)). Under the multivariate smooth-function or regression hypotheses of `Theorem 10.7` / `Theorem 10.18` with $𝑽 _ \theta = 𝑹'𝑽 _ \beta 𝑹 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑹) = q$), $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑽 _ \theta)$ and $n\widehat{𝑽} _ {\widehat{\theta}}^\ast \xrightarrow{p^\ast} 𝑽 _ \theta \gt 0$, so Bootstrap Slutsky and `Theorem 10.5` give $W^\ast \xrightarrow{d^\ast} \chi _ q^2$, establishing first-order validity $ℙ(W \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) \to \alpha$ as $n, B \to \infty$.

**Note.** Section 10.22 Wald-Type Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1261-1275; manuscript p. 288-289.

---

### Result (10.22 accuracy of the bootstrap Wald test)

**Depends on:** Procedure (10.22 bootstrap Wald test)

**Regime.** Vector restrictions and the stated conditions for an Edgeworth expansion for the refinement.

**Delivers.** Asymptotic size and higher-order accuracy for the Wald test.

**Statement.**
The asymptotic performance of the Wald test mimics that of the t-test. In general, the bootstrap Wald test is first-order correct (achieves the correct size asymptotically) and under conditions for which an Edgeworth expansion exists, has accuracy

$$
    ℙ\left[W\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right]=1-\alpha+o\left(n^{-1}\right)
$$

and thus achieves a refinement relative to the asymptotic Wald test.

**Proof.** Not proved in source.

**Note (printed slip).** The display prints $ℙ\left[W\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right]=1-\alpha+o\left(n^{-1}\right)$. The test rejects when $W$ exceeds the $(1-\alpha)$ quantile and has size $\alpha$: read $\alpha+o\left(n^{-1}\right)$.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.22 accuracy of the bootstrap Wald test)`): Read the null rejection probability as $ℙ[W \gt q _ {1-\alpha}^\ast \mid ℍ _ 0] = \alpha + o(n^{-1})$ (fixing the printed $1 - \alpha$). Assume the multivariate smooth-function model $\widehat{\theta} = g(\bar{h}) \in ℝ^q$ (or OLS regression under `Assumption 7.2`–`Assumption 7.4` with $𝔼[\Vert X _ 1\Vert^{16}] \lt \infty$ and $𝔼[\vert e _ 1\vert^{16}] \lt \infty$ as in `Theorem 7.15`, which corresponds to $𝔼[\Vert h(Y _ 1)\Vert^8] \lt \infty$ for the quadratic regressors/cross-products in $h$), $g \in C^4$ near $\mu$ with full-rank Jacobian, $𝑽 _ \theta \gt 0$, $B = \infty$ (or $B _ n / n^2 \to \infty$), and **Cramér's condition** $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(i t' \widetilde{h}(Y _ 1))]\vert \lt 1$ on the stacked vector $\widetilde{h}(Y _ 1)$ of first and second moments (Chandra and Ghosh (1979, Theorem 2); Hall (1992, Section 4.2.2)). Under $ℍ _ 0 : \theta = \theta _ 0$, the vector studentized root $U _ n = (n\widehat{𝑽} _ {\widehat{\theta}})^{-1/2}\sqrt{n}(\widehat{\theta} - \theta _ 0) \in ℝ^q$ admits a multivariate formal Edgeworth density expansion $\phi _ q(u)[1 + n^{-1/2} P _ 1(u) + n^{-1} P _ 2(u) + \dots]$ valid for symmetric convex Borel sets (Bhattacharya and Ghosh (1978, Theorem 2)), where $P _ 1(-u) = -P _ 1(u)$ is an *odd* degree-3 polynomial and $P _ 2(-u) = P _ 2(u)$ is an *even* degree-6 polynomial! Integrating over the origin-symmetric ball $B _ q(0, x^{1/2}) = \lbrace u \in ℝ^q : u'u \le x\rbrace$ ($x \gt 0$) kills every odd polynomial identically ($\int _ {\Vert u\Vert^2 \le x} P _ 1(u)\phi _ q(u)\thinspace du = 0$), yielding the $\chi _ q^2$ Edgeworth expansion in integer powers of $n^{-1}$: $ℙ(W \le x \mid ℍ _ 0) = F _ {\chi _ q^2}(x) + n^{-1} p _ W(x) f _ {\chi _ q^2}(x) + o(n^{-1})$ uniformly in $x \gt 0$ (Chandra and Ghosh (1979, Theorem 2)). By the multivariate analogue of Hall (1992, Theorem 5.1), the bootstrap Wald statistic $W^\ast = \Vert U _ n^\ast\Vert^2$ satisfies $ℙ^\ast(W^\ast \le x) = F _ {\chi _ q^2}(x) + n^{-1} p _ W^\ast(x) f _ {\chi _ q^2}(x) + o _ p(n^{-1})$ where $p _ W^\ast(x) - p _ W(x) = O _ p(n^{-1/2})$ replaces population cumulants up to fourth order by sample cumulants; inverting around the $\chi _ q^2$ quantile $c _ {1-\alpha} = F _ {\chi _ q^2}^{-1}(1 - \alpha)$ gives $q _ {1-\alpha} = c _ {1-\alpha} - n^{-1} p _ W(c _ {1-\alpha}) + o(n^{-1})$ and $q _ {1-\alpha}^\ast = c _ {1-\alpha} - n^{-1} p _ W^\ast(c _ {1-\alpha}) + o _ p(n^{-1})$, so $q _ {1-\alpha}^\ast - q _ {1-\alpha} = -n^{-1}(p _ W^\ast(c _ {1-\alpha}) - p _ W(c _ {1-\alpha})) + o _ p(n^{-1}) = o _ p(n^{-1})$; assuming in addition the tail bound $ℙ(\vert q _ {1-\alpha}^\ast - q _ {1-\alpha}\vert \gt n^{-1}\epsilon) = o(n^{-1})$ for every ${\epsilon \gt 0}$, `hansen_2022_probabilitystatistics :: Theorem 9.13` yields $ℙ(W \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) = \alpha + o(n^{-1})$ ($O(n^{-3/2})$ or $O(n^{-2})$ by parity under 10th moments, vs $O(n^{-1})$ for the asymptotic $\chi _ q^2$ Wald test!).

**Note.** Section 10.22 Wald-Type Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1277-1283; manuscript p. 289.

**Note (references).** (1) Bhattacharya, Rabi N. and Jayanta K. Ghosh (1978): “On the validity of the formal Edgeworth expansion,” *The Annals of Statistics*, 6, 434-451. · [DOI 10.1214/aos/1176344134](https://doi.org/10.1214/aos/1176344134) (2) Chandra, Tapas K. and Jayanta K. Ghosh (1979): “Valid asymptotic expansions for the likelihood ratio statistic and other perturbed chi-square variables,” *Sankhyā, Series A*, 41, 22-47. · No DOI, ISBN or JSTOR identifier found. (3) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L1270-L1310). Proved: the result, given the Edgeworth expansions of the statistic and of its bootstrap version. Not proved: those expansions.

---

### Definition (10.23 criterion-based statistic)

**Depends on:** none

**Statement.**
A criterion-based estimator takes the form

$$
    \widehat{\beta}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} J(\beta)
$$

for some criterion function $J(\beta)$. This includes least squares, maximum likelihood, and minimum distance. Given a hypothesis $ℍ _ {0}: \theta=\theta _ {0}$ where $\theta=r(\beta)$, the restricted estimator which satisfies $ℍ _ {0}$ is

$$
    \widetilde{\beta}=\underset{r(\beta)=\theta _ {0}}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
$$

A criterion-based statistic to test $ℍ _ {0}$ is

$$
    J=\min _ {r(\beta)=\theta _ {0}} J(\beta)-\min _ {\beta} J(\beta)=J(\widetilde{\beta})-J(\widehat{\beta}) .
$$

A criterion-based test rejects $ℍ _ {0}$ for large values of $J$. A bootstrap test uses the bootstrap algorithm to calculate the critical value.

**Note (addendum).** Mathematical completion: Existence and measurability of $\widehat{\beta} \in \mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℬ} J(\beta)$ and $\widetilde{\beta} \in \mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℬ,\thinspace r(\beta) = \theta _ 0} J(\beta)$ hold when $ℬ \subset ℝ^k$ is compact, $\lbrace \beta \in ℬ : r(\beta) = \theta _ 0 \rbrace$ is nonempty ($r$ continuous), and $\beta \mapsto J(\beta)$ is a Carathéodory integrand (Jennrich (1969, Lemma 2)), guaranteeing $J = J(\widetilde{\beta}) - J(\widehat{\beta}) \ge 0$ deterministically by set inclusion $\lbrace\beta \in ℬ : r(\beta) = \theta _ 0\rbrace \subset ℬ$.

**Note.** Section 10.23 Criterion-Based Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1288-1306; manuscript p. 289.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)

---

### Procedure (10.23 bootstrap criterion test)

**Depends on:** Definition (10.23 criterion-based statistic)

**Statement.**
In this context we need to be a bit thoughtful about how to construct bootstrap versions of $J$. It might seem natural to construct the exact same statistic on the bootstrap samples as on the original sample, but this is incorrect. It makes the same error as calculating a t-ratio or Wald statistic centered at the hypothesized value. In the bootstrap universe, the true value of $\theta$ is not $\theta _ {0}$, rather it is $\widehat{\theta}=r(\widehat{\beta})$. Thus when using the nonparametric bootstrap, we want to impose the constraint $r(\beta)=r(\widehat{\beta})=\widehat{\theta}$ to obtain the bootstrap version of $J$.

Thus, the correct way to calculate a bootstrap version of $J$ is as follows. Generate a bootstrap sample by random sampling from the dataset. Let $J^{\ast}(\beta)$ be the the bootstrap version of the criterion. On a bootstrap sample calculate the unrestricted estimator $\widehat{\beta}^{\ast}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} J^{\ast}(\beta)$ and the restricted version $\widetilde{\beta}^{\ast}= \underset{r(\beta)=\widehat{\theta}}{\mathop{\mathrm{argmin}}\nolimits} J^{\ast}(\beta)$ where $\widehat{\theta}=r(\widehat{\beta})$. The bootstrap statistic is

$$
    J^{\ast}=\min _ {r(\beta)=\widehat{\theta}} J^{\ast}(\beta)-\min _ {\beta} J^{\ast}(\beta)=J^{\ast}\left(\widetilde{\beta}^{\ast}\right)-J^{\ast}\left(\widehat{\beta}^{\ast}\right) .
$$

Calculate $J^{\ast}$ on each bootstrap sample. Take the $1-\alpha^{th}$ quantile $q _ {1-\alpha}^{\ast}$. The bootstrap test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $J\gt q _ {1-\alpha}^{\ast}$. The bootstrap p-value is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace J^{\ast}(b)\gt J\right\rbrace .
$$

**Note (addendum).** Mathematical completion: Under standard smooth M-estimation regularity (Newey and McFadden (1994, Theorem 3.1 and Section 9)): $\beta _ 0 \in \mathop{\mathrm{int}}\nolimits(ℬ)$, $r$ $C^2$ near $\beta _ 0$ with $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ 0)) = q$, $n^{-1}J _ n(\beta)$ twice continuously differentiable near $\beta _ 0$ with $\nabla^2 (n^{-1}J _ n(\beta _ 0)) \xrightarrow{p} 𝑯 \gt 0$, and $\sqrt{n}\nabla(n^{-1}J _ n(\beta _ 0)) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Omega})$, a second-order Lagrange-multiplier Taylor expansion under $ℍ _ 0 : r(\beta _ 0) = \theta _ 0$ gives $2n J _ n = Z _ n' 𝑨 Z _ n + o _ p(1) \xrightarrow{d} \sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ where $Z _ n \xrightarrow{d} \mathrm{N}(0, 𝑰 _ q)$ and $\lambda _ 1, \dots, \lambda _ q \ge 0$ are the eigenvalues of $(𝑹'𝑯^{-1}𝑹)^{-1}(𝑹'𝑯^{-1}\boldsymbol{\Omega}𝑯^{-1}𝑹)$. Imposing $r(\beta) = \widehat{\theta} = r(\widehat{\beta})$ on $J _ n^\ast(\beta)$ ensures the bootstrap score at $\widehat{\beta}$ is recentered ($\nabla J _ n^\ast(\widehat{\beta}) = \nabla J _ n^\ast(\widehat{\beta}) - \nabla J _ n(\widehat{\beta}){}$) so $2n J _ n^\ast \xrightarrow{d^\ast} \sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ is **first-order valid even when $\boldsymbol{\Omega} \neq 𝑯$** (where the asymptotic $\chi _ q^2$ test is invalid because $\lambda _ j \neq 1$!), while achieving a higher-order $o(n^{-1})$ Edgeworth refinement when $2n J _ n$ *is* asymptotically $\chi _ q^2$-pivotal ($\boldsymbol{\Omega} = c𝑯$, as in correctly specified LR, homoskedastic $F$, or optimal 2-step GMM criterion tests with recentered moments Hall and Horowitz (1996)). Note that for overidentified GMM criteria, Hall and Horowitz (1996) show one must also recenter the bootstrap moment function $g _ i^\ast(\beta) - \bar{g} _ n(\widehat{\beta})$ so the sample overidentifying moments vanish in the bootstrap population!

**Note.** Section 10.23 Criterion-Based Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1308-1320; manuscript p. 289-290.

**Note (references).** (1) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Procedure (10.24 parametric bootstrap)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
Throughout this chapter we have described the most popular form of the bootstrap known as the nonparametric bootstrap. However there are other forms of the bootstrap algorithm including the parametric bootstrap. This is appropriate when there is a full parametric model for the distribution as in likelihood estimation.

First, consider the context where the model specifies the full distribution of the random vector $Y$, e.g. $Y \sim F(y \mid \beta)$ where the distribution function $F$ is known but the parameter $\beta$ is unknown. Let $\widehat{\beta}$ be an estimator of $\beta$ such as the maximum likelihood estimator. The parametric bootstrap algorithm generates bootstrap observations $Y _ {i}^{\ast}$ by drawing random vectors from the distribution function $F(y \mid \widehat{\beta})$. When this is done, the true value of $\beta$ in the bootstrap universe is $\widehat{\beta}$. Everything which has been discussed in the chapter can be applied using this bootstrap algorithm.

Second, consider the context where the model specifies the conditional distribution of the random vector $Y$ given the random vector $X$, e.g. $Y \mid X \sim F(y \mid X, \beta)$. An example is the normal linear regression model, where $Y \mid X \sim \mathrm{\nobreakspace N}\left(X^{\prime} \beta, \sigma^{2}\right)$. In this context we can hold the regressors $X _ {i}$ fixed and then draw the bootstrap observations $Y _ {i}^{\ast}$ from the conditional distribution $F\left(y \mid X _ {i}, \widehat{\beta}\right)$. In the example of the normal regression model this is equivalent to drawing a normal error $e _ {i}^{\ast} \sim \mathrm{\nobreakspace N}\left(0, \widehat{\sigma}^{2}\right)$ and then setting $Y _ {i}^{\ast}=X _ {i}^{\prime} \widehat{\beta}+ e _ {i}^{\ast}$. Again, in this algorithm the true value of $\beta$ is $\widehat{\beta}$ and everything which is discussed in this chapter can be applied as before.

**Note (addendum).** Mathematical completion: First-order asymptotic validity of the parametric bootstrap $Y _ i^\ast \stackrel{\mathrm{i.i.d.}}{\sim} F(\cdot \mid \widehat{\beta} _ n)$ requires **locally uniform** weak convergence along drifting parameter sequences $\beta _ n = \beta _ 0 + O(n^{-1/2})$ (rather than pointwise convergence at fixed $\beta _ 0$ alone!), formalized via local asymptotic normality (LAN) and Le Cam's third lemma in van der Vaart (1998, Section 23.2, Example 23.7): if $\lbrace P _ \beta : \beta \in \Theta\rbrace$ is quadratic-mean differentiable at $\beta _ 0 \in \mathop{\mathrm{int}}\nolimits(\Theta)$ with nonsingular Fisher information $𝑰 _ {\beta _ 0} \gt 0$ and $\sqrt{n}(\widehat{\beta} _ n - \beta _ 0) = O _ p(1)$, contiguity of $P _ {\widehat{\beta} _ n}^{\otimes n}$ and $P _ {\beta _ 0}^{\otimes n}$ yields $\sqrt{n}(\widehat{\beta} _ n^\ast - \widehat{\beta} _ n) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑰 _ {\beta _ 0}^{-1})$. Conversely, if the parametric family $F(\cdot \mid \beta)$ is misspecified (e.g. normal homoskedastic bootstrap $e _ i^\ast \sim \mathrm{N}(0, \widehat{\sigma}^2)$ when $𝔼[e _ i^2 \mid X _ i]$ is heteroskedastic), $\sqrt{n}(\widehat{\beta} _ n^\ast - \widehat{\beta} _ n) \xrightarrow{d^\ast} \mathrm{N}(0, \sigma^2 𝑸 _ {XX}^{-1}) \neq \mathrm{N}(0, 𝑽 _ \beta)$ is first-order inconsistent for QMLE inference.

**Note.** Section 10.24 Parametric Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1352-1356; manuscript p. 290-291.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Procedure (10.24 restricted parametric bootstrap)

**Depends on:** Procedure (10.24 parametric bootstrap), Definition (10.23 criterion-based statistic)

**Statement.**
Third, consider tests of the hypothesis $r(\beta)=\theta _ {0}$. In this context we can also construct a restricted estimator $\widetilde{\beta}$ (for example the restricted MLE) which satisfies the hypothesis $r(\widetilde{\beta})=\theta _ {0}$. Then we can generate bootstrap samples by simulating from the distribution $Y _ {i}^{\ast} \sim F(y \mid \widetilde{\beta})$, or in the conditional context from $Y _ {i}^{\ast} \sim F\left(y \mid X _ {i}, \widetilde{\beta}\right)$. When this is done the true value of $\beta$ in the bootstrap is $\widetilde{\beta}$ which satisfies the hypothesis. So in this context the correct values of the bootstrap statistics are

$$
    \begin{gathered}
    T^{\ast}=\frac{\widehat{\theta}^{\ast}-\theta _ {0}}{s\left(\widehat{\theta}^{\ast}\right)} \cr
    W^{\ast}=\left(\widehat{\theta}^{\ast}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{\ast-1}\left(\widehat{\theta}^{\ast}-\theta _ {0}\right) \cr
    J^{\ast}=\min _ {r(\beta)=\theta _ {0}} J^{\ast}(\beta)-\min _ {\beta} J^{\ast}(\beta) \cr
    \mathrm{LR}^{\ast}=2\left(\max _ {\beta} \ell _ {n}^{\ast}(\beta)-\max _ {r(\beta)=\theta _ {0}} \ell _ {n}^{\ast}(\beta)\right)
    \end{gathered}
$$

and

$$
    \mathrm{F}^{\ast}=\frac{\left(\widetilde{\sigma}^{\ast 2}-\widehat{\sigma}^{\ast 2}\right) / q}{\widehat{\sigma}^{\ast 2} /(n-k)}
$$

where $\widehat{\sigma}^{\ast 2}$ is the unrestricted estimator on the bootstrap sample and $\widetilde{\sigma}^{\ast 2}$ is the restricted estimator which imposes the restriction $𝑹^{\prime} \beta=\theta _ {0}$.

**Note (addendum).** Mathematical completion: Under $ℍ _ 0 : r(\beta _ 0) = \theta _ 0$ in a correctly specified quadratic-mean differentiable model with $\sqrt{n}(\widetilde{\beta} _ n - \beta _ 0) = O _ p(1)$ and $r(\widetilde{\beta} _ n) = \theta _ 0$, simulating $Y _ i^\ast \sim F(\cdot \mid \widetilde{\beta} _ n)$ places the bootstrap data-generating process *inside* the null hypothesis, so centering $T^\ast, W^\ast, J^\ast, \mathrm{LR}^\ast, \mathrm{F}^\ast$ at $\theta _ 0$ is exact; moreover, whenever the test statistic is **exact finite-sample pivotal** across $\lbrace\beta : r(\beta) = \theta _ 0\rbrace$ (as holds for $\vert T\vert$ and $\mathrm{F}$ in the normal linear regression model with fixed $𝑿$, where $T^\ast \mid 𝑿 \sim t _ {n-k}$ and $\mathrm{F}^\ast \mid 𝑿 \sim F _ {q, n-k}$ do not depend on $(\widetilde{\beta}, \widetilde{\sigma}^2)$ at all!), the $(B+1)$-adjusted restricted parametric bootstrap test is an exact finite-sample Monte Carlo test (Dufour (2006, Proposition 2.2)) with $ℙ(\widetilde{p} _ B^\ast \le \alpha \mid ℍ _ 0) = \alpha$ whenever $(B+1)\alpha \in ℕ$!

**Note.** Section 10.24 Parametric Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1358-1375; manuscript p. 291.

**Note (references).** (1) Dufour, Jean-Marie (2006): “Monte Carlo tests with nuisance parameters: A general approach to finite-sample inference and nonstandard asymptotics,” *Journal of Econometrics*, 133, 443-477. · [DOI 10.1016/j.jeconom.2005.06.007](https://doi.org/10.1016/j.jeconom.2005.06.007)

---

### Procedure (10.25 selecting bootstrap replications)

**Depends on:** Procedure (10.6 nonparametric bootstrap)

**Statement.**
How many bootstrap replications should be used? There is no universally correct answer as there is a trade-off between accuracy and computation cost. Computation cost is essentially linear in $B$. Accuracy (either standard errors or p-values) is proportional to $B^{-1 / 2}$. Improved accuracy can be obtained but only at a higher computational cost.

In most empirical research, most calculations are quick and investigatory, not requiring full accuracy. But final results (those going into the final version of the paper) should be accurate. Thus it seems reasonable to use asymptotic and/or bootstrap methods with a modest number of replications for daily calculations, but use a much larger $B$ for the final version.

In particular, for final calculations, $B=10,000$ is desired, with $B=1000$ a minimal choice. In contrast, for daily quick calculations values as low as $B=100$ may be sufficient for rough estimates.

**Note (addendum).** Mathematical completion: Quantitatively (Andrews and Buchinsky (2000, Theorem 1)), for a nominal $\text{level-}\alpha$ test or $(1-\alpha)$ quantile at continuous limit density $f _ \xi(\xi _ {1-\alpha}) \gt 0$, the conditional asymptotic distribution of the $B$-draw quantile error as $B \to \infty$ is $\sqrt{B}(q _ {1-\alpha,B}^\ast - q _ {1-\alpha,\infty}^\ast) \mid 𝒳 _ n \xrightarrow{d^\ast} \mathrm{N}\negthinspace\left(0, \frac{\alpha(1-\alpha)}{f _ \xi(\xi _ {1-\alpha})^2}\right)$, while the conditional simulation error of $p _ B^\ast$ around $p _ \infty^\ast$ satisfies $\sqrt{B}(p _ B^\ast - p _ \infty^\ast) \mid 𝒳 _ n \xrightarrow{d^\ast} \mathrm{N}(0, p _ \infty^\ast(1 - p _ \infty^\ast))$; choosing $B$ so $(B + 1)\alpha \in ℕ$ (e.g. $B = 9{,}999$ rather than $10{,}000$) avoids fractional-order-statistic interpolation bias (Hall (1986)).

**Note.** Section 10.25 How Many Bootstrap Replications? Source passage: Ch_10/Ch_10.md, lines 1381-1385; manuscript p. 291.

**Note (references).** (1) Andrews, Donald W. K. and Moshe Buchinsky (2000): “A three-step method for choosing the number of bootstrap repetitions,” *Econometrica*, 68, 23-51. · [DOI 10.1111/1468-0262.00092](https://doi.org/10.1111/1468-0262.00092) (2) Hall, Peter (1986): “On the number of bootstrap simulations required to construct a confidence interval,” *The Annals of Statistics*, 14, 1453-1462. · [DOI 10.1214/aos/1176350169](https://doi.org/10.1214/aos/1176350169)

---

### Procedure (10.26 setting the bootstrap seed)

**Depends on:** Procedure (10.6 nonparametric bootstrap)

**Statement.**
Computers do not generate true random numbers but rather pseudo-random numbers generated by a deterministic algorithm. The algorithms generate sequences which are indistinguishable from random sequences so this is not a worry for bootstrap applications.

The methods, however, necessarily require a starting value known as a "seed". Some packages (including Stata and MATLAB) implement this with a default seed which is reset each time the statistical package is started. This means if you start the package fresh, run a bootstrap program (e.g. a "do" file in Stata), exit the package, restart the package and then rerun the bootstrap program, you should obtain exactly the same results. If you instead run the bootstrap program (e.g. "do" file) twice sequentially without restarting the package, the seed is not reset so a different set of pseudo-random numbers will be generated and the results from the two runs will be different.

The R package has a different implementation. When R is loaded the random number seed is generated based on the computer's clock (which results in an essentially random starting seed). Therefore if you run a bootstrap program in R, exit, restart, and rerun, you will obtain a different set of random draws and therefore a different bootstrap result.

Packages allow users to set their own seed. (In Stata, the command is `set seed #`. In MATLAB the command is `rng(#)`. In R the command is `set.seed(#)`.) If the seed is set to a specific number at the start of a file then the exact same pseudo-random numbers will be generated each time the program is run. If this is the case, the results of a bootstrap calculation (standard error or test) will be identical across computer runs.

The fact that the bootstrap results can be fixed by setting the seed in the replication file has motivated many researchers to follow this choice. They set the seed at the start of the replication file so that repeated executions result in the same numerical findings.

Fixing seeds, however, should be done cautiously. It may be a wise choice for a final calculation (when a paper is finished) but is an unwise choice for daily calculations. If you use a small number of replications in your preliminary work, say $B=100$, the bootstrap calculations will be inaccurate. But as you run your results again and again (as is typical in empirical projects) you will obtain the same numerical standard errors and test results, giving you a false sense of stability and accuracy. If instead a different seed is used each time the program is run then the bootstrap results will vary across runs, and you will observe that the results vary across these runs, giving you important and meaningful information about the (lack of) accuracy in your results. One way to ensure this is to set the seed according to the current clock. In MATLAB use the command ``rng(`shuffle')``. In R use `set.seed(seed=NULL)`. Stata does not have this option.

These considerations lead to a recommended hybrid approach. For daily empirical investigations do not fix the bootstrap seed in your program unless you have it set by the clock. For your final calculations set the seed to a specific arbitrary choice, and set $B=10,000$ so that the results are insensitive to the seed.

**Note (addendum).** The MATLAB command is typeset as rng(‘shuffle’), with an opening and a closing quotation mark around shuffle. When typing it, use two straight single quotes: `rng('shuffle')`.

**Note (addendum).** Mathematical completion: Formally, fixing a deterministic pseudo-random number generator seed $\varsigma _ 0 \in ℕ$ selects a single fixed point $\omega _ 0^\ast \in \Omega^\ast$ on the auxiliary simulation space, collapsing the conditional simulation variance $\mathop{\mathrm{var}}\nolimits^\ast(p _ B^\ast \mid 𝒳 _ n) = p _ \infty^\ast(1 - p _ \infty^\ast)/B$ across reruns to zero while leaving the conditional root-mean-square error $𝔼^\ast[(p _ B^\ast - p _ \infty^\ast)^2 \mid 𝒳 _ n]^{1/2} = \sqrt{p _ \infty^\ast(1 - p _ \infty^\ast)/B}$ unchanged; taking $B$ large (e.g. $B \ge 9{,}999$) ensures $\vert p _ B^\ast(\omega, \omega _ 0^\ast) - p _ \infty^\ast(\omega)\vert = O _ {p^\ast}(B^{-1/2})$ is negligible prior to locking $\varsigma _ 0$ for reproducibility.

**Note.** Section 10.26 Setting the Bootstrap Seed. Source passage: Ch_10/Ch_10.md, lines 1393-1405; manuscript p. 292.

---

### Definition (10.27 pairs bootstrap)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
The nonparametric bootstrap algorithm, as described before, samples observations randomly with replacement from the dataset, creating the bootstrap sample $\left\lbrace\left(Y _ {1}^{\ast}, X _ {1}^{\ast}\right), \ldots,\left(Y _ {n}^{\ast}, X _ {n}^{\ast}\right)\right\rbrace$, or in matrix notation $\left(𝒀^{\ast}, 𝑿^{\ast}\right)$ It is important to recognize that entire observations (pairs of $Y _ {i}$ and $X _ {i}$ ) are sampled. This is often called the **pairs bootstrap**.

Given this bootstrap sample, we calculate the regression estimator

$$
    \widehat{\beta}^{\ast}=\left(𝑿^{\ast \prime} 𝑿^{\ast}\right)^{-1}\left(𝑿^{\ast \prime} 𝒀^{\ast}\right) . \qquad (10.32)
$$

This is repeated $B$ times. The bootstrap standard errors are the standard deviations across the draws and confidence intervals are constructed from the empirical quantiles across the draws.

**Note (addendum).** Mathematical completion: On $(\Omega \times \Omega^\ast)$, the bootstrap design Gram matrix $𝑿^{\ast\prime}𝑿^\ast = \sum _ {i=1}^n X _ i^\ast X _ i^{\ast\prime} = \sum _ {j=1}^n N _ j^\ast X _ j X _ j'$ has strictly positive conditional probability of singularity for **every finite $n \ge 2$ whenever $k \ge 2$**: indeed, on the event $\lbrace I _ 1^\ast = \dots = I _ n^\ast\rbrace$ (conditional probability $n \cdot n^{-n} = n^{-(n-1)} \gt 0$), $\mathop{\mathrm{rank}}\nolimits(𝑿^{\ast\prime}𝑿^\ast) \le 1 \lt k$, so $(𝑿^{\ast\prime}𝑿^\ast)^{-1}$ does not exist everywhere on $\Omega \times \Omega^\ast$! In Lean 4, (10.32) is globally defined using the Moore–Penrose pseudoinverse $(𝑿^{\ast\prime}𝑿^\ast)^+𝑿^{\ast\prime}𝒀^\ast$ or the eigenvalue-trimming rule (10.34), while under `Assumption 7.1` ($𝑸 _ {XX} = 𝔼[XX'] \gt 0$), `Theorem 10.2` and continuity of $\lambda _ {\min}(\cdot)$ imply $ℙ^\ast(𝑿^{\ast\prime}𝑿^\ast \gt 0) \xrightarrow{p} 1$ as $n \to \infty$ (Freedman (1981, Theorem 3.1)).

**Note.** Section 10.27 Bootstrap Regression. Source passage: Ch_10/Ch_10.md, lines 1411-1419; manuscript p. 293.

**Note (references).** (1) Freedman, David A. (1981): “Bootstrapping regression models,” *The Annals of Statistics*, 9, 1218-1228. · [DOI 10.1214/aos/1176345638](https://doi.org/10.1214/aos/1176345638)

---

### Result (10.27 empirical projection coefficient)

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.10 bootstrap probability and expectation)

**Regime.** Pairs drawn from the empirical distribution, invertible original sample design matrix.

**Delivers.** OLS equals the bootstrap population projection coefficient and the bootstrap errors are observed residuals.

**Statement.**
We see that the true value in the bootstrap distribution is the least squares estimator $\widehat{\beta}$.

The bootstrap observations satisfy the projection equation

$$
    \begin{aligned}
    Y _ {i}^{\ast} & =X _ {i}^{\ast \prime} \widehat{\beta}+e _ {i}^{\ast}  \qquad (10.33)\cr
    𝔼^{\ast}\left[X _ {i}^{\ast} \mkern0mu e _ {i}^{\ast}\right] & =0 .
    \end{aligned}
$$

For each bootstrap pair $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right)=\left(Y _ {j}, X _ {j}\right)$ the true error $e _ {i}^{\ast}=\widehat{e} _ {j}$ equals the least squares residual from the original dataset. This is because each bootstrap pair corresponds to an actual observation.

**Proof.**
What is the nature of the bootstrap distribution of $\widehat{\beta}^{\ast}$ ? It is useful to start with the distribution of the bootstrap observations $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right)$, which is the discrete distribution which puts mass ${1} / n$ on each observation pair $\left(Y _ {i}, X _ {i}\right)$. The bootstrap universe can be thought of as the empirical scatter plot of the observations. The true value of the projection coefficient in this bootstrap universe is

$$
    \left(𝔼^{\ast}\left[X _ {i}^{\ast} \mkern0mu X _ {i}^{\ast \prime}\right]\right)^{-1}\left(𝔼^{\ast}\left[X _ {i}^{\ast} \mkern0mu Y _ {i}^{\ast}\right]\right)=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right)=\widehat{\beta} .
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.27 empirical projection coefficient)`): Assuming $𝑿'𝑿 = \sum _ {j=1}^n X _ j X _ j' \gt 0$ on the observed sample, conditional expectation under $P _ n$ yields $𝔼^\ast[X _ i^\ast X _ i^{\ast\prime}] = \frac{1}{n}𝑿'𝑿 \gt 0$, $𝔼^\ast[X _ i^\ast Y _ i^\ast] = \frac{1}{n}𝑿'𝒀$, and for $e _ i^\ast = Y _ i^\ast - X _ i^{\ast\prime}\widehat{\beta} = \widehat{e} _ {I _ i^\ast}$, the sample OLS normal equations $𝑿'\widehat{𝒆} = 0$ (`Theorem 3.2`) give $𝔼^\ast[X _ i^\ast e _ i^\ast] = \frac{1}{n}\sum _ {j=1}^n X _ j \widehat{e} _ j = 0$ identically! Crucially, note that while pairs bootstrap satisfies the **linear projection** orthogonality $𝔼^\ast[X _ i^\ast e _ i^\ast] = 0$, it generally **violates the conditional mean restriction $𝔼^\ast[e _ i^\ast \mid X _ i^\ast] = 0$**: if $X _ 1, \dots, X _ n$ are distinct (e.g. continuous $X _ i$), conditioning on $X _ i^\ast = X _ j$ pins down $e _ i^\ast = \widehat{e} _ j$ deterministically so $𝔼^\ast[e _ i^\ast \mid X _ i^\ast = X _ j] = \widehat{e} _ j \neq 0$ and $\mathop{\mathrm{var}}\nolimits^\ast(e _ i^\ast \mid X _ i^\ast = X _ j) = 0$! This explains why pairs bootstrap correctly mimics unconditional projection / heteroskedasticity-robust inference (Freedman (1981)), whereas fixed-design inference imposing $𝔼^\ast[e _ i^\ast \mid X _ i] = 0$ motivates the wild bootstrap in Section 10.29.

**Note.** The argument is in the running text on working-copy lines 1421–1425. Section 10.27 Bootstrap Regression. Source passage: Ch_10/Ch_10.md, lines 1427-1438; proof lines 1421-1425; manuscript p. 293.

**Note (references).** (1) Freedman, David A. (1981): “Bootstrapping regression models,” *The Annals of Statistics*, 9, 1218-1228. · [DOI 10.1214/aos/1176345638](https://doi.org/10.1214/aos/1176345638)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L76-L105)

---

[Previous part](part_05.md) · [Next part](part_07.md)
