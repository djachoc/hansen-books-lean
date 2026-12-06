[Econometrics: records](../README.md) / [`ch10`](../ch10.md) / part 2 of 7

### Result (10.5 delete-cluster variance equivalence)

**Depends on:** Definition (10.5 cluster-robust jackknife variance), Definition (10.5 transformed delete-cluster estimator), Result (10.3 jackknife for transformed OLS)

**Regime.** Clustered least squares, the approximations of Section 10.3 and a mean-value expansion for a transformed parameter.

**Delivers.** Asymptotic equivalence to the cluster-robust and delta-method covariance estimators.

**Statement.**
Using the same approximations as the previous section we can show that the delete-cluster jackknife estimator is asymptotically equivalent to the cluster-robust covariance matrix estimator (4.59) calculated with the delete-cluster prediction errors. This verifies that the delete-cluster jackknife is the appropriate jackknife approach for clustered dependence.

Using a mean-value expansion we can show that this estimator is asymptotically equivalent to the delta-method cluster-robust covariance matrix estimator for $\widehat{\theta}$. This shows that the jackknife estimator is appropriate for covariance matrix estimation.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR} 3}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} \widetilde{𝒆} _ {g} \widetilde{𝒆} _ {g}^{\prime} 𝑿 _ {g}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.59)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.5 delete-cluster variance equivalence)`): Assume $G \ge 2$ mutually independent clusters $(𝒀 _ g, 𝑿 _ g)$ ($g = 1, \dots, G$) with $n = \sum _ {g=1}^G n _ g$, $𝑿'𝑿 \gt 0$, and $\max _ {1 \le g \le G} \lambda _ {\max}(𝑯 _ {gg}) \lt 1$ where $𝑯 _ {g g} = 𝑿 _ g(𝑿'𝑿)^{-1}𝑿 _ g'$. By the Sherman–Morrison–Woodbury leave-one-cluster-out identity (`Result (4.21 leave-one-cluster-out identities)`), $\widehat{\beta} _ {(-g)} - \widehat{\beta} = -(𝑿'𝑿)^{-1}𝑿 _ g'\widetilde{𝒆} _ g$ where $\widetilde{𝒆} _ g = (𝑰 _ {n _ g} - 𝑯 _ {gg})^{-1}\widehat{𝒆} _ g$. Setting $\boldsymbol{\xi} _ g = 𝑿 _ g'\widetilde{𝒆} _ g$ and $\bar{\boldsymbol{\xi}} = \frac{1}{G}\sum _ {g=1}^G \boldsymbol{\xi} _ g$, we have $\bar{\beta} - \widehat{\beta} = -(𝑿'𝑿)^{-1}\bar{\boldsymbol{\xi}}$ and $\widehat{\beta} _ {(-g)} - \bar{\beta} = -(𝑿'𝑿)^{-1}(\boldsymbol{\xi} _ g - \bar{\boldsymbol{\xi}})$, yielding the exact finite-sample CR3 decomposition $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}} = \frac{G-1}{G}(𝑿'𝑿)^{-1}\negthinspace\left(\sum _ {g=1}^G \boldsymbol{\xi} _ g\boldsymbol{\xi} _ g'\right)\negthinspace(𝑿'𝑿)^{-1} - (G-1)(𝑿'𝑿)^{-1}\bar{\boldsymbol{\xi}}\bar{\boldsymbol{\xi}}'(𝑿'𝑿)^{-1}$ (Bell and McCaffrey (2002); MacKinnon, Nielsen, and Webb (2023)). To prove asymptotic equivalence under the clustered regression conditions of Hansen and Lee (2019, Assumption 2, Theorem 2, and Theorem 9)—namely $\max _ {g \le G} n _ g^2 / n \to 0$, $(\sum _ {g=1}^G n _ g^r)^{2/r}/n \le C$ for some $r \ge 2$, $\sup _ i 𝔼[\Vert X _ i\Vert^{2s} + \vert e _ i\vert^{2s}] \lt \infty$ for some $s \gt r$ (or $s = r$ with identical marginal distributions), $\lambda _ {\min}(n^{-1}𝔼[𝑿'𝑿]) \ge \underline{q} \gt 0$, and $\underline{\lambda} \le \lambda _ {\min}(\boldsymbol{\Omega} _ n) \le \lambda _ {\max}(\boldsymbol{\Omega} _ n) \le \overline{\lambda} \lt \infty$ where $\boldsymbol{\Omega} _ n = n^{-1}\sum _ {g=1}^G 𝔼[𝑿 _ g'𝒆 _ g𝒆 _ g'𝑿 _ g]$—let $𝑪 _ g = (𝑿'𝑿)^{-1/2}𝑿 _ g'$ and $𝑴 _ g = 𝑪 _ g𝑪 _ g'$, so $\Vert 𝑴 _ g\Vert = \Vert 𝑯 _ {gg}\Vert \le \lambda _ {\min}(n^{-1}𝑿'𝑿)^{-1}\max _ {g \le G}(n^{-1}\Vert 𝑿 _ g\Vert^2) = o _ p(1)$ via Hansen and Lee (2019, Lemma 1). By the matrix push-through identity $𝑪 _ g(𝑰 _ {n _ g} - 𝑪 _ g'𝑪 _ g)^{-1} = (𝑰 _ k - 𝑴 _ g)^{-1}𝑪 _ g$ (Horn and Johnson (2012, Section 0.7.3)), we have $(𝑿'𝑿)^{-1}\boldsymbol{\xi} _ g = (𝑿'𝑿)^{-1/2}(𝑰 _ k - 𝑴 _ g)^{-1}𝑪 _ g\widehat{𝒆} _ g$. Normalizing by $𝑽 _ n = (𝔼[𝑿'𝑿])^{-1}(n\boldsymbol{\Omega} _ n)(𝔼[𝑿'𝑿])^{-1}$, set $𝒖 _ g = 𝑽 _ n^{-1/2}(𝑿'𝑿)^{-1}𝑿 _ g'\widehat{𝒆} _ g$ and $𝒅 _ g = 𝑽 _ n^{-1/2}(𝑿'𝑿)^{-1}(\boldsymbol{\xi} _ g - 𝑿 _ g'\widehat{𝒆} _ g) = 𝑽 _ n^{-1/2}(𝑿'𝑿)^{-1/2}(𝑰 _ k - 𝑴 _ g)^{-1}𝑴 _ g(𝑿'𝑿)^{1/2}𝑽 _ n^{1/2}𝒖 _ g$. Since $\sum _ {g=1}^G \Vert 𝒖 _ g\Vert^2 = \mathop{\mathrm{tr}}\nolimits(𝑽 _ n^{-1/2}\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR0}}𝑽 _ n^{-1/2}) \xrightarrow{p} k$ by Hansen and Lee (2019, Theorem 9) and $\kappa((𝑿'𝑿)^{1/2}𝑽 _ n(𝑿'𝑿)^{1/2}) = O _ p(1)$, we obtain $\sum _ {g=1}^G \Vert 𝒅 _ g\Vert^2 \le O _ p(1)(\max _ {g \le G}\Vert 𝑯 _ {gg}\Vert^2)\sum _ {g=1}^G \Vert 𝒖 _ g\Vert^2 = o _ p(1)$; moreover, OLS orthogonality $\sum _ {g=1}^G 𝑿 _ g'\widehat{𝒆} _ g = 0$ implies $𝑽 _ n^{-1/2}(𝑿'𝑿)^{-1}\bar{\boldsymbol{\xi}} = \frac{1}{G}\sum _ {g=1}^G 𝒅 _ g = \bar{𝒅}$, so Jensen's inequality gives $(G-1)\Vert\bar{𝒅}\Vert^2 \le \frac{G-1}{G}\sum _ {g=1}^G \Vert 𝒅 _ g\Vert^2 = o _ p(1)$, and Cauchy–Schwarz on $\sum _ {g=1}^G (𝒖 _ g + 𝒅 _ g)(𝒖 _ g + 𝒅 _ g)' - \sum _ {g=1}^G 𝒖 _ g𝒖 _ g'$ proves $𝑽 _ n^{-1/2}(\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}} - \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR1}})𝑽 _ n^{-1/2} \xrightarrow{p} 0$ as $G \to \infty$ (extending immediately to $r(\widehat{\beta})$ for $C^1$ maps $r$ with full-rank Jacobian $𝑹$ because $\max _ {g \le G}\Vert\widehat{\beta} _ {(-g)} - \widehat{\beta}\Vert = o _ p(1){}$).

**Note.** Section 10.5 Jackknife for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 260-260, 272-272; manuscript p. 263.

**Note (references).** (1) Bell, Robert M. and Daniel F. McCaffrey (2002): “Bias reduction in standard errors for linear regression with multi-stage samples,” *Survey Methodology*, 28, 169-181. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) MacKinnon, James G., Morten Ørregaard Nielsen, and Matthew D. Webb (2023): “Fast and reliable jackknife and bootstrap methods for cluster-robust inference,” *Journal of Applied Econometrics*, 38, 671-694. · [DOI 10.1002/jae.2969](https://doi.org/10.1002/jae.2969)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6532-L6709)

---

### Definition (10.5 transformed delete-cluster estimator)

**Depends on:** Definition (10.5 cluster-robust jackknife variance)

**Statement.**
For parameters which are functions $\widehat{\theta}=r(\widehat{\beta})$ of the least squares estimator, the delete-cluster jackknife estimator of the variance of $\widehat{\theta}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }} & =\frac{G-1}{G} \sum _ {g=1}^{G}\left(\widehat{\theta} _ {(-g)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-g)}-\bar{\theta}\right)^{\prime} \cr
    \widehat{\theta} _ {(-i)} & =r\left(\widehat{\beta} _ {(-g)}\right) \cr
    \bar{\theta} & =\frac{1}{G} \sum _ {g=1}^{G} \widehat{\theta} _ {(-g)} .
    \end{aligned}
$$

**Note (printed slip).** In the display defining the delete-cluster jackknife variance of $\widehat{\theta}$, the second line prints $\widehat{\theta} _ {(-i)}=r\left(\widehat{\beta} _ {(-g)}\right)$. Read $\widehat{\theta} _ {(-g)}=r\left(\widehat{\beta} _ {(-g)}\right)$: the subscript is the omitted cluster $g$, as in the first and third lines.

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{\theta} _ {(-g)} = g(\widehat{\beta} _ {(-g)})$ requires each $\widehat{\beta} _ {(-g)}$ ($g = 1, \dots, G$) to lie in the domain $D _ g \subset ℝ^k$ of the parameter transformation $g$ (note the local notation switch from $\theta = r(\beta)$ in the preceding paragraph to $\theta = g(\beta)$ here, using $g$ simultaneously as the cluster index and transformation symbol); in Lean 4 one avoids symbol collision by writing $r : D _ r \to ℝ^q$ and defining $\widehat{\theta} _ {(-g)} = r(\widehat{\beta} _ {(-g)})$ for $g \in \lbrace1, \dots, G\rbrace$, extended measurably outside $D _ r$ on finite-sample events before taking the $G \to \infty$ limit.

**Note.** Section 10.5 Jackknife for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 262-270; manuscript p. 263.

---

### Procedure (10.6 nonparametric bootstrap)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
Briefly, the bootstrap distribution is obtained by estimation on independent samples created by i.i.d. sampling (sampling with replacement) from the original dataset.

The estimate $\widehat{\theta}^{\ast}$ as described is one random draw from the distribution of estimates obtained by i.i.d. sampling from the original data. With one draw we can say relatively little. But we can repeat this exercise to obtain multiple draws from this bootstrap distribution. To distinguish between these draws we index the bootstrap samples by $b=1, \ldots, B$, and write the bootstrap estimates as $\widehat{\theta} _ {b}^{\ast}$ or $\widehat{\theta}^{\ast}(b)$.

**Note (addendum).** Mathematical completion: Formally, conditional on the sample $𝒳 _ n = (Y _ 1, \dots, Y _ n)$, each bootstrap replication $b \in \lbrace1, \dots, B\rbrace$ draws an independent index tuple $(I _ {b,1}^\ast, \dots, I _ {b,n}^\ast) \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, n\rbrace)$ and sets $Y _ {b,i}^\ast = Y _ {I _ {b,i}^\ast}$, equivalently drawing a count vector $(N _ {b,1}^\ast, \dots, N _ {b,n}^\ast) \sim \mathop{\mathrm{Multinomial}}\nolimits(n; n^{-1}, \dots, n^{-1})$ recording how many times each observation $Y _ j$ appears in replication $b$. Hence the exact conditional distribution of $\widehat{\theta}^\ast = T _ n(Y _ 1^\ast, \dots, Y _ n^\ast)$ is a finite discrete probability measure supported on at most $n^n$ atoms (or $\binom{2n-1}{n}$ atoms when $T _ n$ is permutation-symmetric), and the $B$-replication empirical measure $\widehat{G} _ {n,B}^\ast(u) = \frac{1}{B}\sum _ {b=1}^B \mathbb{1}\lbrace\widehat{\theta} _ b^\ast \le u\rbrace$ for scalar $\widehat{\theta}^\ast$ approximates the ideal conditional bootstrap CDF $G _ n^\ast(u) = ℙ^\ast(\widehat{\theta}^\ast \le u \mid 𝒳 _ n)$ uniformly at rate $O _ {p^\ast}(B^{-1/2})$: by the Dvoretzky–Kiefer–Wolfowitz–Massart inequality (Massart (1990, Theorem 1)), $ℙ^\ast\negthinspace\left(\sup _ {u \in ℝ} \vert\widehat{G} _ {n,B}^\ast(u) - G _ n^\ast(u)\vert \gt \varepsilon \thinspace\middle\vert\thinspace 𝒳 _ n\right) \le 2 e^{-2 B \varepsilon^2}$ for every ${\varepsilon \gt 0}$ and every sample realization $𝒳 _ n$.

**Note.** Section 10.6 The Bootstrap Algorithm. Source passage: Ch_10/Ch_10.md, lines 284-284, 308-308; manuscript p. 263-264.

**Note (references).** (1) Massart, Pascal (1990): “The tight constant in the Dvoretzky-Kiefer-Wolfowitz inequality,” *The Annals of Probability*, 18, 1269-1283. · [DOI 10.1214/aop/1176990746](https://doi.org/10.1214/aop/1176990746)

---

### Result (10.6 observation inclusion probability)

**Depends on:** Procedure (10.6 nonparametric bootstrap)

**Regime.** Independent draws with replacement, n observations and n draws.

**Delivers.** Inclusion probability 1−(1−1/n)ⁿ and its limit 1−exp(−1).

**Statement.**
We can also ask the question "What is the probability that an individual observation will appear at least once in the bootstrap sample?" The answer is

$$
    \begin{aligned}
    ℙ[\text { Observation in Bootstrap Sample }] & =1-\left(1-\frac{1}{n}\right)^{n}  \qquad (10.6)\cr
    & \rightarrow 1-e^{-1} \simeq 0.632 .
    \end{aligned}
$$

The limit holds as $n \rightarrow \infty$. The approximation 0.632 is excellent even for small $n$. For example, when $n=20$ the probability (10.6) is 0.641. These calculations show that an individual observation is in the bootstrap sample with probability near 2/3.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.6 observation inclusion probability)`): Fix an index $j \in \lbrace1, \dots, n\rbrace$ (referring to a specific sample slot $j$, or to the value $Y _ j$ under the implicit assumption that $Y _ 1, \dots, Y _ n$ are distinct; if $Y _ j$ ties with $m - 1 \ge 1$ other sample observations, the probability that the *value* $Y _ j$ appears in the bootstrap sample is $1 - (1 - m/n)^n \to 1 - e^{-m} \gt 1 - e^{-1}$). Under conditional i.i.d. uniform index sampling $I _ 1^\ast, \dots, I _ n^\ast \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, n\rbrace)$, the count $N _ j^\ast = \sum _ {i=1}^n \mathbb{1}\lbrace I _ i^\ast = j\rbrace$ follows $\mathop{\mathrm{Binomial}}\nolimits(n, 1/n)$, so the complementary event $\lbrace N _ j^\ast = 0\rbrace = \bigcap _ {i=1}^n \lbrace I _ i^\ast \neq j\rbrace$ has exact conditional probability $ℙ^\ast(N _ j^\ast = 0) = \prod _ {i=1}^n ℙ^\ast(I _ i^\ast \neq j) = \left(1 - \frac{1}{n}\right)^n = \left(\frac{n-1}{n}\right)^n$, giving $ℙ^\ast(N _ j^\ast \ge 1) = 1 - \left(\frac{n-1}{n}\right)^n$ as claimed in (10.6). Taking logarithms for $n \ge 2$ and Taylor-expanding $\log(1 - u) = -u - \sum _ {k=2}^\infty \frac{u^k}{k}$ at $u = 1/n \in (0, 1)$ gives $n \log\negthinspace\left(1 - \frac{1}{n}\right) = -1 - \frac{1}{2n} - O(n^{-2}) \to -1$ as $n \to \infty$; continuity of $\exp(\cdot)$ yields $\lim _ {n \to \infty}\left(1 - \frac{1}{n}\right)^n = e^{-1}$ (moreover $(1 - 1/n)^n$ increases strictly to $e^{-1}$), whence $\lim _ {n \to \infty}\negthinspace\left[1 - \left(\frac{n-1}{n}\right)^n\right] = 1 - e^{-1} \approx 0.63212056$, and more generally $N _ j^\ast \xrightarrow{d} \mathop{\mathrm{Poisson}}\nolimits(1)$ with $ℙ^\ast(N _ j^\ast = k) = \binom{n}{k} n^{-k}(1 - 1/n)^{n-k} \to e^{-1}/k!$ for each $k \in ℕ$.

**Note.** Section 10.6 The Bootstrap Algorithm. Source passage: Ch_10/Ch_10.md, lines 289-298; manuscript p. 264.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6744-L6814)

---

### Definition (10.7 bootstrap estimator of variance)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
Given the bootstrap draws we can estimate features of the bootstrap distribution. The **bootstrap estimator of variance** of an estimator $\widehat{\theta}$ is the sample variance across the bootstrap draws $\widehat{\theta}^{\ast}(b)$. It equals

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {boot }} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(\widehat{\theta}^{\ast}(b)-\bar{\theta}^{\ast}\right)\left(\widehat{\theta}^{\ast}(b)-\bar{\theta}^{\ast}\right)^{\prime}  \qquad (10.7)\cr
    \bar{\theta}^{\ast} & =\frac{1}{B} \sum _ {b=1}^{B} \widehat{\theta}^{\ast}(b) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Equation (10.7) is well-defined and symmetric positive semidefinite for any $B \ge 2$ whenever $\widehat{\theta} _ b^\ast \in ℝ^q$ is finite on every drawn replication $b = 1, \dots, B$. One must distinguish this Monte Carlo estimator $\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{boot}}$ (which has conditional expectation $𝔼^\ast[\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{boot}} \mid 𝒳 _ n] = \mathop{\mathrm{var}}\nolimits^\ast(\widehat{\theta}^\ast \mid 𝒳 _ n)$ over the $B$ independent replications when $𝔼^\ast[\Vert\widehat{\theta}^\ast\Vert^2 \mid 𝒳 _ n] \lt \infty$) from the ideal conditional bootstrap variance $\mathop{\mathrm{var}}\nolimits^\ast(\widehat{\theta}^\ast \mid 𝒳 _ n)$: conditional on $𝒳 _ n$, if $𝔼^\ast[\Vert\widehat{\theta}^\ast\Vert^4 \mid 𝒳 _ n] \lt \infty$, the classical sample-variance formula yields $\mathop{\mathrm{var}}\nolimits^\ast(\widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}} \mid 𝒳 _ n) = \frac{1}{B}\negthinspace\left(\mu _ 4^\ast - \frac{B-3}{B-1}(\sigma^{\ast2})^2\right) = O(B^{-1})$ in the scalar case, whereas distributional convergence $a _ n(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \xi$ does *not* by itself imply $a _ n^2 \mathop{\mathrm{var}}\nolimits^\ast(\widehat{\theta}^\ast \mid 𝒳 _ n) \xrightarrow{p} \mathop{\mathrm{var}}\nolimits(\xi)$ without conditional uniform square integrability (Ghosh, Parr, Singh, and Babu (1984, Theorem 1)).

**Note.** Section 10.7 Bootstrap Variance and Standard Errors. Source passage: Ch_10/Ch_10.md, lines 322-329; manuscript p. 265.

**Note (references).** (1) Ghosh, Malay, William C. Parr, Kesar Singh, and G. Jogesh Babu (1984): “A note on bootstrapping the sample median,” *The Annals of Statistics*, 12, 1130-1135. · [DOI 10.1214/aos/1176346731](https://doi.org/10.1214/aos/1176346731)

---

### Definition (10.7 bootstrap standard error)

**Depends on:** Definition (10.7 bootstrap estimator of variance)

**Statement.**
For a scalar estimator $\widehat{\theta}$ the **bootstrap standard error** is the square root of the bootstrap estimator of variance:

$$
    s _ {\widehat{\theta}}^{\text {boot }}=\sqrt{\widehat{𝑽} _ {\widehat{\theta}}^{\text {boot }}} .
$$

This is a very simple statistic to calculate and is the most common use of the bootstrap in applied econometric practice. A caveat (discussed in more detail in Section 10.15) is that in many cases it is better to use a trimmed estimator.

**Note (addendum).** Mathematical completion: Because $x \mapsto \sqrt{x}$ is strictly concave on $(0, \infty)$, Jensen's inequality (`Result (Jensen's Inequality B.27)`) implies that even when $\widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}}$ is conditionally unbiased for $V _ n^\ast = \mathop{\mathrm{var}}\nolimits^\ast(\widehat{\theta}^\ast \mid 𝒳 _ n) \gt 0$ across the $B \ge 2$ simulation draws, $s^{\mathrm{boot}}(\widehat{\theta}) = (\widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}})^{1/2}$ satisfies $𝔼^\ast[s^{\mathrm{boot}}(\widehat{\theta}) \mid 𝒳 _ n] \le (V _ n^\ast)^{1/2}$ with conditional simulation standard deviation $(V _ n^\ast)^{1/2} \sqrt{(\kappa _ 4^\ast/\sigma^{\ast4} + 2)/(4B)} + O(B^{-1})$ by a second-order Taylor expansion around $V _ n^\ast$ (Efron and Tibshirani (1993, Section 6.4)).

**Note.** Section 10.7 Bootstrap Variance and Standard Errors. Source passage: Ch_10/Ch_10.md, lines 331-337; manuscript p. 265.

**Note (references).** (1) Efron, Bradley and Robert J. Tibshirani (1993): *An Introduction to the Bootstrap*, Chapman-Hall. · [DOI 10.1007/978-1-4899-4541-9](https://doi.org/10.1007/978-1-4899-4541-9)

---

### Definition (10.7 normal-approximation bootstrap interval)

**Depends on:** Definition (10.7 bootstrap standard error)

**Statement.**
Standard errors are conventionally reported to convey the precision of the estimator. They are also commonly used to construct confidence intervals. Bootstrap standard errors can be used for this purpose. The **normal-approximation bootstrap confidence interval** is

$$
    C^{\mathrm{nb}}=\left[\widehat{\theta}-z _ {1-\alpha / 2} s _ {\widehat{\theta}}^{\text {boot }}, \quad \widehat{\theta}+z _ {1-\alpha / 2} s _ {\widehat{\theta}}^{\text {boot }}\right]
$$

where $z _ {1-\alpha / 2}$ is the $1-\alpha / 2$ quantile of the N $(0,1)$ distribution. This interval $C^{\mathrm{nb}}$ is identical in format to an asymptotic confidence interval, but with the bootstrap standard error replacing the asymptotic standard error. $C^{\text {nb }}$ is the default confidence interval reported by Stata when the bootstrap has been used to calculate standard errors. However, the normal-approximation interval is in general a poor choice for confidence interval construction as it relies on the normal approximation to the t-ratio which can be inaccurate in finite samples. There are other methods - such as the bias-corrected percentile method to be discussed in Section 10.17 - which are just as simple to compute but have better performance. In general, bootstrap standard errors should be used as estimates of precision rather than as tools to construct confidence intervals.

**Note (addendum).** Mathematical completion: First-order asymptotic coverage $ℙ(\theta \in C^{\mathrm{nb}}) \to 1 - \alpha$ requires simultaneously: (i) asymptotic normality $a _ n(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, V _ \theta)$ with $V _ \theta \gt 0$ (`Theorem 6.3` / `Theorem 6.8`), (ii) consistency of the scaled bootstrap variance $a _ n^2 \widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}} \xrightarrow{p^\ast} V _ \theta$ as $n, B \to \infty$ (requiring conditional uniform square integrability as in `Theorem 10.9`, or variance trimming as in `Theorem 10.12`), and (iii) $z _ {1-\alpha/2} = \Phi^{-1}(1 - \alpha/2)$ for $\alpha \in (0, 1)$; unlike percentile-based intervals, $C^{\mathrm{nb}}$ is always symmetric around $\widehat{\theta}$ and has $O(n^{-1/2})$ one-sided and $O(n^{-1})$ two-sided coverage errors with no bootstrap asymptotic refinement (Hall (1992, Section 3.5)).

**Note.** Section 10.7 Bootstrap Variance and Standard Errors. Source passage: Ch_10/Ch_10.md, lines 339-345; manuscript p. 265-266.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

---

### Definition (10.8 percentile interval)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
The second most common use of bootstrap methods is for confidence intervals. There are multiple bootstrap methods to form confidence intervals. A popular and simple method is called the **percentile interval**. It is based on the quantiles of the bootstrap distribution.

In Section 10.6 we described the bootstrap algorithm which creates an i.i.d. sample of bootstrap estimates $\left\lbrace\widehat{\theta} _ {1}^{\ast}, \widehat{\theta} _ {2}^{\ast}, \ldots, \widehat{\theta} _ {B}^{\ast}\right\rbrace$ corresponding to an estimator $\widehat{\theta}$ of a parameter $\theta$. We focus on the case of a scalar parameter $\theta$.

For any ${0\lt\alpha\lt1}$ we can calculate the empirical quantile $q _ {\alpha}^{\ast}$ of these bootstrap estimates. This is the number such that $n \alpha$ bootstrap estimates are smaller than $q _ {\alpha}^{\ast}$, and is typically calculated by taking the $n\alpha^{th}$ order statistic of the $\widehat{\theta} _ {b}^{\ast}$. See Section 11.13 of *Probability and Statistics for Economists* for a precise discussion of empirical quantiles and common quantile estimators.

The percentile bootstrap $100(1-\alpha) {\char"25}$ confidence interval is

$$
    C^{\mathrm{pc}}=\left[q _ {\alpha / 2}^{\ast}, q _ {1-\alpha / 2}^{\ast}\right] . \qquad (10.8)
$$

**Note (printed slip).** The description of the empirical quantile $q _ {\alpha}^{\ast}$ prints $\text{“}n \alpha$ bootstrap estimates are smaller than $q _ {\alpha}^{\ast}$” and “the $n \alpha^{th}$ order statistic”. The quantile is taken over the $B$ bootstrap estimates, so read $B \alpha$ in both places. The example after (10.8), with $B=1000$ and $\alpha=0.05$, accordingly uses the order statistics 25 and 975.

**Note (addendum).** Mathematical completion: Formally, for a probability measure $\mu$ on $(ℝ, ℬ(ℝ))$ with CDF $G(x) = \mu((-\infty, x])$, the left-continuous generalized inverse quantile is $G^{-1}(p) = \inf\lbrace x \in ℝ : G(x) \ge p\rbrace$ for $p \in (0, 1)$ (van der Vaart (1998, Section 21.1)), giving the ideal percentile interval $[G _ n^{\ast-1}(\alpha/2), G _ n^{\ast-1}(1 - \alpha/2)]$ where $G _ n^\ast(x) = ℙ^\ast(\widehat{\theta}^\ast \le x \mid 𝒳 _ n)$, approximated by order statistics of $B$ draws when $B\alpha/2 \ge 1$. One must carefully distinguish Efron's percentile interval $C^{\mathrm{pc}} = [q _ {\alpha/2}^\ast(\widehat{\theta}^\ast), q _ {1-\alpha/2}^\ast(\widehat{\theta}^\ast)]$ in (10.9) from Hall's *basic* (or *reverse*/*other*) percentile interval $C^{\mathrm{basic}} = [2\widehat{\theta} - q _ {1-\alpha/2}^\ast(\widehat{\theta}^\ast), 2\widehat{\theta} - q _ {\alpha/2}^\ast(\widehat{\theta}^\ast)]$ (Hall (1992, Section 3.2)): $C^{\mathrm{basic}}$ directly inverts the centered root $\widehat{\theta}^\ast - \widehat{\theta}$ via $ℙ(q _ {\alpha/2}^\ast(\widehat{\theta}^\ast - \widehat{\theta}) \le \widehat{\theta} - \theta \le q _ {1-\alpha/2}^\ast(\widehat{\theta}^\ast - \widehat{\theta}))$ and is therefore first-order valid even when the limiting distribution $\xi$ of $a _ n(\widehat{\theta} - \theta)$ is *asymmetric*, whereas Efron's $C^{\mathrm{pc}}$ reverses the tails unless $\xi$ is symmetric (`Theorem 10.13`) or a monotone symmetrizing transformation exists (`Result (10.16 finite-sample percentile coverage)`), but $C^{\mathrm{pc}}$ enjoys exact monotone transformation equivariance while $C^{\mathrm{basic}}$ does not.

**Note.** Section 10.8 Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 380-390; manuscript p. 267.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Result (10.8 transformation-respecting percentile interval)

**Depends on:** Definition (10.8 percentile interval)

**Regime.** Monotone parameter transformation and empirical quantiles.

**Delivers.** Equivariance of the percentile interval under transformation.

**Statement.**
The percentile interval has the useful property that it is **transformation-respecting**. Take a monotone parameter transformation $m(\theta)$. The percentile interval for $m(\theta)$ is simply the percentile interval for $\theta$ mapped by $m(\theta)$. That is, if $\left[q _ {\alpha / 2}^{\ast}, q _ {1-\alpha / 2}^{\ast}\right]$ is the percentile interval for $\theta$, then $\left[m\left(q _ {\alpha / 2}^{\ast}\right), m\left(q _ {1-\alpha / 2}^{\ast}\right)\right]$ is the percentile interval for $m(\theta)$.

**Proof.**
This property follows directly from the equivariance property of sample quantiles. Many confidence-interval methods, such as the delta-method asymptotic interval and the normal-approximation interval $C^{\mathrm{nb}}$, do not share this property.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.8 transformation-respecting percentile interval)`): Two hypotheses suffice for $C _ \phi^{\mathrm{pc}} = [m(q _ {\alpha/2}^\ast), m(q _ {1-\alpha/2}^\ast)]$: (i) $m : I \to ℝ$ is non-decreasing on an interval $I \subset ℝ$ containing the support of $\widehat{\theta}^\ast$, and also left-continuous on $I$ when the exact quantile $G _ n^{\ast-1}(p)$ is used (a strictly increasing continuous $m$ is the usual case) (if $m$ is strictly *decreasing*, e.g. $m(\theta) = -\theta$ or $m(\theta) = \theta^{-1}$ on $(0, \infty)$, the endpoints reverse to $[m(q _ {1-\alpha/2}^\ast), m(q _ {\alpha/2}^\ast)]$, whereas if $m$ is merely non-decreasing or left-discontinuous, $\inf\lbrace y : ℙ^\ast(m(\widehat{\theta}^\ast) \le y) \ge p\rbrace = m(\inf\lbrace x : ℙ^\ast(\widehat{\theta}^\ast \le x) \ge p\rbrace)$ requires left-continuity of $m$, cf. van der Vaart (1998, Lemma 21.1)), and (ii) for $\text{finite-}B$ empirical quantiles, one must use an order-statistic quantile rule $q _ p^\ast = \widehat{\theta} _ {(\lceil Bp \rceil)}^\ast$ rather than linear interpolation between adjacent order statistics $\gamma \widehat{\theta} _ {(k)}^\ast + (1-\gamma)\widehat{\theta} _ {(k+1)}^\ast$ with $\gamma \in (0, 1)$, because nonlinear $m$ violates $m(\gamma u + (1-\gamma)v) = \gamma m(u) + (1-\gamma)m(v)$. Under (i) and the order-statistic rule $q _ p^\ast = \widehat{\theta} _ {(k _ p)}^\ast$ (or the exact left-continuous quantile $G _ n^{\ast-1}(p){}$), strict monotonicity of $m$ preserves order $\widehat{\theta} _ {(1)}^\ast \le \dots \le \widehat{\theta} _ {(B)}^\ast \implies m(\widehat{\theta} _ {(1)}^\ast) \le \dots \le m(\widehat{\theta} _ {(B)}^\ast)$, so the $k$-th order statistic of $\lbrace m(\widehat{\theta} _ b^\ast)\rbrace _ {b=1}^B$ equals $m(\widehat{\theta} _ {(k)}^\ast)$ identically (and for $G _ n^{\ast-1}(p)$, $\lbrace x \in I : G _ n^\ast(x) \ge p\rbrace = \lbrace x \in I : ℙ^\ast(m(\widehat{\theta}^\ast) \le m(x)) \ge p\rbrace$ plus continuity and strict monotonicity of $m$ yields $G _ {m(\widehat{\theta}^\ast)}^{-1}(p) = m(G _ n^{\ast-1}(p)){}$).

**Note.** The argument is in the running text on working-copy line 399. Section 10.8 Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 398-398; proof lines 399-399; manuscript p. 267.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6816-L6947). Also: [`result_10_8_transformation_respecting_percentile_interval_monotoneOn`](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6949-L6956), [`result_10_8_transformation_respecting_percentile_interval_on`](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6958-L7047)

---

### Definition (10.9 bootstrap distribution)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
To fix notation, let $F$ denote the distribution of an individual observation $W$. (In regression, $W$ is the pair $(Y, X)$.) Let $G _ {n}(u, F)$ denote the distribution of an estimator $\widehat{\theta}$. That is,

$$
    G _ {n}(u, F)=ℙ[\widehat{\theta} \leq u \mid F] .
$$

The bootstrap simultaneously circumvents these two barriers by two clever ideas. First, the bootstrap proposes estimation of $F$ by the empirical distribution function (EDF) $F _ {n}$, which is the simplest nonparametric estimator of the joint distribution of the observations. The EDF is $F _ {n}(w)=n^{-1} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace W _ {i} \leq w\right\rbrace$. (See Section 11.2 of *Probability and Statistics for Economists* for details and properties.) Replacing $F$ with $F _ {n}$ we obtain the idealized bootstrap estimator of the distribution of $\widehat{\theta}$

$$
    G _ {n}^{\ast}(u)=G _ {n}\left(u, F _ {n}\right) . \qquad (10.9)
$$

**Note (addendum).** Mathematical completion: On $(ℝ^m, ℬ(ℝ^m))$, the empirical distribution $P _ n = \frac{1}{n}\sum _ {i=1}^n \delta _ {Y _ i}$ (whose cumulative distribution function in (10.10) is $F _ n(y) = P _ n(\prod _ {j=1}^m (-\infty, y _ j])$ using componentwise vector inequality $Y _ i \le y$) is a random probability measure, i.e. a Markov kernel $\Omega \times ℬ(ℝ^m) \to [0, 1]$. For any Borel-measurable functional $T _ n : (ℝ^m)^n \to ℝ^q$, the ideal bootstrap distribution $G _ n(x, F _ n) = P _ n^{\otimes n}(\lbrace(y _ 1^\ast, \dots, y _ n^\ast) \in (ℝ^m)^n : T _ n(y _ 1^\ast, \dots, y _ n^\ast) \le x\rbrace) = n^{-n}\sum _ {i _ 1=1}^n \dots \sum _ {i _ n=1}^n \mathbb{1}\lbrace T _ n(Y _ {i _ 1}, \dots, Y _ {i _ n}) \le x\rbrace$ is $\sigma(Y _ 1, \dots, Y _ n)$-measurable for each $x \in ℝ^q$ and defines a bona fide multivariate CDF for every $\omega \in \Omega$; note also that in the prose following (10.10), the text's reference to Glivenko–Cantelli (Hansen (2022, Theorem 18.8) as printed for *Probability and Statistics for Economists*) corresponds to `hansen_2022_probabilitystatistics :: Theorem 18.1` (Glivenko–Cantelli: $\sup _ {y \in ℝ} \vert F _ n(y) - F(y)\vert \overset{\mathrm{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$, extended to $ℝ^m$ via the Vapnik–Chervonenkis orthant class in `hansen_2022_probabilitystatistics :: Theorem 18.7`), while `hansen_2022_probabilitystatistics :: Theorem 18.8` is Donsker's functional CLT.

**Note.** Section 10.9 The Bootstrap Distribution. Source passage: Ch_10/Ch_10.md, lines 413-417, 423-427; manuscript p. 268.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Procedure (10.9 empirical distribution simulation)

**Depends on:** Definition (10.9 bootstrap distribution), Procedure (10.6 nonparametric bootstrap)

**Statement.**
The bootstrap's second clever idea is to estimate $G _ {n}^{\ast}$ by simulation. This is the bootstrap algorithm described in the previous sections. The essential idea is that simulation from $F _ {n}$ is sampling with replacement from the original data, which is computationally simple. Applying the estimation formula for $\widehat{\theta}$ we obtain i.i.d. draws from the distribution $G _ {n}^{\ast}(u)$. By making a large number $B$ of such draws we can estimate any feature of $G _ {n}^{\ast}$ of interest. The bootstrap combines these two ideas: (1) estimate $G _ {n}(u, F)$ by $G _ {n}\left(u, F _ {n}\right)$; (2) estimate $G _ {n}\left(u, F _ {n}\right)$ by simulation. These ideas are intertwined. Only by considering these steps together do we obtain a feasible method.

**Note (addendum).** Mathematical completion: Well-posedness of step 1 for vector observations $Y _ i \in ℝ^m$ with $m \ge 2$ treats $F _ n$ as the empirical probability measure $P _ n = \frac{1}{n}\sum _ {i=1}^n \delta _ {Y _ i}$ rather than via univariate inverse-CDF sampling (which applies directly only when $m = 1$, where $U^\ast \sim \mathop{\mathrm{Uniform}}\nolimits(0,1)$ mapped through $F _ n^{-1}(U^\ast) = Y _ {( \lceil n U^\ast \rceil )}$ generates an exact draw from $P _ n$). Conditionally on $𝒳 _ n$, the empirical distribution of the $B$ simulated values $\lbrace\widehat{\theta} _ b^\ast\rbrace _ {b=1}^B$ converges almost surely ($P^\ast$-a.s.) and uniformly on $ℝ$ (for $q = 1$) to $G _ n(\cdot, F _ n)$ as $B \to \infty$ by `hansen_2022_probabilitystatistics :: Theorem 18.1` applied on the conditional space $(\Omega^\ast, ℱ^\ast, ℙ^\ast)$.

**Note.** Section 10.9 The Bootstrap Distribution. Source passage: Ch_10/Ch_10.md, lines 429-429; manuscript p. 268.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (10.9 sampling from the empirical distribution)

**Depends on:** Definition (10.9 bootstrap distribution), Procedure (10.6 nonparametric bootstrap)

**Regime.** Independent sampling with replacement from an empirical distribution of n observations.

**Delivers.** The algorithm draws from the plug-in distribution and estimates its features.

**Statement.**
Third, observe that the distribution of these bootstrap estimators is the bootstrap distribution (10.9). This is a precise equality. That is, the bootstrap algorithm generates i.i.d. samples from $F _ {n}$, and when the estimators are applied we obtain random variables $\widehat{\theta}^{\ast}$ with the distribution $G _ {n}^{\ast}$.

Fourth, observe that the bootstrap statistics described earlier - bootstrap variance, standard error, and quantiles - are estimators of the corresponding features of the bootstrap distribution $G _ {n}^{\ast}$.

**Referenced equations:**

$$
    G _ {n}^{\ast}(u)=G _ {n}\left(u, F _ {n}\right) . \qquad (10.9)
$$

**Proof.**
We now carefully explain the connection with the bootstrap algorithm as previously described.

First, observe that sampling with replacement from the sample $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$ is identical to sampling from the EDF $F _ {n}$. This is because the EDF is the probability distribution which puts probability mass ${1} / n$ on each observation. Thus sampling from $F _ {n}$ means sampling an observation with probability ${1} / n$, which is sampling with replacement.

Second, observe that the bootstrap estimator $\widehat{\theta}^{\ast}$ described here is identical to the bootstrap algorithm described in Section 10.6. That is, $\widehat{\theta}^{\ast}$ is the random vector generated by applying the estimator formula $\widehat{\theta}$ to samples obtained by random sampling from $F _ {n}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.9 sampling from the empirical distribution)`): Note carefully when $Y _ 1, \dots, Y _ n$ contain ties: if distinct values $v _ 1, \dots, v _ L$ appear in $(Y _ 1, \dots, Y _ n)$ with multiplicities $m _ 1, \dots, m _ L \ge 1$ ($\sum _ {\ell=1}^L m _ \ell = n$), then sampling an index $I^\ast \sim \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, n\rbrace)$ and setting $Y^\ast = Y _ {I^\ast}$ assigns probability $ℙ^\ast(Y^\ast = v _ \ell \mid 𝒳 _ n) = \frac{1}{n}\sum _ {i=1}^n \mathbb{1}\lbrace Y _ i = v _ \ell\rbrace = \frac{m _ \ell}{n} = P _ n(\lbrace v _ \ell\rbrace)$ (so the informal phrase "probability ${1}/n$ on each $Y _ i$" holds at the index/observation level and sums to $m _ \ell / n$ on tied values $v _ \ell$). By definition of product measure, $n$ conditionally independent index draws $(I _ 1^\ast, \dots, I _ n^\ast) \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, n\rbrace)$ push forward to the exact product measure $P _ n^{\otimes n}$ on $(ℝ^m)^n$, because for any Borel sets $A _ 1, \dots, A _ n \in ℬ(ℝ^m)$, $ℙ^\ast(Y _ 1^\ast \in A _ 1, \dots, Y _ n^\ast \in A _ n \mid 𝒳 _ n) = \prod _ {r=1}^n \negthinspace\left(\frac{1}{n}\sum _ {i=1}^n \mathbb{1} _ {A _ r}(Y _ i)\right) = \prod _ {r=1}^n P _ n(A _ r) = P _ n^{\otimes n}(A _ 1 \times \dots \times A _ n)$, which uniquely determines the joint law on $ℬ(ℝ^m)^{\otimes n}$ by the $\pi\text{-}\lambda$ theorem.

**Note.** The argument is in the running text on working-copy lines 433–437. Section 10.9 The Bootstrap Distribution. Source passage: Ch_10/Ch_10.md, lines 439-441; proof lines 433-437; manuscript p. 269.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L229-L257)

---

### Definition (10.10 bootstrap probability and expectation)

**Depends on:** Definition (10.9 bootstrap distribution)

**Statement.**
Let $Y^{\ast}$ be a random draw from the sample $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$. What is the distribution of $Y^{\ast}$ ?

Since we are fixing the observations, the correct question is: What is the conditional distribution of $Y^{\ast}$, conditional on the observed data? The empirical distribution function $F _ {n}$ summarizes the information in the sample, so equivalently we are talking about the distribution conditional on $F _ {n}$. Consequently we will write the bootstrap probability function and expectation as

$$
    \begin{aligned}
    ℙ^{\ast}\left[Y^{\ast} \leq x\right] & =ℙ\left[Y^{\ast} \leq x \mid F _ {n}\right] \cr
    𝔼^{\ast}\left[Y^{\ast}\right] & =𝔼\left[Y^{\ast} \mid F _ {n}\right] .
    \end{aligned}
$$

Notationally, the starred distribution and expectation are conditional given the data.

The (conditional) distribution of $Y^{\ast}$ is the empirical distribution function $F _ {n}$, which is a discrete distribution with mass points ${1} / n$ on each observation $Y _ {i}$. Thus even if the original data come from a continuous distribution, the bootstrap data distribution is discrete.

**Note (addendum).** Mathematical completion: On the canonical product space $(\Omega \times \Omega^\ast, ℱ \otimes ℱ^\ast, ℙ \otimes ℙ^\ast)$ where $\Omega^\ast = (\lbrace1, \dots, n\rbrace^n)^{ℕ}$ carries the independent uniform resampling indices, Fubini–Tonelli guarantees that for every $ℱ \otimes ℱ^\ast$-measurable $g(Y _ 1^\ast, \dots, Y _ n^\ast)$ (not depending on $b \gt 1$), $𝔼^\ast[g(Y _ 1^\ast, \dots, Y _ n^\ast)] (\omega) = n^{-n}\sum _ {i _ 1=1}^n \dots \sum _ {i _ n=1}^n g(Y _ {i _ 1}(\omega), \dots, Y _ {i _ n}(\omega))$ is finite for every $\omega \in \Omega$ whenever $g$ takes finite values on $(ℝ^m)^n$, is $\sigma(𝒳 _ n)$-measurable, and coincides $ℙ$-almost surely with the measure-theoretic conditional expectation $𝔼 _ {ℙ \otimes ℙ^\ast}[g(Y _ 1^\ast, \dots, Y _ n^\ast) \mid \sigma(𝒳 _ n)]$; crucially, however, if a random variable $W(\omega, \omega^\ast)$ also depends on $\text{non-}\sigma(𝒳 _ n)$-measurable randomness on $\Omega$ (such as a future observation or asymptotic limit $Z$), then $ℙ^\ast(\cdot)$ must be interpreted strictly as regular conditional probability given $\sigma(𝒳 _ n)$.

**Note.** Section 10.10 The Distribution of the Bootstrap Observations. Source passage: Ch_10/Ch_10.md, lines 447-460; manuscript p. 269.

---

### Result (10.10 conditional moments of a bootstrap draw)

**Depends on:** Definition (10.10 bootstrap probability and expectation)

**Regime.** Condition on the observed sample, one draw from its empirical distribution, scalar observations for higher moments.

**Delivers.** Conditional mean, covariance, integer moments and cumulants equal their empirical counterparts.

**Statement.**
To summarize, the conditional distribution of $Y^{\ast}$, given $F _ {n}$, is the discrete distribution on $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$ with mean $\bar{Y}$ and covariance matrix $\widehat{\Sigma}$.

We can extend this analysis to any integer moment $r$. Assume $Y$ is scalar. The $r^{t h}$ moment of $Y^{\ast}$ is

$$
    \mu _ {r}^{\ast \prime}=𝔼^{\ast}\left[Y^{\ast r}\right]=\sum _ {i=1}^{n} Y _ {i}^{r} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}^{r}=\widehat{\mu} _ {r}^{\prime},
$$

the $r^{t h}$ sample moment. The $r^{t h}$ central moment of $Y^{\ast}$ is

$$
    \mu _ {r}^{\ast}=𝔼^{\ast}\left[\left(Y^{\ast}-\bar{Y}\right)^{r}\right]=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{r}=\widehat{\mu} _ {r},
$$

the $r^{t h}$ central sample moment. Similarly, the $r^{t h}$ cumulant of $Y^{\ast}$ is $\kappa _ {r}^{\ast}=\widehat{\kappa} _ {r}$, the $r^{t h}$ sample cumulant.

**Proof.**
The (conditional) mean and variance of $Y^{\ast}$ are calculated from the EDF, and equal the sample mean and variance of the data. The mean is

$$
    𝔼^{\ast}\left[Y^{\ast}\right]=\sum _ {i=1}^{n} Y _ {i} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]=\sum _ {i=1}^{n} Y _ {i} \frac{1}{n}=\bar{Y} \qquad (10.10)
$$

and the variance is

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits^{\ast}\left[Y^{\ast}\right] & =𝔼^{\ast}\left[Y^{\ast} Y^{\ast \prime}\right]-\left(𝔼^{\ast}\left[Y^{\ast}\right]\right)\left(𝔼^{\ast}\left[Y^{\ast}\right]\right)^{\prime} \cr
    & =\sum _ {i=1}^{n} Y _ {i} Y _ {i}^{\prime} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]-\bar{Y} \bar{Y}^{\prime} \cr
    & =\sum _ {i=1}^{n} Y _ {i} Y _ {i}^{\prime} \frac{1}{n}-\bar{Y} \bar{Y}^{\prime} \cr
    & =\widehat{\Sigma}. \qquad (10.11)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.10 conditional moments of a bootstrap draw)`): For any fixed finite sample $(Y _ 1(\omega), \dots, Y _ n(\omega)) \in (ℝ^m)^n$, $Y^\ast$ takes at most $n$ finite values, so all conditional moments $𝔼^\ast[\Vert Y^\ast\Vert^r] = \frac{1}{n}\sum _ {i=1}^n \Vert Y _ i\Vert^r \lt \infty$ ($r \gt 0$) exist deterministically on $\Omega$ without any moment assumptions on the population law $F$ of $Y _ i$! In particular, $𝔼^\ast[Y^\ast] = \frac{1}{n}\sum _ {i=1}^n Y _ i = \bar{Y}$ and $\mathop{\mathrm{var}}\nolimits^\ast[Y^\ast] = 𝔼^\ast[(Y^\ast - 𝔼^\ast[Y^\ast])(Y^\ast - 𝔼^\ast[Y^\ast])'] = \frac{1}{n}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})' = \widehat{\Sigma}$ (with divisor $n$, not the unbiased divisor $n - 1$, so for i.i.d. $Y _ i$ with $\mathop{\mathrm{var}}\nolimits(Y _ i) = \Sigma \lt \infty$, $𝔼[\mathop{\mathrm{var}}\nolimits^\ast[Y^\ast]] = \frac{n-1}{n}\Sigma$).

**Note.** The argument is in the running text on working-copy lines 462–477. Section 10.10 The Distribution of the Bootstrap Observations. Source passage: Ch_10/Ch_10.md, lines 479-479, 481-493; proof lines 462-477; manuscript p. 270.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L287-L368)

---

### Definition (10.11 bootstrap sample mean)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
The bootstrap sample mean is

$$
    \bar{Y}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}^{\ast} .
$$

**Note (addendum).** Mathematical completion: In terms of the multinomial resampling counts $(N _ 1^\ast, \dots, N _ n^\ast) \sim \mathop{\mathrm{Multinomial}}\nolimits(n; n^{-1}, \dots, n^{-1})$ with $N _ j^\ast = \sum _ {i=1}^n \mathbb{1}\lbrace I _ i^\ast = j\rbrace$, the bootstrap sample mean admits the weighted-empirical-process representation $\bar{Y}^\ast = \frac{1}{n}\sum _ {j=1}^n N _ j^\ast Y _ j$ and $\sqrt{n}(\bar{Y}^\ast - \bar{Y}) = \frac{1}{\sqrt{n}}\sum _ {j=1}^n (N _ j^\ast - 1)(Y _ j - \bar{Y})$ (van der Vaart (1998, Chapter 23)), showing directly that $\bar{Y}^\ast$ lies in the convex hull $\mathop{\mathrm{conv}}\nolimits\lbrace Y _ 1, \dots, Y _ n\rbrace \subset ℝ^m$ for every bootstrap realization.

**Note.** Section 10.11 The Distribution of the Bootstrap Sample Mean. Source passage: Ch_10/Ch_10.md, lines 497-501; manuscript p. 270.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Result (10.11 moments of the bootstrap mean)

**Depends on:** Result (10.10 conditional moments of a bootstrap draw), Definition (10.11 bootstrap sample mean)

**Regime.** Condition on the data, n independent draws from the empirical distribution, scalar observations for higher moments.

**Delivers.** Conditional mean and variance of the bootstrap mean and third through sixth moments of its normalized version.

**Statement.**
Thus the bootstrap sample mean $\bar{Y}^{\ast}$ has a distribution centered at the sample mean $\bar{Y}$. This is because the bootstrap observations $Y _ {i}^{\ast}$ are drawn from the bootstrap universe, which treats the EDF as the truth, and the mean of the latter distribution is $\bar{Y}$.

In the scalar case, $\mathop{\mathrm{var}}\nolimits^{\ast}\left[\bar{Y}^{\ast}\right]=\widehat{\sigma}^{2} / n$. This shows that the bootstrap variance of $\bar{Y}^{\ast}$ is precisely described by the sample variance of the original observations. Again, this is because the bootstrap observations $Y _ {i}^{\ast}$ are drawn from the bootstrap universe.

We can extend this to any integer moment $r$. Assume $Y$ is scalar. Define the normalized bootstrap sample mean $Z _ {n}^{\ast}=\sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right)$. Using expressions from Section 6.17 of *Probability and Statistics for Economists*, the $3^{r d}$ through $6^{t h}$ conditional moments of $Z _ {n}^{\ast}$ are

$$
    \begin{aligned}
    𝔼^{\ast}\left[Z _ {n}^{\ast 3}\right] & =\widehat{\kappa} _ {3} / n^{1 / 2} \cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right] & =\widehat{\kappa} _ {4} / n+3 \widehat{\kappa} _ {2}^{2}  \qquad (10.14)\cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 5}\right] & =\widehat{\kappa} _ {5} / n^{3 / 2}+10 \widehat{\kappa} _ {3} \widehat{\kappa} _ {2} / n^{1 / 2} \cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 6}\right] & =\widehat{\kappa} _ {6} / n^{2}+\left(15 \widehat{\kappa} _ {4} \kappa _ {2}+10 \widehat{\kappa} _ {3}^{2}\right) / n+15 \widehat{\kappa} _ {2}^{3}
    \end{aligned}
$$

where $\widehat{\kappa} _ {r}$ is the $r^{t h}$ sample cumulant. Similar expressions can be derived for higher moments. The moments (10.14) are exact, not approximations.

**Referenced equations:**

$$
    𝔼^{\ast}\left[Y^{\ast}\right]=\sum _ {i=1}^{n} Y _ {i} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]=\sum _ {i=1}^{n} Y _ {i} \frac{1}{n}=\bar{Y} \qquad (10.10)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits^{\ast}\left[Y^{\ast}\right] & =𝔼^{\ast}\left[Y^{\ast} Y^{\ast \prime}\right]-\left(𝔼^{\ast}\left[Y^{\ast}\right]\right)\left(𝔼^{\ast}\left[Y^{\ast}\right]\right)^{\prime} \cr
    & =\sum _ {i=1}^{n} Y _ {i} Y _ {i}^{\prime} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]-\bar{Y} \bar{Y}^{\prime} \cr
    & =\sum _ {i=1}^{n} Y _ {i} Y _ {i}^{\prime} \frac{1}{n}-\bar{Y} \bar{Y}^{\prime} \cr
    & =\widehat{\Sigma}. \qquad (10.11)
    \end{aligned}
$$

**Proof.**
We can calculate its (conditional) mean and variance. The mean is

$$
    𝔼^{\ast}\left[\bar{Y}^{\ast}\right]=𝔼^{\ast}\left[\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast}\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼^{\ast}\left[Y _ {i}^{\ast}\right]=\frac{1}{n} \sum _ {i=1}^{n} \bar{Y}=\bar{Y} . \qquad (10.12)
$$

using (10.10).

The (conditional) variance of the bootstrap sample mean is

$$
    \mathop{\mathrm{var}}\nolimits^{\ast}\left[\bar{Y}^{\ast}\right]=\mathop{\mathrm{var}}\nolimits^{\ast}\left[\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits^{\ast}\left[Y _ {i}^{\ast}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \widehat{\Sigma}=\frac{1}{n} \widehat{\Sigma} \qquad (10.13)
$$

using (10.11).

**Note (printed slip).** In (10.14) the sixth moment prints the term $15 \widehat{\kappa} _ {4} \kappa _ {2}$, with no hat on $\kappa _ {2}$. All cumulants in these conditional moments are sample cumulants: read $15 \widehat{\kappa} _ {4} \widehat{\kappa} _ {2}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.11 moments of the bootstrap mean)`): Let $U _ i^\ast = Y _ i^\ast - \bar{Y}$ ($i = 1, \dots, n$), which conditional on $𝒳 _ n$ are i.i.d. scalar random variables (for (10.14)) with $𝔼^\ast[U _ i^\ast] = 0$ and empirical central moments $\widehat{\mu} _ r = 𝔼^\ast[U _ i^{\ast r}] = \frac{1}{n}\sum _ {j=1}^n (Y _ j - \bar{Y})^r$. Because the cumulant generating function of $Z _ n^\ast = n^{-1/2}\sum _ {i=1}^n U _ i^\ast$ conditional on $𝒳 _ n$ satisfies $K _ {Z _ n^\ast}^\ast(t) = \log 𝔼^\ast[e^{t Z _ n^\ast}] = n K _ {U _ 1^\ast}^\ast(t / n^{1/2})$, the $r$-th conditional cumulant of $Z _ n^\ast$ equals $\kappa _ r^\ast(Z _ n^\ast) = n^{1 - r/2} \widehat{\kappa} _ r$ for $r \ge 2$ (while $\kappa _ 1^\ast(Z _ n^\ast) = 0$), where the empirical cumulants are $\widehat{\kappa} _ 1 = \bar{Y}$, $\widehat{\kappa} _ 2 = \widehat{\mu} _ 2$, $\widehat{\kappa} _ 3 = \widehat{\mu} _ 3$, $\widehat{\kappa} _ 4 = \widehat{\mu} _ 4 - 3\widehat{\mu} _ 2^2$, $\widehat{\kappa} _ 5 = \widehat{\mu} _ 5 - 10\widehat{\mu} _ 3\widehat{\mu} _ 2$, and $\widehat{\kappa} _ 6 = \widehat{\mu} _ 6 - 15\widehat{\mu} _ 4\widehat{\mu} _ 2 - 10\widehat{\mu} _ 3^2 + 30\widehat{\mu} _ 2^3$. Converting cumulants back to central moments via exponential Bell polynomials ($\mu _ 3 = \kappa _ 3$, $\mu _ 4 = \kappa _ 4 + 3\kappa _ 2^2$, $\mu _ 5 = \kappa _ 5 + 10\kappa _ 3\kappa _ 2$, $\mu _ 6 = \kappa _ 6 + 15\kappa _ 4\kappa _ 2 + 10\kappa _ 3^2 + 15\kappa _ 2^3$) immediately yields $𝔼^\ast[Z _ n^{\ast3}] = n^{-1/2}\widehat{\kappa} _ 3$, $𝔼^\ast[Z _ n^{\ast4}] = n^{-1}\widehat{\kappa} _ 4 + 3\widehat{\kappa} _ 2^2$, $𝔼^\ast[Z _ n^{\ast5}] = n^{-3/2}\widehat{\kappa} _ 5 + 10 n^{-1/2}\widehat{\kappa} _ 3\widehat{\kappa} _ 2$, and $𝔼^\ast[Z _ n^{\ast6}] = n^{-2}\widehat{\kappa} _ 6 + n^{-1}(15\widehat{\kappa} _ 4\widehat{\kappa} _ 2 + 10\widehat{\kappa} _ 3^2) + 15\widehat{\kappa} _ 2^3$ (confirming the missing hat on $\widehat{\kappa} _ 2$ in the fourth line of (10.14)). For vector $Y _ i \in ℝ^m$ in (10.12)–(10.13), conditional independence of $Y _ 1^\ast, \dots, Y _ n^\ast$ gives $\mathop{\mathrm{cov}}\nolimits^\ast(Y _ i^\ast, Y _ j^\ast) = 0$ for $i \neq j$, so $\mathop{\mathrm{var}}\nolimits^\ast[\bar{Y}^\ast] = n^{-2}\sum _ {i=1}^n \mathop{\mathrm{var}}\nolimits^\ast[Y _ i^\ast] = n^{-1}\widehat{\Sigma}$.

**Note.** The argument is in the running text on working-copy lines 503–518. Section 10.11 The Distribution of the Bootstrap Sample Mean. Source passage: Ch_10/Ch_10.md, lines 510-510, 519-519, 521-532; proof lines 503-509, 512-518; manuscript p. 270-271.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L479-L604)

---

### Definition 10.1

**Depends on:** Definition (10.10 bootstrap probability and expectation)

**Statement.**
**Definition 10.1** We say that a random vector $Z _ {n}^{\ast}$ **converges in bootstrap probability** to $Z$ as $n \rightarrow \infty$, denoted $Z _ {n}^{\ast} \xrightarrow[p^{\ast}]{ } Z$, if for all ${\epsilon\gt0}$

$$
    ℙ^{\ast}\left[\left\Vert Z _ {n}^{\ast}-Z\right\Vert\gt\epsilon\right] \underset{p}{\longrightarrow} 0 .
$$

**Note (addendum).** Mathematical completion: On the joint product probability space $(\Omega \times \Omega^\ast, ℱ \otimes ℱ^\ast, ℙ \otimes ℙ^\ast)$ where $ℙ^\ast(A)(\omega) = ℙ _ {ℙ \otimes ℙ^\ast}(A \mid \sigma(𝒳 _ n))(\omega)$, conditional convergence in probability $Z _ n^\ast \xrightarrow{p^\ast} Z$ is **equivalent** to unconditional convergence in probability $\Vert Z _ n^\ast - Z\Vert \overset{ℙ \otimes ℙ^\ast\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ (Giné and Zinn (1990, Section 2); van der Vaart (1998, Section 23.1)): for any ${\epsilon \gt 0}$, $U _ n(\epsilon) = ℙ^\ast(\Vert Z _ n^\ast - Z\Vert \gt \epsilon)$ takes values in $[0, 1]$, so if $U _ n(\epsilon) \xrightarrow{p} 0$ then bounded convergence gives $(ℙ \otimes ℙ^\ast)(\Vert Z _ n^\ast - Z\Vert \gt \epsilon) = 𝔼[U _ n(\epsilon)] \to 0$, and conversely if $𝔼[U _ n(\epsilon)] \to 0$ then Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) gives $ℙ(U _ n(\epsilon) \gt \delta) \le \delta^{-1}𝔼[U _ n(\epsilon)] \to 0$ for every ${\delta \gt 0}$; equivalently, $Z _ n^\ast \xrightarrow{p^\ast} Z$ iff the conditional Ky Fan metric $𝔼^\ast[\min(1, \Vert Z _ n^\ast - Z\Vert)] \xrightarrow{p} 0$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 538-542; manuscript p. 271.

**Note (references).** (1) Giné, Evarist and Joel Zinn (1990): “Bootstrapping general empirical measures,” *The Annals of Probability*, 18, 851-869. · [DOI 10.1214/aop/1176990862](https://doi.org/10.1214/aop/1176990862) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 10.1

**Depends on:** Definition 10.1

**Regime.** Ordinary convergence in probability of the original sequence.

**Delivers.** Convergence in bootstrap probability to the same limit.

**Statement.**
**Theorem 10.1** If $Z _ {n} \xrightarrow[p]{ } Z$ as $n \rightarrow \infty$ then $Z _ {n} \xrightarrow[p^{\ast}]{ } Z$.

**Proof.**
Fix ${\epsilon\gt0}$. Since $Z _ {n} \xrightarrow[p]{ } Z$ there is an $n$ sufficiently large such that

$$
    ℙ\left[\left\Vert Z _ {n}-Z\right\Vert\gt\epsilon\right]\lt\epsilon .
$$

Since the event $\left\Vert Z _ {n}-Z\right\Vert\gt\epsilon$ is non-random under the conditional probability $ℙ^{\ast}$, for such $n$,

$$
    ℙ^{\ast}\left[\left\Vert Z _ {n}-Z\right\Vert\gt\epsilon\right]=\left\lbrace\begin{array}{cc}
    0 & \text { with probability exceeding } 1-\epsilon \cr
    1 & \text { with probability less than } \epsilon .
    \end{array}\right.
$$

Since $\varepsilon$ is arbitrary we conclude $ℙ^{\ast}\left[\left\Vert Z _ {n}-Z\right\Vert\gt\epsilon\right] \xrightarrow[p]{ } 0$ as required.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.1`): The printed proof's intermediate identity $ℙ^\ast[\Vert Z _ n - Z\Vert \gt \epsilon] = \mathbb{1}\lbrace\Vert Z _ n - Z\Vert \gt \epsilon\rbrace \in \lbrace0, 1\rbrace$ implicitly assumes that **both $Z _ n$ and $Z$ are $\sigma(𝒳 _ n)$-measurable** (for instance when $Z _ n = T _ n(Y _ 1, \dots, Y _ n)$ is a sample statistic and $Z = c \in ℝ^m$ is a deterministic constant; counterexample to the ${\lbrace0, 1\rbrace}$ step: if $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $Z _ n = \sum _ {i=1}^n 2^{-i} Y _ i$, and $Z = \sum _ {i=1}^\infty 2^{-i} Y _ i$, then $Z _ n \xrightarrow{p} Z$ while $Z - Z _ n = \sum _ {i=n+1}^\infty 2^{-i} Y _ i$ is independent of $𝒳 _ n$, so $ℙ^\ast(\Vert Z _ n - Z\Vert \gt \epsilon) = ℙ(\vert Z - Z _ n\vert \gt \epsilon) \in (0, 1){}$). Nevertheless, `Theorem 10.1` holds in complete generality for *arbitrary* $ℱ$-measurable random vectors $Z _ n, Z$ on $(\Omega, ℱ, ℙ)$: for every ${\epsilon, \delta \gt 0}$, Markov's inequality and the law of iterated expectations yield $ℙ(ℙ^\ast(\Vert Z _ n - Z\Vert \gt \epsilon) \gt \delta) \le \delta^{-1}𝔼[ℙ^\ast(\Vert Z _ n - Z\Vert \gt \epsilon)] = \delta^{-1}ℙ(\Vert Z _ n - Z\Vert \gt \epsilon) \to 0$ as $n \to \infty$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 552-552; proof lines 1644-1659; manuscript p. 271.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L668-L689). Also: [`theorem_10_1_condExp`](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L691-L723)

---

[Previous part](part_01.md) · [Next part](part_03.md)
