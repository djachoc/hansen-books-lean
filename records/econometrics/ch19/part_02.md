[Econometrics: records](../README.md) / [`ch19`](../ch19.md) / part 2 of 6

### Definition (19.6 asymptotic bias and smoothing bias)

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator)

**Statement.**
We call the terms $h^{2} B _ {\mathrm{nw}}(x)$ and $h^{2} B _ {\mathrm{LL}}(x)$ the **asymptotic bias** of the estimators.

Theorem 19.1 shows that the asymptotic bias of the Nadaraya-Watson and local linear estimators is proportional to the squared bandwidth $h^{2}$ (the degree of smoothing) and to the functions $B _ {\mathrm{nw}}(x)$ and $B _ {\mathrm{LL}}(x)$. The asymptotic bias of the local linear estimator depends on the curvature (second derivative) of the CEF function $m(x)$ similarly to the asymptotic bias of the kernel density estimator in Theorem 17.1 of *Probability and Statistics for Economists*. When $m^{\prime \prime}(x)\lt0$ then $\widehat{m} _ {\mathrm{LL}}(x)$ is downwards biased. When $m^{\prime \prime}(x)\gt0$ then $\widehat{m} _ {\mathrm{LL}}(x)$ is upwards biased. Local averaging smooths $m(x)$, inducing bias, and this bias is increasing in the level of curvature of $m(x)$. This is called **smoothing bias**.

**Note.** Refers to the leading bias functions $B _ {\mathrm{nw}}(x)$ and $B _ {\mathrm{LL}}(x)$ characterized in Theorem 19.1. Section 19.6 Asymptotic Bias. Source passage: Ch_19/Ch_19.md, lines 235-237; manuscript p. 677.

---

### Result (19.7 finite-sample conditional variance of Nadaraya-Watson estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.3 Nadaraya-Watson estimator)

**Regime.** i.i.d. observations with conditional error variance sigma^2(X_i) = E[e_i^2 &#124; X_i]; inherited: Definition (19.1 nonparametric regression model)

**Delivers.** exact finite-sample conditional variance var[m_nw(x) &#124; X] of the Nadaraya-Watson estimator

**Statement.**
Since the denominator is a function only of $X _ {i}$ and the numerator is linear in $e _ {i}$ we can calculate that the finite sample variance of $\widehat{m} _ {\mathrm{nw}}(x)$ is

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} \sigma^{2}\left(X _ {i}\right)}{\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\right)^{2}} . \qquad (19.4)
$$

**Referenced equations:**

$$
    𝔼\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) 𝔼\left[Y _ {i} \mid X _ {i}\right]}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)}=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) m\left(X _ {i}\right)}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} . \qquad (19.3)
$$

**Proof.**
From (19.3) we deduce that

$$
    \widehat{m} _ {\mathrm{nw}}(x)-𝔼\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) e _ {i}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} .
$$

**Note (addendum).** Mathematical completion: Formula (19.4) holds on the $\sigma(𝑿)$-measurable event $\lbrace D _ {n}(x) \gt 0\rbrace$ where $D _ {n}(x) := \sum _ {i=1}^{n} K((X _ {i} - x)/h)$ and requires mutual independence of the pairs $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ together with $𝔼[e _ {i} \mid X _ {i}] = 0$ and $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i}) \lt \infty$ a.s. Specifically, mutual independence of $((e _ {i}, X _ {i})) _ {i=1}^{n}$ implies that $(e _ {1}, \dots, e _ {n})$ are conditionally independent given the full regressor vector $𝑿 = (X _ {1}, \dots, X _ {n})^{\prime}$, with $𝔼[e _ {i} \mid 𝑿] = 𝔼[e _ {i} \mid X _ {i}] = 0$ a.s., $𝔼[e _ {i}^{2} \mid 𝑿] = 𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i})$ a.s., and $𝔼[e _ {i}e _ {j} \mid 𝑿] = 𝔼[e _ {i} \mid 𝑿]𝔼[e _ {j} \mid 𝑿] = 0$ a.s. for $i \ne j$ (if observations are clustered as in Section 19.20, $𝔼[e _ {i}e _ {j} \mid 𝑿] \ne 0$ adds off-diagonal covariance terms to the numerator of (19.4)). Pulling out the $\sigma(𝑿)$-measurable weights $w _ {n i}(x) = K((X _ {i} - x)/h)/D _ {n}(x)$ on $\lbrace D _ {n}(x) \gt 0\rbrace$ gives $\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿] = 𝔼\bigl[\bigl(\sum _ {i=1}^{n} w _ {ni}(x)e _ {i}\bigr)^{2} \mid 𝑿\bigr] = \sum _ {i=1}^{n} w _ {ni}(x)^{2}𝔼[e _ {i}^{2} \mid 𝑿] + \sum _ {i \ne j} w _ {ni}(x)w _ {nj}(x)𝔼[e _ {i}e _ {j} \mid 𝑿] = \frac{\sum _ {i=1}^{n} K((X _ {i} - x)/h)^{2}\sigma^{2}(X _ {i})}{D _ {n}(x)^{2}}$.

**Note.** Derived immediately before the statement by subtracting the conditional expectation (19.3) from $\widehat{m} _ {\mathrm{nw}}(x)$. Section 19.7 Asymptotic Variance. Source passage: Ch_19/Ch_19.md, lines 256-260; proof lines 250-254; manuscript p. 679.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/ConditionalVariance.lean#L242-L289)

---

### Theorem 19.2

**Depends on:** Assumption 19.1, Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Result (19.7 finite-sample conditional variance of Nadaraya-Watson estimator), Definition (19.16 variance estimators and standard errors for kernel regression), hansen_2022_probabilitystatistics :: Theorem 17.6

**Regime.** i.i.d. sample; bounded second-order kernel K; inherited: Assumption 19.1, Definition 19.1

**Delivers.** asymptotic conditional variance R_K sigma^2(x) / (f(x) n h) + o_p((n h)^{-1}) for both Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.2** Under Assumption 19.1,

1. $\mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{R _ {K} \sigma^{2}(x)}{f(x) n h}+o _ {p}\left(\frac{1}{n h}\right)$.
2. $\mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿\right]=\frac{R _ {K} \sigma^{2}(x)}{f(x) n h}+o _ {p}\left(\frac{1}{n h}\right)$.
In these expressions

$$
    R _ {K}=\int _ {-\infty}^{\infty} K(u)^{2} d u
$$

is the **roughness** of the kernel $K(u)$.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} \sigma^{2}\left(X _ {i}\right)}{\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\right)^{2}} . \qquad (19.4)
$$

$$
    \widehat{f}(x)=\frac{1}{n b} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{b}\right) \qquad (19.19)
$$

**Proof.**
**Proof of Theorem 19.2.1.** Equation (19.4) states that

$$
    n h \mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\widehat{v}(x)}{\widehat{f}(x)^{2}}
$$

where

$$
    \widehat{v}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} \sigma^{2}\left(X _ {i}\right)
$$

and $\widehat{f}(x)$ is the estimator (19.19) of $f(x)$. Theorem 17.6 of *Probability and Statistics for Economists* established $\widehat{f}(x) \underset{p}{\longrightarrow} f(x)$. The proof is completed by showing $\widehat{v}(x) \underset{p}{\longrightarrow} R _ {K} \sigma^{2}(x) f(x)$.

First, writing the expectation as an integral with respect to $f(x)$, making the change-of-variables $v=x+h u$, and appealing to the continuity of $\sigma^{2}(x)$ and $f(x)$ at $x$,

$$
    \begin{aligned}
    𝔼[\widehat{v}(x)] & =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right)^{2} \sigma^{2}(v) f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} \sigma^{2}(x+h u) f(x+h u) d u \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} \sigma^{2}(x) f(x)+o(1) \cr
    & =R _ {K} \sigma^{2}(x) f(x) .
    \end{aligned}
$$

Second, because $\widehat{v}(x)$ is an average of independent random variables and the variance is smaller than the second moment

$$
    \begin{aligned}
    n h \mathop{\mathrm{var}}\nolimits[\widehat{v}(x)] & =\frac{1}{h} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)^{2} \sigma^{2}(X)\right] \cr
    & \leq \frac{1}{h} \int _ {-\infty}^{\infty} K\left(\frac{v-x}{h}\right)^{4} \sigma^{4}(v) f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)^{4} \sigma^{4}(x+h u) f(x+h u) d u \cr
    & \leq \bar{K}^{2} R _ {k} \sigma^{4}(x) f(x)+o(1)
    \end{aligned}
$$

so $\mathop{\mathrm{var}}\nolimits[\widehat{v}(x)] \rightarrow 0$.

We deduce from Markov's inequality that $\widehat{v}(x) \underset{p}{\longrightarrow} R _ {K} \sigma^{2}(x) f(x)$, completing the proof.

**Note (printed slip).** In the proof, the expansion of $𝔼[\widehat{v}(x)]$ omits $d u$ in $\int _ {-\infty}^{\infty} K(u)^2 \sigma^2(x) f(x) + o(1)$ and drops $+ o(1)$ on the final line $= R _ K \sigma^2(x) f(x)$.

**Note (printed slip).** In the proof, the upper bound for $nh\mathop{\mathrm{var}}\nolimits[\widehat{v}(x)]$ prints $R _ k$ with a lowercase subscript; read $R _ K$.

**Note (addendum).** Mathematical completion (rigorous details for Part 1 and omitted proof of Part 2): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d., `Assumption 19.1` holds, and $K$ satisfies `Definition 19.1` (variance normalization `Definition 19.2` is not required for either part; if $K$ has unbounded support, assume $𝔼[\sigma^{2}(X)] \lt \infty$ and $\lim _ {\vert u\vert\to\infty}\vert u\vert^{3}K(u)^{2} = 0$, which holds for $K = \phi$, and truncate sums at $\vert X _ {i} - x\vert \le \delta$ via `Theorem 6.1`). (1) *Part 1 (NW details)*: On $[x - \delta, x + \delta] \subset 𝒩$, continuity of $\sigma^{2}$ and $f$ implies $\sup _ {\vert u\vert\le a}\vert\sigma^{2}(x + hu)f(x + hu) - \sigma^{2}(x)f(x)\vert \to 0$ as $h \to 0$, justifying $𝔼[\widehat{v}(x)] = R _ {K}\sigma^{2}(x)f(x) + o(1)$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{v}(x)] \le \bar{K}^{2}R _ {K}\sigma^{4}(x)f(x) + o(1)$; Markov's inequality gives $\widehat{v}(x) \xrightarrow{p} R _ {K}\sigma^{2}(x)f(x)$, and since $\widehat{f}(x) \xrightarrow{p} f(x) \gt 0$ (`hansen_2022_probabilitystatistics :: Theorem 17.6`), `Theorem 6.6` yields $nh\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿] = \widehat{v}(x)/\widehat{f}(x)^{2} \xrightarrow{p} R _ {K}\sigma^{2}(x)/f(x)$ on $\lbrace\widehat{f}(x) \gt 0\rbrace$ ($ℙ \to 1$). (2) *Omitted proof of Part 2 (LL)* (Ruppert and Wand (1994, Theorem 2.1)): By `Result (19.16 exact conditional variance of local polynomial estimator)` at $p = 1$ with $𝑨 _ {h} = \mathop{\mathrm{diag}}\nolimits(1, h)$ and $U _ {i} = (X _ {i} - x)/h$, on $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$ we have $nh\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿] = e _ {1}^{\prime}𝑺 _ {n}^{-1}𝑻 _ {n}𝑺 _ {n}^{-1}e _ {1}$, where

$$
    𝑺 _ {n} = (nh)^{-1}\sum _ {i=1}^{n} K(U _ {i})\begin{pmatrix} 1 & U _ {i} \cr U _ {i} & U _ {i}^{2} \end{pmatrix}
$$

and

$$
    𝑻 _ {n} := (nh)^{-1}\sum _ {i=1}^{n} K(U _ {i})^{2}\sigma^{2}(X _ {i})\begin{pmatrix} 1 & U _ {i} \cr U _ {i} & U _ {i}^{2} \end{pmatrix} .
$$

Under `Assumption 19.1` alone (without differentiability of $m$, $f$, or $\sigma^{2}$), $𝔼[(nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{r}K(U _ {i})] = \int u^{r}K(u)f(x + hu)\thinspace du = f(x)\int u^{r}K(u)\thinspace du + o(1)$ and $\mathop{\mathrm{var}}\nolimits[(nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{r}K(U _ {i})] = O((nh)^{-1})$ for $r \in \lbrace0, 1, 2\rbrace$, so $𝑺 _ {n} \xrightarrow{p} f(x)\mathop{\mathrm{diag}}\nolimits(1, \kappa _ {2}(K)) \gt 0$ ($\kappa _ {2}(K) = \int u^{2}K(u)\thinspace du \gt 0$, $\int u K(u)\thinspace du = 0$). Analogously, for $r \in \lbrace0, 1, 2\rbrace$, $𝔼[(nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{r}K(U _ {i})^{2}\sigma^{2}(X _ {i})] = \int u^{r}K(u)^{2}\sigma^{2}(x + hu)f(x + hu)\thinspace du = \sigma^{2}(x)f(x)\int u^{r}K(u)^{2}\thinspace du + o(1)$ and its variance is $O((n h)^{-1})$, so symmetry $K(-u)^{2} = K(u)^{2}$ ($\int u K(u)^{2}\thinspace du = 0$) gives $𝑻 _ {n} \xrightarrow{p} \sigma^{2}(x)f(x)\mathop{\mathrm{diag}}\nolimits(R _ {K}, \int u^{2}K(u)^{2}\thinspace du)$. Because both limit matrices are diagonal, `Theorem 6.6` gives $e _ {1}^{\prime}𝑺 _ {n}^{-1}𝑻 _ {n}𝑺 _ {n}^{-1}e _ {1} \xrightarrow{p} f(x)^{-2}\cdot\sigma^{2}(x)f(x)R _ {K} = R _ {K}\sigma^{2}(x)/f(x)$, explaining why local slope estimation does not inflate the interior asymptotic variance of $\widehat{m} _ {\mathrm{LL}}(x)$ relative to $\widehat{m} _ {\mathrm{nw}}(x)$.

**Note.** Section 19.26 proves part 1 (for the Nadaraya-Watson estimator) under the bounded-support kernel assumption stated at the start of Section 19.26. For part 2 (the local linear estimator), the text after the theorem refers to Fan and Gijbels (1996). Section 19.7 Asymptotic Variance. Source passage: Ch_19/Ch_19.md, lines 264-272; proof lines 1043-1081; manuscript p. 679.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/InteriorLimits.lean#L226-L304)

---

### Definition (19.7 asymptotic variance)

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator)

**Statement.**
We call the leading terms in Theorem 19.2 the **asymptotic variance** of the estimators.

**Note.** Refers to the leading variance term $R _ K \sigma^2(x) / (f(x) n h)$ established in Theorem 19.2. Section 19.7 Asymptotic Variance. Source passage: Ch_19/Ch_19.md, lines 276-276; manuscript p. 679.

---

### Definition (19.8 AMSE and AIMSE)

**Depends on:** Definition (19.6 asymptotic bias and smoothing bias), Definition (19.7 asymptotic variance)

**Statement.**
We define the **asymptotic MSE (AMSE)** of an estimator $\widehat{m}(x)$ as the sum of its squared asymptotic bias and asymptotic variance. Using Theorems 19.1 and 19.2 for the Nadaraya-Watson and local linear estimators, we obtain

$$
    \mathop{\mathrm{AMSE}}\nolimits(x) \stackrel{\text { def }}{=} h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}
$$

where $B(x)=B _ {\mathrm{nw}}(x)$ for the Nadaraya-Watson estimator and $B(x)=B _ {\mathrm{LL}}(x)$ for the local linear estimator. This is the asymptotic MSE for the estimator $\widehat{m}(x)$ for a single point $x$.

A global measure of fit can be obtained by integrating $\mathop{\mathrm{AMSE}}\nolimits(x)$. It is standard to weight the AMSE by $f(x) w(x)$ for some integrable weight function $w(x)$. This is called the **asymptotic integrated MSE (AIMSE)**. Let $S$ be the support of $X$ (the region where $f(x)\gt0$ ).

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

where

$$
    \begin{aligned}
    \bar{B} & =\int _ {S} B(x)^{2} f(x) w(x) d x \cr
    \bar{\sigma}^{2} & =\int _ {S} \sigma^{2}(x) w(x) d x .
    \end{aligned}
$$

The weight function $w(x)$ can be omitted if $S$ is bounded. Otherwise, a common choice is $w(x)=$ $\mathbb{1}\left\lbrace\xi _ {1} \leq x \leq \xi _ {2}\right\rbrace$. An integrable weight function is needed when $X$ has unbounded support to ensure that $\bar{\sigma}^{2}\lt\infty$.

**Note (addendum).** Mathematical completion: Well-posedness of (19.5) requires $n \ge 1$, $h \gt 0$, and a Borel-measurable nonnegative weight function $w : S \to [0, \infty)$ such that both $\bar{B} = \int _ {S} B(x)^{2}f(x)w(x)\thinspace dx \lt \infty$ and $\bar{\sigma}^{2} = \int _ {S} \sigma^{2}(x)w(x)\thinspace dx \lt \infty$. Even when the support $S = [\underline{x}, \bar{x}]$ is compact, omitting $w(x)$ (setting $w(x) \equiv 1$ on $S$) requires two mathematical cautions: (1) if $f(x) \to 0$ at $\partial S$, $\int _ {S} \sigma^{2}(x)\thinspace dx \lt \infty$ requires bounded $\sigma^{2}$ even though $f$ cancels out of $(R _ {K}\sigma^{2}(x)/(nh f(x)))f(x)$, while for Nadaraya–Watson $B _ {\mathrm{nw}}(x)^{2}f(x)$ contains $(f'(x)^{2}/f(x))m'(x)^{2}$ which can fail to be integrable if $f$ vanishes poorly; and (2) for Nadaraya–Watson on $S = [\underline{x}, \bar{x}]$ with $f \gt 0$ up to $\partial S$, `Theorem 19.5` shows that within boundary strips $[\underline{x}, \underline{x} + ah] \cup [\bar{x} - ah, \bar{x}]$ of width $O(h)$, the actual conditional bias is $O(h)$ rather than $O(h^{2})$, contributing $\int _ {\text{boundary}}(O(h))^{2}f(x)\thinspace dx = O(h^{3}) \gg O(h^{4})$ to the exact unweighted $\mathop{\mathrm{IMSE}}\nolimits _ {n}(h)$ unless $w(x)$ vanishes on a neighborhood of $\partial S$ (Härdle and Marron (1985, Condition (A.5))), whereas for local linear regression (`Theorem 19.6`) the boundary bias stays $O(h^{2})$ so the boundary strip contributes only $O(h^{5}) = o(h^{4})$.

**Note.** Section 19.8 AIMSE. Source passage: Ch_19/Ch_19.md, lines 281-304; manuscript p. 679-680.

**Note (references).** (1) Härdle, W. and J. S. Marron (1985), "Optimal bandwidth selection in nonparametric regression function estimation," The Annals of Statistics, 13(4), 1465-1481. · [DOI 10.1214/aos/1176349748](https://doi.org/10.1214/aos/1176349748)

---

### Theorem 19.3

**Depends on:** Definition (19.8 AMSE and AIMSE), Exercise 19.2

**Regime.** positive weighted integrated squared bias B-bar > 0 and weighted variance sigma-bar^2 > 0 in AIMSE (19.5); inherited: Definition (19.8 AMSE and AIMSE)

**Delivers.** AIMSE-minimizing bandwidth h_0 = (R_K sigma-bar^2 / (4 B-bar))^{1/5} n^{-1/5} and optimal AIMSE rate O(n^{-4/5})

**Statement.**
**Theorem 19.3** The bandwidth which minimizes the AIMSE (19.5) is

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

With $h \sim n^{-1 / 5}$ then $\mathop{\mathrm{AIMSE}}\nolimits[\widehat{m}(x)]=O\left(n^{-4 / 5}\right)$.

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

**Proof.** Not proved in source. The book says: "(See Exercise 19.2.)"

**Note (addendum).** Mathematical completion (strict positivity hypotheses and omitted proof): Minimizing $\mathop{\mathrm{AIMSE}}\nolimits(h) = h^{4}\bar{B} + \frac{R _ {K}}{nh}\bar{\sigma}^{2}$ over $h \in (0, \infty)$ implicitly requires $n \ge 1$, $0 \lt R _ {K} \lt \infty$, $0 \lt \bar{\sigma}^{2} \lt \infty$, and strictly positive integrated squared bias $0 \lt \bar{B} \lt \infty$: if $\bar{B} = 0$ (for example when $m(x) = \alpha$ is constant on $\mathop{\mathrm{supp}}\nolimits(w)$ as in `Exercise 19.5`, or when $m(x) = \alpha + \beta x$ is affine under local linear regression so $m''(x) \equiv 0$), then $\mathop{\mathrm{AIMSE}}\nolimits(h) = \frac{R _ {K}\bar{\sigma}^{2}}{nh}$ is strictly decreasing on $(0, \infty)$ with $\inf _ {h \gt 0}\mathop{\mathrm{AIMSE}}\nolimits(h) = \lim _ {h\to\infty}\mathop{\mathrm{AIMSE}}\nolimits(h) = 0$, no finite minimizer exists on $(0, \infty)$, and formula (19.6) divides by zero. *Proof under* $0 \lt \bar{B}, \bar{\sigma}^{2}, R _ {K} \lt \infty$: Define $A : (0, \infty) \to (0, \infty)$ by $A(h) := h^{4}\bar{B} + c _ {n}h^{-1}$ with $c _ {n} := R _ {K}\bar{\sigma}^{2}/n \gt 0$. Then $A \in C^{\infty}((0, \infty))$ with $\lim _ {h \downarrow 0} A(h) = +\infty$, $\lim _ {h \to \infty} A(h) = +\infty$, first derivative $A'(h) = 4\bar{B}h^{3} - c _ {n}h^{-2} = h^{-2}(4\bar{B}h^{5} - c _ {n})$, and second derivative $A''(h) = 12\bar{B}h^{2} + 2c _ {n}h^{-3} \gt 0$ for every $h \gt 0$. Since $A$ is strictly convex on $(0, \infty)$, the unique root $h _ {0} = (c _ {n}/(4\bar{B}))^{1/5} = \bigl(\frac{R _ {K}\bar{\sigma}^{2}}{4\bar{B}}\bigr)^{1/5}n^{-1/5}$ of $A'(h) = 0$ is the unique global minimizer of $A$ on $(0, \infty)$ (equivalently, applying the 5-term AM–GM inequality to $h^{4}\bar{B}$ and four copies of $\frac{1}{4}c _ {n}h^{-1}$ gives $A(h) \ge 5\bigl(h^{4}\bar{B}(c _ {n}/(4h))^{4}\bigr)^{1/5} = 5\cdot 4^{-4/5}(R _ {K}^{4}\bar{B}\bar{\sigma}^{8})^{1/5}n^{-4/5}$ for all $h \gt 0$, with equality if and only if $h^{4}\bar{B} = \frac{1}{4}c _ {n}h^{-1} \iff h = h _ {0}$). Finally, if $h = h _ {n}$ satisfies $h _ {n} \sim n^{-1/5}$ in the order sense $0 \lt c _ {1} \le n^{1/5}h _ {n} \le c _ {2} \lt \infty$, then $0 \le \mathop{\mathrm{AIMSE}}\nolimits(h _ {n}) = (n^{1/5}h _ {n})^{4}\bar{B}n^{-4/5} + R _ {K}\bar{\sigma}^{2}(n^{1/5}h _ {n})^{-1}n^{-4/5} \le (c _ {2}^{4}\bar{B} + c _ {1}^{-1}R _ {K}\bar{\sigma}^{2})n^{-4/5} = O(n^{-4/5})$.

**Note.** The book defers the proof to Exercise 19.2, which is marked UNVERIFIED (an exercise posed without a solution). Section 19.8 AIMSE. Source passage: Ch_19/Ch_19.md, lines 308-314; manuscript p. 680.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L221-L258). Also: [`theorem_19_3_bounded_ratio`](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L260-L271)

---

### Theorem 19.4

**Depends on:** Definition 19.1, Definition 19.2, Definition (19.3 common normalized second-order kernels), Definition (19.8 AMSE and AIMSE), Theorem 19.3, hansen_2022_probabilitystatistics :: Theorem 17.4

**Regime.** normalized second-order kernels evaluated at the AIMSE-optimal bandwidth h_0; inherited: Definition 19.1, Definition 19.2, Definition (19.8 AMSE and AIMSE), Theorem 19.3

**Delivers.** optimality of the Epanechnikov kernel for minimizing AIMSE (19.5) of the Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.4** The AIMSE (19.5) of the Nadaraya-Watson and Local Linear regression estimators is minimized by the Epanechnikov kernel.

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Proof.**
Inserting (19.6) into (19.5) plus some algebra we find that the AIMSE using the optimal bandwidth is

$$
    \mathop{\mathrm{AIMSE}}\nolimits _ {0} \simeq 1.65\left(R _ {K}^{4} \bar{B} \bar{\sigma}^{8}\right)^{1 / 5} n^{-4 / 5} .
$$

This depends on the kernel $K(u)$ only through the constant $R _ {K}$. Since the Epanechnikov kernel has the smallest value ${ }^{1}$ of $R _ {K}$ it is also the kernel which produces the smallest AIMSE. This is true for both the NW and LL estimators.

**Note (addendum).** Mathematical completion (exact constant and self-contained proof of Epanechnikov optimality): Assuming $0 \lt \bar{B}, \bar{\sigma}^{2} \lt \infty$ and optimizing over kernels $K$ satisfying `Definition 19.1` and `Definition 19.2`, substituting $h _ {0} = (R _ {K}\bar{\sigma}^{2}/(4\bar{B}))^{1/5}n^{-1/5}$ from (19.6) into (19.5) yields the exact minimized AIMSE $\mathop{\mathrm{AIMSE}}\nolimits _ {0}(K) = (4^{-4/5} + 4^{1/5})(R _ {K}^{4}\bar{B}\bar{\sigma}^{8})^{1/5}n^{-4/5} = 5\cdot 4^{-4/5}(R _ {K}^{4}\bar{B}\bar{\sigma}^{8})^{1/5}n^{-4/5}$, where $5\cdot 4^{-4/5} \approx 1.64938 \simeq 1.65$. Because $r \mapsto r^{4/5}$ is strictly increasing on $(0, \infty)$, minimizing $\mathop{\mathrm{AIMSE}}\nolimits _ {0}(K)$ (or minimizing (19.5) at any fixed $h \gt 0$) is equivalent to minimizing $R _ {K} = \int _ {-\infty}^{\infty} K(u)^{2}\thinspace du$ subject to $K(u) \ge 0$, $\int _ {-\infty}^{\infty} K(u)\thinspace du = 1$, and $\int _ {-\infty}^{\infty} u^{2}K(u)\thinspace du = 1$ (nonnegativity $K \ge 0$ is indispensable, as signed kernels on $[-L, L]$ achieve $R _ {K} = O(L^{-1}) \to 0$; for unnormalized kernels with $\kappa _ {2}(K) = \int u^{2}K(u)\thinspace du \ne 1$, $\mathop{\mathrm{AIMSE}}\nolimits _ {0}(K)$ depends on the scale-invariant functional $\kappa _ {2}(K)^{2/5}R _ {K}^{4/5}$, which reduces to the normalized problem via `Definition 19.2`). To prove $R _ {K} \ge R _ {K _ {\ast}}$ directly without heuristic Lagrange multipliers (cf. `hansen_2022_probabilitystatistics :: Theorem 17.4`; Hodges and Lehmann (1956); Epanechnikov (1969)), define $q(u) := \frac{3}{4\sqrt{5}}(1 - u^{2}/5)$ and the normalized Epanechnikov kernel $K _ {\ast}(u) := \max(q(u), 0) = q(u)\mathbb{1}\lbrace\vert u\vert \lt \sqrt{5}\rbrace$, which satisfies $\int _ {-\infty}^{\infty} K _ {\ast}(u)\thinspace du = 1$, $\int _ {-\infty}^{\infty} u^{2}K _ {\ast}(u)\thinspace du = 1$, and $R _ {K _ {\ast}} = \int _ {\vert u\vert\lt\sqrt{5}} K _ {\ast}(u)q(u)\thinspace du = \frac{3}{4\sqrt{5}}(1 - \frac{1}{5}) = \frac{3\sqrt{5}}{25}$. For any measurable $K \ge 0$ with $\int _ {-\infty}^{\infty} K(u)\thinspace du = 1$, $\int _ {-\infty}^{\infty} u^{2}K(u)\thinspace du = 1$, and $R _ {K} \lt \infty$, linearity gives $\int _ {-\infty}^{\infty} K(u)q(u)\thinspace du = \frac{3}{4\sqrt{5}}(1 - \frac{1}{5}) = R _ {K _ {\ast}}$; since $K _ {\ast}(u) - q(u) = 0$ on $\vert u\vert \lt \sqrt{5}$ and $K _ {\ast}(u) - q(u) = \frac{3}{20\sqrt{5}}(u^{2} - 5) \ge 0$ on $\vert u\vert \ge \sqrt{5}$, expanding $\int _ {-\infty}^{\infty}(K(u) - K _ {\ast}(u))^{2}\thinspace du \ge 0$ yields the exact identity $R _ {K} - R _ {K _ {\ast}} = \int _ {-\infty}^{\infty}(K(u) - K _ {\ast}(u))^{2}\thinspace du + \frac{3}{10\sqrt{5}}\int _ {\vert u\vert\ge\sqrt{5}}(u^{2} - 5)K(u)\thinspace du \ge 0$, with equality if and only if $K = K _ {\ast}$ Lebesgue-a.e.

**Note.** Derived immediately before the boxed statement by substituting (19.6) into (19.5) to obtain $\mathop{\mathrm{AIMSE}}\nolimits _ 0$ proportional to $R _ K^{4/5}$ and appealing (via Footnote 1) to Theorem 17.4 of *Probability and Statistics for Economists*. Section 19.8 AIMSE. Source passage: Ch_19/Ch_19.md, lines 326-326; proof lines 318-324; manuscript p. 681.

**Note (references).** (1) Epanechnikov, V. A. (1969): “Non-parametric estimation of a multivariate probability density,” *Theory of Probability & Its Applications*, 14, 153-158. · [DOI 10.1137/1114019](https://doi.org/10.1137/1114019) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Hodges, Joseph L., Jr. and Erich L. Lehmann (1956): “The efficiency of some nonparametric competitors of the *t*-test,” *Annals of Mathematical Statistics*, 27, 324-335. · [DOI 10.1214/aoms/1177728261](https://doi.org/10.1214/aoms/1177728261)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L273-L303). Also: [`theorem_19_4_unique`](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L305-L317)

---

[Previous part](part_01.md) · [Next part](part_03.md)
