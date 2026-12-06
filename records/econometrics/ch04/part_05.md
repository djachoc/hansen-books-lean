[Econometrics: records](../README.md) / [`ch04`](../ch04.md) / part 5 of 6

### Result (4.14 downward bias of HC0)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Result (4.10 conditional moments of residuals), Assumption 4.3

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** downward conditional bias of the HC0 covariance estimator

**Statement.**
This calculation shows that $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}$ is biased towards zero.

**Referenced equations:**

$$
    𝔼\left[e^{2} \mid X\right]=\sigma^{2}(X)=\sigma^{2} \qquad (4.3)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

**Proof.**
In general, the bias of the covariance matrix estimators is complicated but simplify under the assumption of homoskedasticity (4.3). For example, using (4.27),

$$
    \begin{aligned}
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0} \mid 𝑿\right] & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} 𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(1-h _ {i i}\right) \sigma^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}-\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} h _ {i i}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} \cr
    & \lt\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}=𝑽 _ {\widehat{\beta}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, `Assumption 4.1`, `Assumption 4.2`, and `Assumption 4.3`, with **strict** error-variance positivity $\sigma^{2} \gt 0$ required for the strict Loewner inequality $\lt$ in the final line (at $\sigma^{2} = 0$, both sides equal $𝟎$). To verify that the subtracted bias matrix $𝑩 := \sigma^{2}(𝑿'𝑿)^{-1}(\sum _ {i=1}^{n}h _ {ii}X _ {i}X _ {i}')(𝑿'𝑿)^{-1}$ is **strictly positive definite** ($𝑩 \gt 𝟎$) whenever $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $\sigma^{2} \gt 0$: for any $v \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$, $u := (𝑿'𝑿)^{-1}v \ne 𝟎$ implies $𝑿u \ne 𝟎$ since $\ker(𝑿) = \lbrace 𝟎\rbrace$, so $X _ {i _ {0}}'u \ne 0$ for some $i _ {0} \in \lbrace1, \dots, n\rbrace$; then $X _ {i _ {0}} \ne 𝟎$ and $(𝑿'𝑿)^{-1} \gt 𝟎$ imply $h _ {i _ {0}i _ {0}} = X _ {i _ {0}}'(𝑿'𝑿)^{-1}X _ {i _ {0}} \gt 0$, whence $v'𝑩v = \sigma^{2}\sum _ {i=1}^{n}h _ {ii}(X _ {i}'u)^{2} \ge \sigma^{2}h _ {i _ {0}i _ {0}}(X _ {i _ {0}}'u)^{2} \gt 0$. Under general heteroskedasticity (`Result (4.10 conditional moments of residuals)`), $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \mid 𝑿] - 𝑽 _ {\widehat{\beta}} = (𝑿'𝑿)^{-1}\bigl[\sum _ {i=1}^{n}X _ {i}X _ {i}'(-2h _ {ii}\sigma _ {i}^{2} + \sum _ {j=1}^{n}P _ {ij}^{2}\sigma _ {j}^{2})\bigr] (𝑿'𝑿)^{-1}$ (Chesher and Jewitt (1987, Theorem 1)), which need not even be negative semidefinite if low-leverage observations have much larger $\sigma _ {j}^{2}$ than high-leverage observations.

**Note.** Section 4.14 substitutes (4.27) and isolates the leverage-weighted subtraction. Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 915-915; proof lines 904-913; manuscript p. 115.

**Note (references).** (1) Chesher, Andrew and Ian Jewitt (1987): “The bias of a heteroskedasticity consistent covariance matrix estimator,” *Econometrica*, 55, 1217-1222. · [DOI 10.2307/1911269](https://doi.org/10.2307/1911269)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1854-L1977)

---

### Result (4.14 unbiasedness of HC2)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Result (4.10 conditional variance of standardized residuals), Assumption 4.3, Exercise 4.11

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity and the HC2 adjustment defined; inherited: Assumptions 4.1–4.3

**Delivers.** unbiasedness of the HC2 covariance estimator conditional on the design

**Statement.**
By a similar calculation (again under homoskedasticity) we can calculate that the HC2 estimator is unbiased

$$
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} . \qquad (4.41)
$$

(See Exercise 4.11.)

**Proof.** Not proved in source. The book says: "(See Exercise 4.11.)"

**Note (addendum).** Mathematical completion (omitted proof of (4.41)): Assume $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3` (or $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s.), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event (making the result self-contained without unverified `Exercise 4.11`; if $h _ {i i} = 1$ for any $i$, $\mathrm{HC2}$ is undefined). Pulling the $\sigma(𝑿)$-measurable matrices $(𝑿'𝑿)^{-1}$ and $(1 - h _ {i i})^{-1}X _ {i}X _ {i}'$ out of the conditional expectation via `Theorem 2.3` and substituting $𝔼[\widehat{e} _ {i}^{2} \mid 𝑿] = (1 - h _ {ii})\sigma^{2}$ from (4.27) gives $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} \mid 𝑿]$ ${} = (𝑿'𝑿)^{-1}\bigl(\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}X _ {i}X _ {i}'𝔼[\widehat{e} _ {i}^{2} \mid 𝑿]\bigr)(𝑿'𝑿)^{-1}$ ${} = (𝑿'𝑿)^{-1}\bigl(\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}(1 - h _ {ii})\sigma^{2}X _ {i}X _ {i}'\bigr)(𝑿'𝑿)^{-1}$ ${} = \sigma^{2}(𝑿'𝑿)^{-1}(𝑿'𝑿)(𝑿'𝑿)^{-1}$ ${} = \sigma^{2}(𝑿'𝑿)^{-1}$ ${} = 𝑽 _ {\widehat{\beta}}$ (Horn, Horn, and Duncan (1975)). Under general heteroskedasticity (`Assumption 4.2` without `Assumption 4.3`), using $\sum _ {j \ne i}P _ {ij}^{2} = h _ {ii}(1 - h _ {ii})$ gives $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} \mid 𝑿] - 𝑽 _ {\widehat{\beta}} = (𝑿'𝑿)^{-1}\bigl[\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}X _ {i}X _ {i}'\sum _ {j \ne i}P _ {ij}^{2}(\sigma _ {j}^{2} - \sigma _ {i}^{2})\bigr] (𝑿'𝑿)^{-1}$.

**Note.** The text refers to a calculation similar to the preceding HC0 calculation. The book defers the proof to Exercise 4.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 917-923; manuscript p. 115.

**Note (references).** (1) Horn, S. D., R. A. Horn, and D. B. Duncan. (1975): “Estimating heteroscedastic variances in linear model,” *Journal of the American Statistical Association*, 70, 380-385. · [DOI 10.1080/01621459.1975.10479877](https://doi.org/10.1080/01621459.1975.10479877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1979-L2020)

---

### Result (4.14 conservativeness of HC3)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Assumption 4.1, Assumption 4.2, Theorem 4.2

**Regime.** i.i.d. linear regression with finite second moments allowing conditional heteroskedasticity, with the leave-one-out estimators defined; inherited: Assumptions 4.1 and 4.2

**Delivers.** the conditional expected HC3 covariance estimate weakly exceeds the OLS covariance matrix

**Statement.**
Another interesting calculation shows that in general (that is, without assuming homoskedasticity) the HC3 estimator is biased away from zero.

This means that the HC3 estimator is conservative in the sense that it is weakly larger (in expectation) than the correct variance for any realization of $𝑿$.

**Referenced equations:**

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

**Proof.**
Indeed, using the definition of the prediction errors (3.44)

$$
    \widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=e _ {i}-X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)
$$

so

$$
    \tilde{e} _ {i}^{2}=e _ {i}^{2}-2 X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right) e _ {i}+\left(X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)\right)^{2} .
$$

Note that $e _ {i}$ and $\widehat{\beta} _ {(-i)}$ are functions of non-overlapping observations and are thus independent. Hence $𝔼\left[\left(\widehat{\beta} _ {(-i)}-\beta\right) e _ {i} \mid 𝑿\right]=0$ and

$$
    \begin{aligned}
    𝔼\left[\tilde{e} _ {i}^{2} \mid 𝑿\right] & =𝔼\left[e _ {i}^{2} \mid 𝑿\right]-2 X _ {i}^{\prime} 𝔼\left[\left(\widehat{\beta} _ {(-i)}-\beta\right) e _ {i} \mid 𝑿\right]+𝔼\left[\left(X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)\right)^{2} \mid 𝑿\right] \cr
    & =\sigma _ {i}^{2}+𝔼\left[\left(X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)\right)^{2} \mid 𝑿\right] \cr
    & \geq \sigma _ {i}^{2} .
    \end{aligned}
$$

It follows that

$$
    \begin{aligned}
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} \mid 𝑿\right] & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} 𝔼\left[\widetilde{e} _ {i}^{2} \mid 𝑿\right]\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & \geq\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \sigma _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}=𝑽 _ {\widehat{\beta}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Exact hypotheses require $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2` (specifically $𝔼[𝒆 \mid 𝑿] = 𝟎$ and conditional uncorrelatedness $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ for $i \ne j$, with $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma _ {i}^{2} \lt \infty$ a.s.), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event so that $𝑿 _ {(-i)}'𝑿 _ {(-i)} = 𝑿'𝑿 - X _ {i}X _ {i}'$ is invertible for every $i = 1, \dots, n$ (`Theorem A.1` item 8 gives $\det(𝑿'𝑿 - X _ {i}X _ {i}') = (1 - h _ {ii})\det(𝑿'𝑿) \gt 0 \iff h _ {ii} \lt 1$, and `Result (A.6 Sherman-Morrison formula)` then gives the inverse). Explicitly, on $\lbrace\bar{h} \lt 1\rbrace$, $\widehat{\beta} _ {(-i)} - \beta = (𝑿 _ {(-i)}'𝑿 _ {(-i)})^{-1}\sum _ {j \ne i}X _ {j}e _ {j}$, so `Theorem 2.3` and $𝔼[e _ {j}e _ {i} \mid 𝑿] = 0$ ($j \ne i$) give $𝔼[(\widehat{\beta} _ {(-i)} - \beta)e _ {i} \mid 𝑿] = (𝑿 _ {(-i)}'𝑿 _ {(-i)})^{-1}\sum _ {j \ne i}X _ {j}𝔼[e _ {j}e _ {i} \mid 𝑿] = 𝟎$ a.s., while $𝔼[(X _ {i}'(\widehat{\beta} _ {(-i)} - \beta))^{2} \mid 𝑿] = X _ {i}'\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {(-i)} \mid 𝑿]X _ {i} = (1 - h _ {ii})^{-2}\sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2} \ge 0$. Substituting into (4.39) yields the exact closed-form upward Loewner bias $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} \mid 𝑿] - 𝑽 _ {\widehat{\beta}} = (𝑿'𝑿)^{-1}\bigl[\sum _ {i=1}^{n}(1 - h _ {ii})^{-2}\bigl(\sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2}\bigr)X _ {i}X _ {i}'\bigr] (𝑿'𝑿)^{-1} \ge 𝟎$, which parallels (cf.) the jackknife upward-bias inequality of Efron and Stein (1981, Theorem 2), although that inequality concerns the deleted-sample statistics rather than $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ (Chesher and Jewitt (1987)).

**Note.** Section 4.14 expands the deleted squared prediction error and substitutes its conditional expectation in the HC3 formula. Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 927-927, 959-959; proof lines 928-957; manuscript p. 115.

**Note (references).** (1) Chesher, Andrew and Ian Jewitt (1987): “The bias of a heteroskedasticity consistent covariance matrix estimator,” *Econometrica*, 55, 1217-1222. · [DOI 10.2307/1911269](https://doi.org/10.2307/1911269) (2) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2022-L2164)

---

### Definition 4.2

**Depends on:** none

**Statement.**
**Definition 4.2** A **standard error** $s(\widehat{\beta})$ for a real-valued estimator $\widehat{\beta}$ is an estimator of the standard deviation of the distribution of $\widehat{\beta}$.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 6.11`), for a real-valued estimator $\widehat{\beta}$ with finite (conditional or unconditional) variance $V _ {\widehat{\beta}} \ge 0$, a standard error $s(\widehat{\beta}) = \widehat{V} _ {\widehat{\beta}}^{1/2} \in [0, \infty)$ requires a nonnegative variance estimator $\widehat{V} _ {\widehat{\beta}} \ge 0$ almost surely. By Jensen's inequality (`hansen_2022_probabilitystatistics :: Result (6.14 bias of the standard error)`), because $u \mapsto u^{1/2}$ is strictly concave on $(0, \infty)$, even an exactly conditionally unbiased variance estimator $𝔼[\widehat{V} _ {\widehat{\beta}} \mid 𝑿] = V _ {\widehat{\beta}}$ (such as $\widehat{𝑽} _ {\widehat{\beta}}^{0}$ or $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}}$ under homoskedasticity) yields a downward-biased standard error $𝔼[s(\widehat{\beta}) \mid 𝑿] \lt V _ {\widehat{\beta}}^{1/2}$ whenever $\widehat{V} _ {\widehat{\beta}}$ is nondegenerate conditional on $𝑿$.

**Note.** Section 4.15 Standard Errors. Source passage: Ch_04/Ch_04.md, lines 973-973; manuscript p. 116.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (4.15 coefficient standard errors)

**Depends on:** Definition 4.2, Definition (4.13 homoskedastic covariance matrix estimator), Definition (4.11 bias-corrected error variance estimator)

**Regime.** deterministic calculation from the classical homoskedastic covariance matrix estimator; inherited: Assumption 4.3

**Delivers.** coefficient standard errors as functions of the residual standard deviation and inverse design matrix

**Statement.**
When the classical covariance matrix estimator (4.35) is used the standard error takes the simple form

$$
    s\left(\widehat{\beta} _ {j}\right)=s \sqrt{\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}} . \qquad (4.42)
$$

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} . \qquad (4.35)
$$

**Proof.**
When $\beta$ is a vector with estimator $\widehat{\beta}$ and covariance matrix estimator $\widehat{𝑽} _ {\widehat{\beta}}$, standard errors for individual elements are the square roots of the diagonal elements of $\widehat{𝑽} _ {\widehat{\beta}}$. That is,

$$
    s\left(\widehat{\beta} _ {j}\right)=\sqrt{\widehat{𝑽} _ {\widehat{\beta} _ {j}}}=\sqrt{\left[\widehat{𝑽} _ {\widehat{\beta}}\right] _ {j j}} .
$$

**Note (addendum).** Mathematical completion: Requires $n \gt k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$: then $s^{2} \ge 0$ has $s := \sqrt{s^{2}} \ge 0$ and $(𝑿'𝑿)^{-1} \gt 𝟎$ has strictly positive diagonal entries $[(𝑿'𝑿)^{-1}] _ {jj} = 𝒆 _ {j}'(𝑿'𝑿)^{-1}𝒆 _ {j} \gt 0$ (`Theorem A.4` item 2), so $\sqrt{s^{2}[(𝑿'𝑿)^{-1}] _ {jj}} = s\sqrt{[(𝑿'𝑿)^{-1}] _ {jj}}$ (since $\sqrt{s^{2}} = \vert s\vert = s \ge 0$). Moreover, when $𝑿$ contains an intercept ($k \ge 2$) and regressor $j$ is non-constant, partitioning $𝑿$ via `Theorem 3.4` and `Result (A.6 partitioned matrix inverse)` (Horn and Johnson (2012, Section 0.8.5)) expresses $[(𝑿'𝑿)^{-1}] _ {jj} = \bigl[\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2}(1 - R _ {j}^{2})\bigr]^{-1}$, where $R _ {j}^{2} \in [0, 1)$ is the $R^{2}$ from regressing regressor $j$ on the remaining $k - 1$ regressors, giving $s(\widehat{\beta} _ {j}) = \frac{s}{\sqrt{\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2}}(1 - R _ {j}^{2})^{1/2}}$.

**Note.** Section 4.15 applies the diagonal-entry rule immediately before (4.42). Section 4.15 Standard Errors. Source passage: Ch_04/Ch_04.md, lines 981-985; proof lines 975-979; manuscript p. 116.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2166-L2188)

---

### Definition (4.16 sparse dummy variables)

**Depends on:** none

**Statement.**
The heteroskedasticity-robust covariance matrix estimators can be quite imprecise in some contexts. One is in the presence of **sparse dummy variables** – when a dummy variable only takes the value 1 or 0 for very few observations. In these contexts one component of the covariance matrix is estimated on just those few observations and will be imprecise. This is effectively hidden from the user.

To see the problem, let $D$ be a dummy variable (takes on the values 1 and 0 ) and consider the dummy variable regression

$$
    Y=\beta _ {1} D+\beta _ {2}+e . \qquad (4.45)
$$

The number of observations for which $D _ {i}=1$ is $n _ {1}=\sum _ {i=1}^{n} D _ {i}$. The number of observations for which $D _ {i}=0$ is $n _ {2}=n-n _ {1}$. We say the design is **sparse** if $n _ {1}$ or $n _ {2}$ is small.

**Note (addendum).** Mathematical completion: In the two-regressor dummy model (4.45) with $X _ {i} = (D _ {i}, 1)' \in \lbrace0, 1\rbrace \times \lbrace1\rbrace$, $n _ {1} = \sum _ {i=1}^{n}D _ {i}$, and $n _ {2} = n - n _ {1}$, $𝑿'𝑿 = \bigl[\substack{n _ {1}\cr n _ {1}}\mkern4mu \substack{n _ {1}\cr n}\bigr]$ has determinant $n _ {1}n - n _ {1}^{2} = n _ {1}n _ {2}$, so $\mathop{\mathrm{rank}}\nolimits(𝑿) = 2 \iff 1 \le n _ {1} \le n - 1$ ($n _ {1} \ge 1$ and $n _ {2} \ge 1$). For $1 \le n _ {1} \le n - 1$, leverages equal $h _ {i i} = n _ {1}^{-1}$ when $D _ {i} = 1$ and $h _ {i i} = n _ {2}^{-1}$ when $D _ {i} = 0$, so $\bar{h} = \max(n _ {1}^{-1}, n _ {2}^{-1}) \lt 1 \iff \min(n _ {1}, n _ {2}) \ge 2$, and under conditional group variances $\sigma _ {1}^{2}, \sigma _ {0}^{2}$, $V _ {\widehat{\beta} _ {1}} = \frac{\sigma _ {1}^{2}}{n _ {1}} + \frac{\sigma _ {0}^{2}}{n _ {2}}$ has effective sample size $\min(n _ {1}, n _ {2})$ rather than $n$.

**Note.** Section 4.16 Estimation with Sparse Dummy Variables. Source passage: Ch_04/Ch_04.md, lines 1053-1061; manuscript p. 117-118.

---

### Definition (4.18 regression R-squared)

**Depends on:** none

**Statement.**
As we described in the previous chapter a commonly reported measure of regression fit is the regression $R^{2}$ defined as

$$
    R^{2}=1-\frac{\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}}{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}}=1-\frac{\widehat{\sigma}^{2}}{\widehat{\sigma} _ {Y}^{2}} .
$$

where $\widehat{\sigma} _ {Y}^{2}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2} . R^{2}$ is an estimator of the population parameter

$$
    \rho^{2}=\frac{\mathop{\mathrm{var}}\nolimits\left[X^{\prime} \beta\right]}{\mathop{\mathrm{var}}\nolimits[Y]}=1-\frac{\sigma^{2}}{\sigma _ {Y}^{2}} .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $R^{2}$ requires $n \ge 2$ and non-constant outcomes $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$, while well-posedness of $\rho^{2} = 1 - \sigma^{2}/\sigma _ {Y}^{2}$ requires $0 \lt \sigma _ {Y}^{2} = \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$. Two structural caveats apply: (1) $R^{2} \in [0, 1]$ holds when $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ (an intercept is included; `Theorem 3.3` / Section 3.14), whereas in regressions without an intercept $\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$ can exceed $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$, yielding $R^{2} \lt 0$; and (2) the identity $\frac{\mathop{\mathrm{var}}\nolimits[X'\beta]}{\mathop{\mathrm{var}}\nolimits[Y]} = 1 - \frac{\sigma^{2}}{\sigma _ {Y}^{2}}$ requires $\mathop{\mathrm{cov}}\nolimits(X'\beta, e) = 0$ and $\mathop{\mathrm{var}}\nolimits[e] = \sigma^{2}$ (automatic under `Assumption 4.2` since $𝔼[e] = 0$ and $𝔼[X e] = 𝟎$, or in any population linear projection containing an intercept).

**Note.** Section 4.18 Measures of Fit. Source passage: Ch_04/Ch_04.md, lines 1217-1227; manuscript p. 121.

---

### Definition (4.18 adjusted R-squared)

**Depends on:** Definition (4.18 regression R-squared)

**Statement.**
However, $\widehat{\sigma}^{2}$ and $\widehat{\sigma} _ {Y}^{2}$ are biased. Theil (1961) proposed replacing these by the unbiased versions $s^{2}$ and $\widetilde{\sigma} _ {Y}^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}$ yielding what is known as **R-bar-squared** or **adjusted R-squared**:

$$
    \bar{R}^{2}=1-\frac{s^{2}}{\widetilde{\sigma} _ {Y}^{2}}=1-\frac{(n-1)^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}}{(n-k)^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}} .
$$

**Note (printed slip).** The last expression in the display for R-bar-squared prints (n − 1)⁻¹ multiplying the sum of squared residuals in the numerator and (n − k)⁻¹ multiplying Σ (Y_i − Ȳ)² in the denominator. Since s² = (n − k)⁻¹ Σ ê_i² by (4.31) and the unbiased variance of Y uses (n − 1)⁻¹, the two factors are interchanged: read (n − k)⁻¹ in the numerator and (n − 1)⁻¹ in the denominator.

**Note (addendum).** Mathematical completion: Correcting the transposed degree-of-freedom factors noted in the printed slip gives $\bar{R}^{2} = 1 - \frac{s^{2}}{\widetilde{\sigma} _ {Y}^{2}} = 1 - \frac{(n - k)^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}}{(n - 1)^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}} = 1 - \frac{n - 1}{n - k}(1 - R^{2})$, which requires $n \gt k \ge 1$, $n \ge 2$, and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$. Note that even under `Assumption 4.1`, `Assumption 4.2`, and `Assumption 4.3` where $𝔼[s^{2}] = \sigma^{2}$ and $𝔼[\widetilde{\sigma} _ {Y}^{2}] = \sigma _ {Y}^{2}$, $\bar{R}^{2}$ is **not** an unbiased estimator of $\rho^{2} = 1 - \sigma^{2}/\sigma _ {Y}^{2}$ because expectation does not commute with the nonlinear ratio $s^{2}/\widetilde{\sigma} _ {Y}^{2}$; moreover, $\bar{R}^{2} \lt 0$ occurs even with an intercept whenever $R^{2} \lt \frac{k - 1}{n - 1}$.

**Note.** Section 4.18 Measures of Fit. Source passage: Ch_04/Ch_04.md, lines 1229-1233; manuscript p. 121.

**Note (references).** (1) Theil, Henri (1961): *Economic Forecasts and Policy*, North Holland. · [ISBN 978-0-7204-3128-5](https://books.google.com/books?id=7XgnAQAAMAAJ) (1965 printing of the second edition)

---

### Definition (4.18 leave-one-out cross validation)

**Depends on:** Definition (4.18 regression R-squared)

**Statement.**
While $\bar{R}^{2}$ is an improvement on $R^{2}$ a much better improvement is

$$
    \widetilde{R}^{2}=1-\frac{\sum _ {i=1}^{n} \tilde{e} _ {i}^{2}}{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}}=1-\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma} _ {Y}^{2}}
$$

where $\widetilde{e} _ {i}$ are the prediction errors (3.44) and $\widetilde{\sigma}^{2}$ is the MSPE from (3.46). As described in Section (4.12) $\widetilde{\sigma}^{2}$ is a good estimator of the out-of-sample mean-squared forecast error so $\widetilde{R}^{2}$ is a good estimator of the percentage of the forecast variance which is explained by the regression forecast. In this sense $\widetilde{R}^{2}$ is a good measure of fit.

In the statistical literature the MSPE $\widetilde{\sigma}^{2}$ is known as the **leave-one-out cross validation** criterion and is popular for model comparison and selection, especially in high-dimensional and nonparametric contexts. It is equivalent to use $\widetilde{R}^{2}$ or $\widetilde{\sigma}^{2}$ to compare and select models. Models with high $\widetilde{R}^{2}$ (or low $\widetilde{\sigma}^{2}$ ) are better models in terms of expected out of sample squared error. In contrast, $R^{2}$ cannot be used for model selection as it necessarily increases when regressors are added to a regression model. $\bar{R}^{2}$ is also an inappropriate choice for model selection (it tends to select models with too many parameters) though a justification of this assertion requires a study of the theory of model selection. Unfortunately, $\bar{R}^{2}$ is routinely used by some economists, possibly as a hold-over from previous generations.

**Referenced equations:**

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} . \qquad (3.46)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{\sigma}^{2}$ and $\widetilde{R}^{2}$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$, and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$. Note that $\widetilde{R}^{2} = 1 - \frac{\widetilde{\sigma}^{2}}{\widehat{\sigma} _ {Y}^{2}}$ benchmarks the LOO MSPE $\widetilde{\sigma}^{2}$ against the *in-sample* plug-in variance $\widehat{\sigma} _ {Y}^{2} = n^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$ rather than the constant-only model's own LOO MSPE $(\frac{n}{n-1})^{2}\widehat{\sigma} _ {Y}^{2}$ (for the constant-only model $X _ {i} \equiv 1$, $h _ {i i} = 1/n$ gives $\widetilde{e} _ {i} = \frac{n}{n-1}(Y _ {i} - \bar{Y})$ and $\widetilde{R} _ {\mathrm{const}}^{2} = 1 - (\frac{n}{n-1})^{2} \lt 0$). As a model-selection criterion, minimizing $\widetilde{\sigma}^{2}$ is asymptotically equivalent to Akaike's AIC under homoskedasticity (Stone (1977)), which is minimax rate-optimal for prediction risk but inconsistent for selecting a fixed-dimensional true parsimonious model (Shao (1993)).

**Note.** The reference to (4.12) in this passage names Section 4.12. Section 4.18 Measures of Fit. Source passage: Ch_04/Ch_04.md, lines 1235-1241, 1247-1247; manuscript p. 121.

**Note (references).** (1) Shao, Jun (1993): “Linear model selection by cross-validation,” *Journal of the American Statistical Association*, 88, 486-494. · [DOI 10.1080/01621459.1993.10476299](https://doi.org/10.1080/01621459.1993.10476299) (2) Stone, Mervyn (1977): “An asymptotic equivalence of choice of model by cross-validation and Akaike's criterion,” *Journal of the Royal Statistical Society Series B*, 39, 44-47. · [DOI 10.1111/j.2517-6161.1977.tb01603.x](https://doi.org/10.1111/j.2517-6161.1977.tb01603.x)

---

### Result (4.18 R-squared and additional regressors)

**Depends on:** Definition (4.18 regression R-squared), Definition (4.18 adjusted R-squared), Definition (4.18 leave-one-out cross validation)

**Regime.** Deterministic comparison of least-squares fits to the same response sample as regressors are added.

**Delivers.** Ordinary R-squared is nondecreasing in nested models. Adjusted and prediction-based R-squared can fall.

**Statement.**
One problem with $R^{2}$ which is partially corrected by $\bar{R}^{2}$ and fully corrected by $\widetilde{R}^{2}$ is that $R^{2}$ necessarily increases when regressors are added to a regression model.

In contrast, $\bar{R}^{2}$ and $\widetilde{R}^{2}$ are non-monotonic in the number of regressors. $\widetilde{R}^{2}$ can even be negative, which occurs when an estimated model predicts worse than a constant-only model.

**Proof.**
This occurs because $R^{2}$ is a negative function of the sum of squared residuals which cannot increase when a regressor is added.

**Note (addendum).** Mathematical completion (rigorous nested-subspace proof and explicit non-monotonicity criteria): Assume $n \gt k = k _ {1} + k _ {2}$ ($k _ {1}, k _ {2} \ge 1$) and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$ for nested designs $𝑿 _ {1} \in ℝ^{n \times k _ {1}}$ and $𝑿 = [𝑿 _ {1}\mkern5mu 𝑿 _ {2}] \in ℝ^{n \times k}$. (1) *Weak monotonicity of* $R^{2}$: Because $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \subseteq \mathop{\mathrm{col}}\nolimits(𝑿)$, minimizing $\Vert 𝒀 - 𝒗\Vert^{2}$ over the larger subspace $\mathop{\mathrm{col}}\nolimits(𝑿)$ cannot yield a larger minimum: explicitly, when $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, `Theorem 3.5` (FWL) gives $\widehat{𝒆} _ {1} = 𝑴 _ {1}𝒀 = 𝑴 _ {1}𝑿 _ {2}\widehat{\beta} _ {2} + \widehat{𝒆}$ with $\widehat{𝒆}'𝑴 _ {1}𝑿 _ {2} = \widehat{𝒆}'𝑿 _ {2} = 𝟎$, so $\mathrm{SSE}(𝑿 _ {1}) - \mathrm{SSE}(𝑿) = \widehat{\beta} _ {2}'(𝑿 _ {2}'𝑴 _ {1}𝑿 _ {2})\widehat{\beta} _ {2} \ge 0$, whence $R^{2}(𝑿) \ge R^{2}(𝑿 _ {1})$ (note "necessarily increases" means **weakly** increases: $R^{2}(𝑿) = R^{2}(𝑿 _ {1})$ holds iff $𝑿 _ {2}'𝑴 _ {1}𝒀 = 𝟎$, as in `Exercise 3.16`). (2) *Exact condition for* $\bar{R}^{2}$ *to fall*: When $k _ {2} = 1$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k _ {1} + 1$) and $T _ {2} := \widehat{\beta} _ {2}/s(\widehat{\beta} _ {2})$ is the homoskedastic $t$-ratio on the added regressor, $\mathrm{SSE}(𝑿 _ {1}) - \mathrm{SSE}(𝑿) = s^{2}(𝑿)T _ {2}^{2}$ gives $s^{2}(𝑿 _ {1}) = \frac{n - k + T _ {2}^{2}}{n - k + 1}s^{2}(𝑿)$, so $s^{2}(𝑿) \gt s^{2}(𝑿 _ {1})$—and hence $\bar{R}^{2}(𝑿) \lt \bar{R}^{2}(𝑿 _ {1})$—**if and only if** $\vert T _ {2}\vert \lt 1$! (3) *Explicit decrease and negativity of* $\widetilde{R}^{2}$: Take $n = 4$, $𝒀 = (1, -1, 0, 0)'$ ($\bar{Y} = 0$, $\sum(Y _ {i} - \bar{Y})^{2} = 2$), $𝑿 _ {1} = 𝟏 _ {4}$, and $𝑿 _ {2} = (1, 1, -1, -1)'$: then $\widehat{\beta} _ {2} = 0$ leaves $\widehat{𝒆} = (1, -1, 0, 0)'$ unchanged while leverages rise from $h _ {i i}^{(1)} = 1/4$ to $h _ {i i} = 1/2$, increasing $\sum _ {i=1}^{4}\widetilde{e} _ {i}^{2}$ from $(4/3)^{2}(2) = 32/9$ to $2^{2}(2) = 8$ and dropping $\widetilde{R}^{2}$ from ${1} - 16/9 = -7/9$ to $1 - 8/2 = -3 \lt 0$.

**Note.** The intervening sentence explains the monotonicity of ordinary R-squared using the residual sum of squares. The passage then states the contrast with the modified measures. Section 4.18 Measures of Fit. Source passage: Ch_04/Ch_04.md, lines 1243-1243, 1245-1245; proof lines 1244-1244; manuscript p. 121.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2204-L2592)

---

### Definition (4.20 strict multicollinearity)

**Depends on:** none

**Statement.**
As discussed in Section 3.24, if $𝑿^{\prime} 𝑿$ is singular then $\left(𝑿^{\prime} 𝑿\right)^{-1}$ and $\widehat{\beta}$ are not defined. This situation is called **strict multicollinearity** as the columns of $𝑿$ are linearly dependent, i.e., there is some ${\alpha \neq 0}$ such that $𝑿 \alpha=0$. Most commonly this arises when sets of regressors are included which are identically related. In Section 3.24 we discussed possible causes of strict multicollinearity and discussed the related problem of ill-conditioning which can cause numerical inaccuracies in severe cases.

**Note (addendum).** Mathematical completion: For $𝑿 \in ℝ^{n \times k}$, $\ker(𝑿'𝑿) = \ker(𝑿)$ (`Definition (A.6 matrix rank nonsingularity and inverse)`), so $𝑿'𝑿$ is singular if and only if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ (which holds automatically whenever $n \lt k$). When $\mathop{\mathrm{rank}}\nolimits(𝑿) = r \lt k$, the normal equations $𝑿'𝑿b = 𝑿'𝒀$ remain consistent (`Theorem 3.2` requires full column rank only for uniqueness) and the set of least squares minimizers is the $(k - r)$-dimensional affine subspace $𝑿^{+}𝒀 + \ker(𝑿)$; linear contrasts $c'\beta$ with $c \in \mathop{\mathrm{row}}\nolimits(𝑿) = \ker(𝑿)^{\perp}$ remain uniquely estimable via $c'𝑿^{+}𝒀$ ($\widehat{𝒀} = 𝑿𝑿^{+}𝒀$ is unique), whereas coordinates $\beta _ {j}$ with $𝒆 _ {j} \notin \mathop{\mathrm{row}}\nolimits(𝑿)$ are non-identified (Zyskind (1967, Section 1)).

**Note.** Section 4.20 Multicollinearity. Source passage: Ch_04/Ch_04.md, lines 1293-1293; manuscript p. 123.

**Note (references).** (1) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

---

### Definition (4.20 near multicollinearity)

**Depends on:** Definition (4.20 strict multicollinearity)

**Statement.**
A related common situation is **near multicollinearity** which is often called "multicollinearity" for brevity. This is the situation when the regressors are highly correlated. An implication of near multicollinearity is that individual coefficient estimates will be imprecise. This is not necessarily a problem for econometric analysis if the reported standard errors are accurate. However, robust standard errors can be sensitive to large leverage values which can occur under near multicollinearity. This leads to the undesirable situation where the coefficient estimates are imprecise yet the standard errors are misleadingly small.

**Note (addendum).** Mathematical completion ($\text{general-}k$ Schur-complement Variance Inflation Factor derivation): Let $𝑿 \in ℝ^{n \times k}$ ($n \gt k \ge 2$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$) include an intercept and partition $𝑿$ up to column permutation as $[𝒙 _ {j}\mkern5mu 𝑿 _ {(-j)}]$, where $𝒙 _ {j} \in ℝ^{n}$ is the $j$-th non-constant regressor and $𝑿 _ {(-j)} \in ℝ^{n \times (k-1)}$ contains the remaining $k - 1$ regressors (including $𝟏 _ {n}$, so $𝑴 _ {(-j)}𝟏 _ {n} = 𝟎$ for $𝑴 _ {(-j)} := 𝑰 _ {n} - 𝑿 _ {(-j)}(𝑿 _ {(-j)}'𝑿 _ {(-j)})^{-1}𝑿 _ {(-j)}'$). By the Schur-complement partitioned inverse formula (`Result (A.6 partitioned matrix inverse)`, `Theorem 3.4`; Horn and Johnson (2012, Section 0.7.3 and Section 0.8.5)), $[(𝑿'𝑿)^{-1}] _ {jj} = (𝒙 _ {j}'𝑴 _ {(-j)}𝒙 _ {j})^{-1} = \frac{1}{\mathrm{SST} _ {j}(1 - R _ {j}^{2})} = \frac{\mathrm{VIF} _ {j}}{\mathrm{SST} _ {j}}$, where $\mathrm{SST} _ {j} := \sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2} \gt 0$, $R _ {j}^{2} := 1 - \frac{𝒙 _ {j}'𝑴 _ {(-j)}𝒙 _ {j}}{\mathrm{SST} _ {j}} \in [0, 1)$ is the auxiliary $R^{2}$ from regressing $𝒙 _ {j}$ on $𝑿 _ {(-j)}$, and $\mathrm{VIF} _ {j} := (1 - R _ {j}^{2})^{-1} \ge 1$ is the **Variance Inflation Factor**. Under homoskedasticity (`Theorem 4.2`), $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {j} \mid 𝑿] = \frac{\sigma^{2}}{\mathrm{SST} _ {j}}\thinspace\mathrm{VIF} _ {j} \to +\infty$ as $R _ {j}^{2} \uparrow 1$ (equivalently as $\sigma _ {\min}(𝑿) \downarrow 0$); furthermore, decomposing leverage via FWL as $h _ {ii} = h _ {ii,(-j)} + \frac{(𝑴 _ {(-j)}𝒙 _ {j}) _ {i}^{2}}{\Vert 𝑴 _ {(-j)}𝒙 _ {j}\Vert^{2}}$ shows that if the tiny residual vector $𝑴 _ {(-j)}𝒙 _ {j}$ under near-collinearity is concentrated on a few observations, those observations attain $h _ {ii} \approx 1$, causing severe downward bias in $\mathrm{HC0}$ and $\mathrm{HC1}$ (`Section 4.16`).

**Note.** Section 4.20 Multicollinearity. Source passage: Ch_04/Ch_04.md, lines 1295-1295; manuscript p. 123.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (4.21 cluster indexing and notation)

**Depends on:** none

**Statement.**
A difficulty with applying the classical regression framework is that student achievement is likely correlated within a given school. Student achievement may be affected by local demographics, individual teachers, and classmates, all of which imply dependence. These concerns, however, do not suggest that achievement will be correlated across schools, so it seems reasonable to model achievement across schools as mutually independent. We call such dependence **clustered**.

In clustering contexts it is convenient to double index the observations as $\left(Y _ {i g}, X _ {i g}\right)$ where $g=1, \ldots, G$ indexes the cluster and $i=1, \ldots, n _ {g}$ indexes the individual within the $g^{t h}$ cluster. The number of observations per cluster $n _ {g}$ may vary across clusters. The number of clusters is $G$. The total number of observations is $n=\sum _ {g=1}^{G} n _ {g}$. In the Kenyan schooling example the number of clusters (schools) in the estimation sample is $G=121$, the number of students per school varies from 19 to 62, and the total number of observations is $n=5795$.

While it is typical to write the observations using the double index notation $\left(Y _ {i g}, X _ {i g}\right)$ it is also useful to use cluster-level notation. Let $𝒀 _ {g}=\left(Y _ {1 g}, \ldots, Y _ {n _ {g} g}\right)^{\prime}$ and $𝑿 _ {g}=\left(X _ {1 g}, \ldots, X _ {n _ {g} g}\right)^{\prime}$ denote the $n _ {g} \times 1$ vector of dependent variables and $n _ {g} \times k$ matrix of regressors for the $g^{t h}$ cluster. A linear regression model can be written by individual as

$$
    Y _ {i g}=X _ {i g}^{\prime} \beta+e _ {i g}
$$

and using cluster notation as

$$
    𝒀 _ {g}=𝑿 _ {g} \beta+𝒆 _ {g} \qquad (4.48)
$$

where $𝒆 _ {g}=\left(e _ {1 g}, \ldots, e _ {n _ {g} g}\right)^{\prime}$ is a $n _ {g} \times 1$ error vector. We can also stack the observations into full sample matrices and write the model as

$$
    𝒀=𝑿 \beta+𝒆 .
$$

**Note (addendum).** Mathematical completion: Formally, $G \ge 1$ is the number of clusters and $n _ {1}, \dots, n _ {G} \ge 1$ are positive integer cluster sizes summing to $n = \sum _ {g=1}^{G} n _ {g}$; stacking $𝒀 _ {g} \in ℝ^{n _ {g}}$, $𝑿 _ {g} \in ℝ^{n _ {g} \times k}$, and $𝒆 _ {g} \in ℝ^{n _ {g}}$ blockwise defines $𝒀 = (𝒀 _ {1}', \dots, 𝒀 _ {G}')' \in ℝ^{n}$, $𝑿 = (𝑿 _ {1}', \dots, 𝑿 _ {G}')' \in ℝ^{n \times k}$, and $𝒆 = (𝒆 _ {1}', \dots, 𝒆 _ {G}')' \in ℝ^{n}$ (`Definition (A.1 partitioned matrix)`).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1366-1386; manuscript p. 125.

---

[Previous part](part_04.md) · [Next part](part_06.md)
