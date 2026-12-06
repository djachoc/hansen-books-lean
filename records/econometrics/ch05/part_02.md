[Econometrics: records](../README.md) / [`ch05`](../ch05.md) / part 2 of 3

### Result (5.6 conditional distribution of an OLS coefficient)

**Depends on:** Theorem 5.2, Theorem 5.4

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Exact conditional marginal normal law for an individual coefficient.

**Statement.**
Letting $\beta _ {j}$ and $\widehat{\beta} _ {j}$ denote the $j^{t h}$ elements of $\beta$ and $\widehat{\beta}$, we have

$$
    \widehat{\beta} _ {j} \mid 𝑿 \sim \mathrm{N}\left(\beta _ {j}, \sigma^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}\right) . \qquad (5.7)
$$

**Proof.**
Theorems 5.2 and 5.4 imply that any affine function of the OLS estimator is also normally distributed including individual components.

**Note (addendum).** Mathematical completion: Under the hypotheses of `Theorem 5.4` ($ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $j \in \lbrace1, \dots, k\rbrace$), let $𝒔 _ {j} \in ℝ^{k}$ denote the $j$-th standard basis vector; applying `Theorem 5.2` (`hansen_2022_probabilitystatistics :: Theorem 5.15`) conditional on $𝑿$ with $1 \times k$ linear map $𝑩 = 𝒔 _ {j}'$ and $a = 0$ gives $\widehat{\beta} _ {j} = 𝒔 _ {j}'\widehat{\beta} \mid 𝑿 \sim \mathrm{N}(𝒔 _ {j}'\beta, \sigma^{2}𝒔 _ {j}'(𝑿'𝑿)^{-1}𝒔 _ {j}) = \mathrm{N}(\beta _ {j}, \sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj})$, where $[(𝑿'𝑿)^{-1}] _ {jj} \gt 0$ on $\lbrace 𝑿'𝑿 \gt 0\rbrace$ whenever $\sigma^{2} \gt 0$.

**Note.** The preceding sentence applies the affine transformation rule to the vector law. Section 5.6 Distribution of OLS Coefficient Vector. Source passage: Ch_05/Ch_05.md, lines 307-311; proof lines 306-306; manuscript p. 145.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L894-L917). Also: [`result_5_6_conditional_distribution_ols_coefficient_condDistrib`](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L919-L948)

---

### Theorem 5.5

**Depends on:** Definition (5.3 multivariate normal distribution)

**Regime.** Jointly normal outcome and regressors in the joint normal regression model.

**Delivers.** Unconditional OLS moment threshold in terms of sample size and regressor dimension.

**Statement.**
**Theorem 5.5** Kinal (1980) If $(Y, X)$ are jointly normal, then for any $r, 𝔼\Vert\widehat{\beta}\Vert^{r}\lt$ $\infty$ if and only if $r\lt n-k+1$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 5.5, Kinal 1980): Assume i.i.d. observations with $n \ge k \ge 1$, real moment order $r \ge 0$ (if negative exponents $r \lt 0$ are considered when $\sigma^{2} \gt 0$, integrability near $0 \in ℝ^{k}$ also requires $r \gt -k$; e.g. at $k = 1, r = -1, \beta = 0$, $𝔼\vert\widehat{\beta}\vert^{-1} = +\infty$), nondegenerate normal regressors (either $X _ {i} = (1, X _ {2i}')' \in ℝ^{k}$ with $(Y _ {i}, X _ {2i}')'$ jointly normal and $\Sigma _ {22} = \mathop{\mathrm{var}}\nolimits[X _ {2i}] \gt 0$ for $k \ge 2$, or $X _ {i} \in ℝ^{k}$ without constant intercept with $(Y _ {i}, X _ {i}')'$ jointly normal and $\Sigma _ {XX} \gt 0$) so $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ for $n \ge k$ (the non-constant columns of $𝑿$ have a joint Lebesgue density and $\det(𝑿'𝑿)$ is a polynomial in them that is not identically zero, so its zero set is Lebesgue-null; Gupta and Nagar (1999, Theorem 3.2.1) is the mean-zero case without intercept), and $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[e _ {i}] \gt 0$ (if $\sigma^{2} = 0$, $\widehat{\beta} = \beta$ a.s. has finite moments of all orders $r \ge 0$). For $r = 0$, $𝔼\Vert\widehat{\beta}\Vert^{0} = 1 \lt \infty$ and $0 \lt n - k + 1$ holds since $n \ge k$. Fix $r \gt 0$. By `Result (Loève's cr Inequality B.5)` (for $0 \lt r \le 1$), `Result (Minkowski's Inequality B.34)` (for $r \ge 1$) and norm equivalence on $ℝ^{k}$ ($\max _ {1 \le j \le k}\vert v _ {j}\vert \le \Vert v\Vert \le \sqrt{k}\max _ {1 \le j \le k}\vert v _ {j}\vert$), $𝔼\Vert\widehat{\beta}\Vert^{r} \lt \infty \iff 𝔼\Vert\widehat{\beta} - \beta\Vert^{r} \lt \infty \iff \max _ {1 \le j \le k}𝔼\vert\widehat{\beta} _ {j} - \beta _ {j}\vert^{r} \lt \infty$. Conditional on $𝑿$, `Result (5.6 conditional distribution of an OLS coefficient)` and item 4 of `Theorem 5.1` give $𝔼[\vert\widehat{\beta} _ {j} - \beta _ {j}\vert^{r} \mid 𝑿] = \sigma^{r}𝔼\vert Z\vert^{r}\thinspace V _ {jj}^{r/2}$ where $V _ {jj} := [(𝑿'𝑿)^{-1}] _ {jj} \gt 0$ and $\sigma^{r}𝔼\vert Z\vert^{r} \in (0, \infty)$, so Tonelli's theorem yields $𝔼\vert\widehat{\beta} _ {j} - \beta _ {j}\vert^{r} \lt \infty \iff 𝔼[V _ {jj}^{r/2}] \lt \infty$. In the intercept model $X _ {i} = (1, X _ {2i}')'$ ($k \ge 2$), `Theorem 3.5` and `Result (A.6 partitioned matrix inverse)` express the slope variances ($j = 2, \dots, k$, $\ell = j - 1$) as $V _ {jj} = [𝑺 _ {22}^{-1}] _ {\ell\ell}$ and the intercept variance as $V _ {11} = n^{-1} + \bar{X} _ {2}'𝑺 _ {22}^{-1}\bar{X} _ {2}$, where $𝑺 _ {22} = \sum _ {i=1}^{n}(X _ {2i} - \bar{X} _ {2})(X _ {2i} - \bar{X} _ {2})' \sim W _ {k-1}(n - 1, \Sigma _ {22})$ and $\bar{X} _ {2} \sim \mathrm{N} _ {k-1}(\mu _ {2}, n^{-1}\Sigma _ {22})$ are independent by Gupta and Nagar (1999, Theorem 3.3.6). By Gupta and Nagar (1999, Corollary 3.3.13.1), $Q _ {j} := [\Sigma _ {22}^{-1}] _ {\ell\ell}/[𝑺 _ {22}^{-1}] _ {\ell\ell} \sim \chi _ {(n-1)-(k-1)+1}^{2} = \chi _ {n-k+1}^{2}$, while by Gupta and Nagar (1999, Theorem 3.3.14), $Q _ {1} := (\bar{X} _ {2}'\Sigma _ {22}^{-1}\bar{X} _ {2})/(\bar{X} _ {2}'𝑺 _ {22}^{-1}\bar{X} _ {2}) \sim \chi _ {n-k+1}^{2}$ is independent of $\bar{X} _ {2}$ (whose Gaussian polynomial moments $𝔼[(\bar{X} _ {2}'\Sigma _ {22}^{-1}\bar{X} _ {2})^{r/2}] \in (0, \infty)$ are finite for all $r \gt 0$). (Without an intercept, if $\mu _ {X} = 𝟎$ then $𝑿'𝑿 \sim W _ {k}(n, \Sigma _ {XX})$ directly gives $[\Sigma _ {XX}^{-1}] _ {jj}/V _ {jj} \sim \chi _ {n-k+1}^{2}$ by Gupta and Nagar (1999, Corollary 3.3.13.1); for general $\mu _ {X} \in ℝ^{k}$, conditioning column $𝒙 _ {(j)}$ on the remaining $k - 1$ columns $𝑿 _ {(-j)}$ via $V _ {j j}^{-1} = 𝒙 _ {(j)}'𝑴 _ {(-j)}𝒙 _ {(j)}$ with $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {(-j)}) = n - k + 1$ gives $V _ {jj}^{-1}/\omega _ {j}^{2} \mid 𝑿 _ {(-j)} \sim \chi _ {n-k+1}^{2}(\lambda _ {j})$, a Poisson mixture of $\chi _ {n-k+1+2m}^{2}$ laws with positive $m = 0$ weight $𝔼[e^{-\lambda _ {j}/2}] \gt 0$.) Finally, for $Q \sim \chi _ {\nu}^{2}$ with $\nu = n - k + 1 \ge 1$, $𝔼[Q^{-r/2}] = \frac{1}{2^{\nu/2}\Gamma(\nu/2)}\int _ {0}^{\infty} q^{(\nu - r)/2 - 1} e^{-q/2}\thinspace dq \lt \infty$ if and only if $(\nu - r)/2 \gt 0$, i.e. $r \lt n - k + 1$ (Kinal (1980, Theorem 1)).

**Note.** Attributed to Kinal (1980). Section 4.7 states the counterpart as Theorem 4.3. Here n denotes sample size and k denotes regressor dimension. Section 5.6 Distribution of OLS Coefficient Vector. Source passage: Ch_05/Ch_05.md, lines 315-315; manuscript p. 145.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Kinal, Terrence W. (1980): “The existence of moments of k-class estimators,” *Econometrica*, 48, 241-249. · [DOI 10.2307/1912027](https://doi.org/10.2307/1912027)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L3040-L4050)

---

### Theorem 5.6

**Depends on:** Definition (5.5 normal regression model), Theorem 5.2, Theorem 5.3

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Conditional normal law of OLS residuals and conditional independence from the coefficient estimator.

**Statement.**
**Theorem 5.6** In the normal regression model, $\widehat{𝒆} \mid 𝑿 \sim \mathrm{N}\left(0, \sigma^{2} 𝑴\right)$ and is independent of $\widehat{\beta}$.

**Referenced equations:**

$$
    \widehat{𝒆}=𝑴 𝒀=𝑴(𝑿 \beta+𝒆)=𝑴 𝒆 \qquad (3.24)
$$

$$
    𝑴 𝑿=\left(𝑰 _ {n}-𝑷\right) 𝑿=𝑿-𝑷 𝑿=𝑿-𝑿=0 . \qquad (3.21)
$$

**Proof.**
Consider the OLS residual vector. Recall from (3.24) that $\widehat{𝒆}=𝑴 𝒆$ where $𝑴=𝑰 _ {n}-𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$. This shows that $\widehat{𝒆}$ is linear in $𝒆$. So conditional on $𝑿$

$$
    \widehat{𝒆}=𝑴 𝒆 \mid 𝑿 \sim \mathrm{N}\left(0, \sigma^{2} 𝑴 𝑴\right)=\mathrm{N}\left(0, \sigma^{2} 𝑴\right)
$$

the final equality because $𝑴$ is idempotent (see Section 3.12). This shows that the residual vector has an exact normal distribution.

Furthermore, it is useful to find the joint distribution of $\widehat{\beta}$ and $\widehat{𝒆}$. This is easiest done by writing the two as a stacked linear function of the error $𝒆$. Indeed,

$$
    \binom{\widehat{\beta}-\beta}{\widehat{𝒆}}=\binom{\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆}{𝑴 𝒆}=\binom{\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}}{𝑴} 𝒆
$$

which is a linear function of $𝒆$. The vector has a joint normal distribution with covariance matrix

$$
    \left(\begin{array}{cc}
    \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} & 0 \cr
    0 & \sigma^{2} 𝑴
    \end{array}\right) .
$$

The off-diagonal block is zero because $𝑿^{\prime} 𝑴=0$ from (3.21). Since this is zero it follows that $\widehat{\beta}$ and $\widehat{𝒆}$ are statistically independent (Theorem 5.3.2).

**Note (addendum).** The independence asserted is conditional on $𝑿$: the derivation shows that, given $𝑿$, $\widehat{\beta}$ and $\widehat{𝒆}$ are jointly normal with zero covariance. With random regressors the two need not be independent unconditionally; Exercises 5.6 and 5.7 state the corresponding claims as “conditional on $𝑿$”.

**Note (addendum).** Mathematical completion: Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \ge k \ge 1$, $\sigma^{2} \ge 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$. Two points are essential for Lean 4 formalization: (1) *Singular normal law and characteristic-function independence*: Whenever $k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑴) = n - k \lt n$ (`Result (3.12 annihilator properties and trace)`), so $\sigma^{2}𝑴$ is **singular** ($\det(\sigma^{2}𝑴) = 0$) and $\widehat{𝒆} \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑴)$ is a singular multivariate normal supported on the $(n - k)$-dimensional subspace $\ker(𝑿') \subset ℝ^{n}$ with no Lebesgue density on $ℝ^{n}$. Consequently, conditional independence $\widehat{\beta} \perp \widehat{𝒆} \mid 𝑿$ cannot be proved by inverting $\sigma^{2}𝑴$ in a joint density; instead, conditional on $𝑿$, $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta}, \widehat{𝒆} \mid 𝑿) = \sigma^{2}(𝑿'𝑿)^{-1}𝑿'𝑴 = 𝟎$ implies that the joint conditional characteristic function of $(\widehat{\beta} - \beta, \widehat{𝒆})$ factors as $\exp\bigl(-\frac{\sigma^{2}}{2}t'(𝑿'𝑿)^{-1}t\bigr)\exp\bigl(-\frac{\sigma^{2}}{2}s'𝑴s\bigr)$ for all $(t, s) \in ℝ^{k} \times ℝ^{n}$, yielding $\widehat{\beta} \perp \widehat{𝒆} \mid 𝑿$ by the singular-covariance version of `hansen_2022_probabilitystatistics :: Theorem 5.13`. (2) *Counterexample to unconditional independence*: With random $𝑿$, $\widehat{\beta}$ and $\widehat{𝒆}$ fail to be unconditionally independent—for $n = 2, k = 1$, $\sigma^{2} = 1$, $X _ {1} = 1$ deterministic, and $X _ {2} \in \lbrace0, 10\rbrace$ with probability ${1}/2$ each, on $\lbrace X _ {2} = 0\rbrace$ we have $\widehat{e} _ {1} = Y _ {1} - \widehat{\beta} = 0$ identically with $\widehat{\beta} - \beta \sim \mathrm{N}(0, 1)$, whereas on $\lbrace X _ {2} = 10\rbrace$ we have $ℙ(\widehat{e} _ {1} = 0 \mid X _ {2} = 10) = 0$, so $ℙ(\widehat{e} _ {1} = 0) = 1/2$ yet $ℙ(\vert\widehat{\beta} - \beta\vert \gt 1 \mid \widehat{e} _ {1} = 0) \ne ℙ(\vert\widehat{\beta} - \beta\vert \gt 1)$.

**Note.** Section 5.7 writes the coefficients and residuals as a single linear transformation, then computes the off-diagonal block. Section 3.12 gives idempotence of the annihilator M. The proof supplies its formula. Section 5.7 Distribution of OLS Residual Vector. Source passage: Ch_05/Ch_05.md, lines 344-344; proof lines 319-342; manuscript p. 146.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L478-L520). Also: [`theorem_5_6`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L358-L476)

---

### Theorem 5.7

**Depends on:** Definition (5.5 normal regression model), Theorem 5.6, Theorem 5.3, Exercise 5.2

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Positive residual degrees of freedom.

**Delivers.** Exact scaled chi-square law for the unbiased residual variance and independence from the coefficient estimator.

**Statement.**
**Theorem 5.7** In the normal regression model,

$$
    \frac{(n-k) s^{2}}{\sigma^{2}} \sim \chi _ {n-k}^{2}
$$

and is independent of $\widehat{\beta}$.

**Referenced equations:**

$$
    s^{2}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (4.31)
$$

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆}=n^{-1} 𝒆^{\prime} 𝑴 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑴 𝒆 \qquad (3.28)
$$

$$
    𝑨=𝑯\left[\begin{array}{cc}
    𝑰 _ {r} & 0 \cr
    0 & 0 _ {k-r}
    \end{array}\right] 𝑯^{\prime} \qquad (\text{A.4})
$$

**Proof.**
Next, consider the variance estimator $s^{2}$ from (4.31). Using (3.28) it satisfies $(n-k) s^{2}=\widehat{𝒆}^{\prime} \widehat{𝒆}=𝒆^{\prime} 𝑴 𝒆$. The spectral decomposition of $𝑴$ (equation (A.4)) is $𝑴=𝑯 \Lambda 𝑯^{\prime}$ where $𝑯^{\prime} 𝑯=𝑰 _ {n}$ and $\Lambda$ is diagonal with the eigenvalues of $𝑴$ on the diagonal. Since $𝑴$ is idempotent with rank $n-k$ (see Section 3.12) it has $n-k$ eigenvalues equalling 1 and $k$ eigenvalues equalling 0, so

$$
    \Lambda=\left[\begin{array}{cc}
    𝑰 _ {n-k} & 𝟎 \cr
    𝟎 & 𝟎 _ {k}
    \end{array}\right] .
$$

Let $𝒖=𝑯^{\prime} 𝒆 \sim \mathrm{N}\left(𝟎, 𝑰 _ {n} \sigma^{2}\right)$ (see Exercise 5.2) and partition $𝒖=\left(𝒖 _ {1}^{\prime}, 𝒖 _ {2}^{\prime}\right)^{\prime}$ where $𝒖 _ {1} \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {n-k} \sigma^{2}\right)$. Then

$$
    \begin{aligned}
    (n-k) s^{2} & =𝒆^{\prime} 𝑴 𝒆 \cr
    & =𝒆^{\prime} 𝑯\left[\begin{array}{cc}
    𝑰 _ {n-k} & 𝟎 \cr
    𝟎 & 𝟎
    \end{array}\right] 𝑯^{\prime} 𝒆 \cr
    & =𝒖^{\prime}\left[\begin{array}{cc}
    𝑰 _ {n-k} & 𝟎 \cr
    𝟎 & 𝟎
    \end{array}\right] 𝒖 \cr
    & =𝒖 _ {1}^{\prime} 𝒖 _ {1} \cr
    & \sim \sigma^{2} \chi _ {n-k}^{2} .
    \end{aligned}
$$

We see that in the normal regression model the exact distribution of $s^{2}$ is a scaled chi-square.

Since $\widehat{𝒆}$ is independent of $\widehat{\beta}$ it follows that $s^{2}$ is independent of $\widehat{\beta}$ as well.

**Note (addendum).** Mathematical completion: Requires mutually independent observations in `Definition (5.5 normal regression model)` with $n \gt k \ge 1$, $\sigma^{2} \gt 0$ (at $\sigma^{2} = 0$, $(n - k)s^{2}/\sigma^{2} = 0/0$ is undefined), and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$. First, to make the conditional proof self-contained without relying on unverified `Exercise 5.2`: conditional on $𝑿$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $𝑴 = 𝑰 _ {n} - 𝑿(𝑿'𝑿)^{-1}𝑿'$ is real symmetric and idempotent ($𝑴' = 𝑴$, $𝑴^{2} = 𝑴$) with $\mathop{\mathrm{tr}}\nolimits(𝑴) = n - k$, so by the real spectral theorem (Horn and Johnson (2012, Theorem 4.1.5); `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`) there exists an orthogonal matrix $𝑯 = 𝑯(𝑿)$ ($𝑯'𝑯 = 𝑰 _ {n}$) with $𝑴 = 𝑯\mathop{\mathrm{diag}}\nolimits(𝑰 _ {n-k}, 𝟎 _ {k})𝑯'$. Because $𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$, `Theorem 5.2` (`hansen_2022_probabilitystatistics :: Theorem 5.15`) gives $𝒖 = 𝑯'𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑯'𝑰 _ {n}𝑯) = \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$, whence $\sigma^{-1}𝒖 _ {1} \mid 𝑿 \sim \mathrm{N}(𝟎, 𝑰 _ {n-k})$ and item 4 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.18`) yields $Q := (n - k)s^{2}/\sigma^{2} = \sigma^{-2}𝒖 _ {1}'𝒖 _ {1} \mid 𝑿 \sim \chi _ {n-k}^{2}$. Second, *both* conclusions of `Theorem 5.7` hold **unconditionally** as well as conditionally on $𝑿$ even when $𝑿$ is stochastic: because the conditional law $\chi _ {n-k}^{2}$ does not depend on $𝑿$ and $s^{2} = (n - k)^{-1}\Vert\widehat{𝒆}\Vert^{2} \perp \widehat{\beta} \mid 𝑿$ by `Theorem 5.6`, for all Borel sets $B _ {1} \in ℬ(ℝ)$ and $B _ {2} \in ℬ(ℝ^{k} \times ℝ^{n \times k})$ the law of iterated expectations gives $ℙ(Q \in B _ {1},\thinspace (\widehat{\beta}, 𝑿) \in B _ {2}) = 𝔼[ℙ(Q \in B _ {1} \mid 𝑿)\thinspace ℙ((\widehat{\beta}, 𝑿) \in B _ {2} \mid 𝑿)] = \mu _ {\chi _ {n-k}^{2}}(B _ {1})\thinspace ℙ((\widehat{\beta}, 𝑿) \in B _ {2})$. Setting $B _ {2} = ℝ^{k} \times ℝ^{n \times k}$ proves $Q \sim \chi _ {n-k}^{2}$ unconditionally, and substituting back proves $s^{2} \perp (\widehat{\beta}, 𝑿)$ (hence $s^{2} \perp \widehat{\beta}$) unconditionally!

**Note.** The spectral decomposition precedes the box. The final sentence uses independence from the residual vector. The orthogonal transformation step uses Exercise 5.2, marked UNVERIFIED. The variance estimator comes from (4.31). Section 5.8 Distribution of Variance Estimator. Source passage: Ch_05/Ch_05.md, lines 381-387; proof lines 350-379; manuscript p. 146.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L522-L677)

---

### Definition (5.9 standardized coefficient statistic)

**Depends on:** Definition (5.5 normal regression model)

**Statement.**
An alternative way of writing (5.7) is

$$
    \frac{\widehat{\beta} _ {j}-\beta _ {j}}{\sqrt{\sigma^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}}} \sim \mathrm{\nobreakspace N}(0,1) .
$$

This is sometimes called a **standardized** statistic as the distribution is the standard normal.

**Referenced equations:**

$$
    \widehat{\beta} _ {j} \mid 𝑿 \sim \mathrm{N}\left(\beta _ {j}, \sigma^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}\right) . \qquad (5.7)
$$

**Note (addendum).** Mathematical completion: Requires $\sigma^{2} \gt 0$ and $𝑿'𝑿 \gt 0$ almost surely so that $\sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj} \gt 0$ and division by zero is excluded. By `Result (5.6 conditional distribution of an OLS coefficient)` and `Theorem 5.2`, $Z _ {j} := (\widehat{\beta} _ {j} - \beta _ {j})/\sqrt{\sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj}}$ satisfies $Z _ {j} \mid 𝑿 \sim \mathrm{N}(0, 1)$, and because $\mathrm{N}(0, 1)$ does not depend on $𝑿$, $ℙ(Z _ {j} \le z) = 𝔼[ℙ(Z _ {j} \le z \mid 𝑿)] = \Phi(z)$ shows $Z _ {j} \sim \mathrm{N}(0, 1)$ unconditionally and $Z _ {j} \perp 𝑿$ as well; note, however, that $Z _ {j}$ is an infeasible pivotal quantity rather than a pure sample statistic because it depends on the unknown parameters $\beta _ {j}$ and $\sigma^{2}$.

**Note.** Equation (5.7) supplies the distribution being standardized. Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 391-397; manuscript p. 146-147.

---

### Definition (5.9 t-ratio)

**Depends on:** Definition (5.9 standardized coefficient statistic)

**Statement.**
Now take the standardized statistic and replace the unknown variance $\sigma^{2}$ with its estimator $s^{2}$. We call this a **t-ratio** or **t-statistic**

$$
    T=\frac{\widehat{\beta} _ {j}-\beta _ {j}}{\sqrt{s^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}}}=\frac{\widehat{\beta} _ {j}-\beta _ {j}}{s\left(\widehat{\beta} _ {j}\right)}
$$

where $s\left(\widehat{\beta} _ {j}\right)$ is the classical (homoskedastic) standard error for $\widehat{\beta} _ {j}$ from (4.42). We will sometimes write the t-statistic as $T\left(\beta _ {j}\right)$ to explicitly indicate its dependence on the parameter value $\beta _ {j}$, and sometimes will simplify notation and write the t-statistic as $T$ when the dependence is clear from the context.

**Referenced equations:**

$$
    s\left(\widehat{\beta} _ {j}\right)=s \sqrt{\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}} . \qquad (4.42)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $T(\beta _ {j})$ requires $n \gt k \ge 1$ (so $s^{2} = (n - k)^{-1}\widehat{𝒆}'\widehat{𝒆}$ is defined), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $[(𝑿'𝑿)^{-1}] _ {jj} \gt 0$), and $s^{2} \gt 0$ so $s(\widehat{\beta} _ {j}) = s\sqrt{[(𝑿'𝑿)^{-1}] _ {jj}} \gt 0$. Under `Definition (5.5 normal regression model)` with $\sigma^{2} \gt 0$ and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, `Theorem 5.7` gives $(n - k)s^{2}/\sigma^{2} \sim \chi _ {n-k}^{2}$, whose continuous density on $(0, \infty)$ ensures $ℙ(s^{2} \gt 0) = 1$, so $T(\beta _ {j})$ is almost surely finite and well-defined.

**Note.** Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 399-405; manuscript p. 147.

---

### Definition (5.9 pivotal distribution)

**Depends on:** Definition (5.9 t-ratio)

**Statement.**
This derivation shows that the t-ratio has a sampling distribution which depends only on the quantity $n-k$. The distribution does not depend on any other features of the data. In this context, we say that the distribution of the t-ratio is **pivotal**, meaning that it does not depend on unknowns.

**Note (addendum).** Mathematical completion: Formally, let $𝒫 = \lbrace P _ {\beta, \sigma^{2}, G _ {X}} : \beta \in ℝ^{k},\thinspace \sigma^{2} \in (0, \infty),\thinspace G _ {X} \in 𝒢 _ {k}\rbrace$ denote the semiparametric family of data-generating laws satisfying `Definition (5.5 normal regression model)` with $ℙ _ {G _ {X}}(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$. A measurable function $T(𝒀, 𝑿; \beta _ {j})$ is **pivotal** over $𝒫$ if its pushforward distribution under $P _ {\beta, \sigma^{2}, G _ {X}}$ is a single fixed Borel probability measure on $ℝ$ (here $t _ {n-k}$) invariant to $(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$ and to the regressor distribution $G _ {X} \in 𝒢 _ {k}$.

**Note.** Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 419-419; manuscript p. 147.

---

### Definition (5.9 studentization)

**Depends on:** Definition (5.9 t-ratio)

**Statement.**
The trick behind this result is scaling the centered coefficient by its standard error, and recognizing that each depends on the unknown $\sigma$ only through scale. Thus the ratio of the two does not depend on $\sigma$. This trick (scaling to eliminate dependence on unknowns) is known as **studentization**.

**Note (addendum).** Mathematical completion: Writing $𝒆 = \sigma\boldsymbol{\varepsilon}$ with $\boldsymbol{\varepsilon} \mid 𝑿 \sim \mathrm{N}(𝟎, 𝑰 _ {n})$ shows that $\widehat{\beta} _ {j} - \beta _ {j} = \sigma[(𝑿'𝑿)^{-1}𝑿'\boldsymbol{\varepsilon}] _ {j}$ and $s(\widehat{\beta} _ {j}) = \sigma\sqrt{(n - k)^{-1}\boldsymbol{\varepsilon}'𝑴\boldsymbol{\varepsilon}[(𝑿'𝑿)^{-1}] _ {jj}}$ are both positive-homogeneous of degree ${1}$ in ${\sigma \gt 0}$, eliminating $\sigma$ *algebraically* on every sample, whereas dependence on $𝑿$ is eliminated *distributionally* because conditional on $𝑿$ the numerator and denominator normalize to independent $\mathrm{N}(0, 1)$ and $\sqrt{\chi _ {n-k}^{2}/(n - k)}$ laws. By contrast, studentizing with heteroskedasticity-robust standard errors ($\mathrm{HC0}\text{–}\mathrm{HC3}$) still cancels $\sigma$ algebraically under homoskedasticity, but leaves a quadratic form in $𝑴\boldsymbol{\varepsilon}$ whose conditional eigenvalue weights depend on $𝑿$, so finite-sample pivotality fails.

**Note.** Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 421-421; manuscript p. 147.

---

### Theorem 5.8

**Depends on:** Definition (5.9 t-ratio), Theorem 5.3, Result (5.6 conditional distribution of an OLS coefficient), Theorem 5.7

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Classical homoskedastic standard error and positive residual degrees of freedom.

**Delivers.** Exact Student t law with n − k degrees of freedom.

**Statement.**
**Theorem 5.8** In the normal regression model, $T \sim t _ {n-k}$.

**Proof.**
With algebraic re-scaling we can write the t-statistic as the ratio of the standardized statistic and the square root of the scaled variance estimator. Since the distributions of these two components are normal and chi-square, respectively, and independent, we deduce that the t-statistic has the distribution

$$
    \begin{aligned}
    T & =\frac{\widehat{\beta} _ {j}-\beta _ {j}}{\sqrt{\sigma^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}}} / \sqrt{\frac{(n-k) s^{2}}{\sigma^{2}} /(n-k)} \cr
    & \sim \frac{\mathrm{N}(0,1)}{\sqrt{\chi _ {n-k}^{2} /(n-k)}} \cr
    & \sim t _ {n-k}
    \end{aligned}
$$

a student $t$ distribution with $n-k$ degrees of freedom.

**Note (addendum).** Mathematical completion: Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \gt k \ge 1$, $\sigma^{2} \gt 0$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, and the classical homoskedastic standard error $s(\widehat{\beta} _ {j}) = \sqrt{s^{2}[(𝑿'𝑿)^{-1}] _ {jj}}$ (if $n \le k$, $s^{2}$ is undefined; if $\sigma^{2} = 0$, $T = 0/0$; if a robust $\mathrm{HC}$ standard error is used, e.g. for $n = 3, k = 1$ with uneven design $X = (1, 1, 10)'$, the denominator is a non-chi-square weighted sum of dependent squared residuals and $T \not\sim t _ {n-k}$). Conditional on $𝑿$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $Z _ {j} := (\widehat{\beta} _ {j} - \beta _ {j})/\sqrt{\sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj}} \mid 𝑿 \sim \mathrm{N}(0, 1)$ (`Result (5.6 conditional distribution of an OLS coefficient)`), $Q := (n - k)s^{2}/\sigma^{2} \mid 𝑿 \sim \chi _ {n-k}^{2}$ with $ℙ(Q \gt 0 \mid 𝑿) = 1$ (`Theorem 5.7`), and $Z _ {j} \perp Q \mid 𝑿$ because $Z _ {j}$ and $Q$ are measurable functions of $\widehat{\beta}$ and $\widehat{𝒆}$ (`Theorem 5.6`); hence item 7 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.20`) gives $T = Z _ {j}/\sqrt{Q/(n - k)} \mid 𝑿 \sim t _ {n-k}$. Remarkably, $T \sim t _ {n-k}$ also holds **unconditionally** (and $T \perp 𝑿$) for arbitrary stochastic $𝑿$ satisfying $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$: although $\widehat{\beta} _ {j} - \beta _ {j} = \sigma\sqrt{[(𝑿'𝑿)^{-1}] _ {jj}}\thinspace Z _ {j}$ is unconditionally a scale mixture of normals, non-normal unless $[(𝑿'𝑿)^{-1}] _ {j j}$ is almost surely constant (`Theorem 5.4`, `Theorem 5.5`), studentizing divides out the random conditional scale $\sqrt{[(𝑿'𝑿)^{-1}] _ {jj}}$ so $ℙ(T \le u \mid 𝑿) = F _ {t _ {n-k}}(u)$ does not depend on $𝑿$, and integrating over $𝑿$ via the law of iterated expectations gives $ℙ(T \le u) = 𝔼[ℙ(T \le u \mid 𝑿)] = F _ {t _ {n-k}}(u)$ for all $u \in ℝ$.

**Note.** The ratio calculation immediately before the discussion of pivotality uses independent normal and chi-square quantities. The paragraph after the box restricts the exact result to the classical standard error. Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 423-423; proof lines 407-417; manuscript p. 147.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L884-L968). Also: [`theorem_5_8`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L679-L882)

---

### Definition (5.10 point and interval estimators)

**Depends on:** none

**Statement.**
The OLS estimator $\widehat{\beta}$ is a **point estimator** for a coefficient $\beta$. A broader concept is a **set** or **interval estimator** which takes the form $\widehat{C}=[\widehat{L}, \widehat{U}]$. The goal of an interval estimator $\widehat{C}$ is to contain the true value, e.g. $\beta \in \widehat{C}$, with high probability.

The interval estimator $\widehat{C}$ is a function of the data and hence is random.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 14.1`), an interval estimator for a scalar parameter $\beta _ {j} \in ℝ$ is a pair of Borel-measurable statistics $\widehat{L}, \widehat{U} : (ℝ \times ℝ^{k})^{n} \to [-\infty, +\infty]$ satisfying $\widehat{L} \le \widehat{U}$ almost surely, defining the random closed interval $\widehat{C}(\omega) = [\widehat{L}(\omega), \widehat{U}(\omega)]$ so that for every fixed deterministic $\beta _ {j} \in ℝ$, the coverage event $\lbrace\omega \in \Omega : \beta _ {j} \in \widehat{C}(\omega)\rbrace = \lbrace\widehat{L} \le \beta _ {j}\rbrace \cap \lbrace\beta _ {j} \le \widehat{U}\rbrace$ is $ℱ$-measurable.

**Note.** Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 429-431; manuscript p. 147.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (5.10 confidence interval and coverage probability)

**Depends on:** Definition (5.10 point and interval estimators)

**Statement.**
An interval estimator $\widehat{C}$ is called a $1-\alpha$ **confidence interval** when $ℙ[\beta \in \widehat{C}]=1-\alpha$ for a selected value of $\alpha$. The value $1-\alpha$ is called the **coverage probability**. Typical choices for the coverage probability $1-\alpha$ are 0.95 or 0.90.

The probability calculation $ℙ[\beta \in \widehat{C}]$ is easily mis-interpreted as treating $\beta$ as random and $\widehat{C}$ as fixed. (The probability that $\beta$ is in $\widehat{C}$.) This is not the appropriate interpretation. Instead, the correct interpretation is that the probability $ℙ[\beta \in \widehat{C}]$ treats the point $\beta$ as fixed and the set $\widehat{C}$ as random. It is the probability that the random set $\widehat{C}$ covers (or contains) the fixed true coefficient $\beta$.

**Note (addendum).** Mathematical completion: Over a statistical model $\lbrace P _ {\theta} : \theta \in \Theta\rbrace$ with target coordinate $\beta _ {j}(\theta) \in ℝ$ and nominal level $1 - \alpha \in (0, 1)$ (`hansen_2022_probabilitystatistics :: Definition 14.2`, `hansen_2022_probabilitystatistics :: Definition 14.3`), $\widehat{C}$ has *exact* coverage $1 - \alpha$ if $P _ {\theta}(\beta _ {j}(\theta) \in \widehat{C}) = 1 - \alpha$ for every $\theta \in \Theta$ (as in `Theorem 5.9`), whereas $\widehat{C}$ has confidence *level* (or conservative uniform coverage) $1 - \alpha$ if $\inf _ {\theta \in \Theta} P _ {\theta}(\beta _ {j}(\theta) \in \widehat{C}) \ge 1 - \alpha$ (as in `Theorem 5.10`).

**Note.** Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 433-435; manuscript p. 148.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (5.10 symmetric coefficient interval)

**Depends on:** Definition (5.10 confidence interval and coverage probability), Definition (5.9 t-ratio)

**Statement.**
Instead, a good choice for a confidence interval for the regression coefficient $\beta$ is obtained by adding and subtracting from the estimator $\widehat{\beta}$ a fixed multiple of its standard error:

$$
    \widehat{C}=[\widehat{\beta}-c \times s(\widehat{\beta}), \quad \widehat{\beta}+c \times s(\widehat{\beta})] \qquad (5.8)
$$

where $c\gt0$ is a pre-specified constant. This confidence interval is symmetric about the point estimator $\widehat{\beta}$ and its length is proportional to the standard error $s(\widehat{\beta})$.

Equivalently, $\widehat{C}$ is the set of parameter values for $\beta$ such that the t-statistic $T(\beta)$ is smaller (in absolute value) than $c$, that is

$$
    \widehat{C}=\lbrace\beta:\vert T(\beta)\vert \leq c\rbrace=\left\lbrace\beta:-c \leq \frac{\widehat{\beta}-\beta}{s(\widehat{\beta})} \leq c\right\rbrace .
$$

**Note (addendum).** Mathematical completion: Exact samplewise equality between the interval $[\widehat{\beta} - c\thinspace s(\widehat{\beta}),\thinspace \widehat{\beta} + c\thinspace s(\widehat{\beta})]$ in (5.8) and the inverted test set $\lbrace\beta \in ℝ : \vert T(\beta)\vert \le c\rbrace$ (`hansen_2022_probabilitystatistics :: Definition (14.8 test inversion)`) requires strict positivity $s(\widehat{\beta}) \gt 0$ (as well as $c \ge 0$, here $c \gt 0$): when $s(\widehat{\beta}) \gt 0$, multiplying $-c \le (\widehat{\beta} - \beta)/s(\widehat{\beta}) \le c$ by $s(\widehat{\beta})$ and negating yields $\widehat{\beta} - c\thinspace s(\widehat{\beta}) \le \beta \le \widehat{\beta} + c\thinspace s(\widehat{\beta})$ identically, establishing exact duality with the two-sided $t$-test (`Theorem 5.12`), whereas on the zero-probability set $\lbrace s(\widehat{\beta}) = 0\rbrace$, (5.8) collapses to $\lbrace\widehat{\beta}\rbrace$ while $T(\beta)$ divides by zero.

**Note.** Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 448-460; manuscript p. 148.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 5.9

**Depends on:** Definition (5.10 symmetric coefficient interval), Theorem 5.8, Exercise 5.8

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Two-sided interval using the Student t quantile and the classical standard error.

**Delivers.** Exact coefficient coverage of 1 − α.

**Statement.**
**Theorem 5.9** In the normal regression model, (5.8) with $c=F^{-1}(1-\alpha / 2)$ has coverage probability $ℙ[\beta \in \widehat{C}]=1-\alpha$.

**Referenced equations:**

$$
    \widehat{C}=[\widehat{\beta}-c \times s(\widehat{\beta}), \quad \widehat{\beta}+c \times s(\widehat{\beta})] \qquad (5.8)
$$

**Proof.**
The coverage probability of this confidence interval is

$$
    \begin{aligned}
    ℙ[\beta \in \widehat{C}] & =ℙ[\vert T(\beta)\vert \leq c] \cr
    & =ℙ[-c \leq T(\beta) \leq c] . \qquad (5.9)
    \end{aligned}
$$

Since the t-statistic $T(\beta)$ has the $t _ {n-k}$ distribution, (5.9) equals $F(c)-F(-c)$, where $F(u)$ is the student $t$ distribution function with $n-k$ degrees of freedom. Since $F(-c)=1-F(c)$ (see Exercise 5.8), we can write (5.9) as

$$
    ℙ[\beta \in \widehat{C}]=2 F(c)-1 .
$$

This is the **coverage probability** of the interval $\widehat{C}$, and only depends on the constant $c$.

As we mentioned before, a confidence interval has the coverage probability $1-\alpha$. This requires selecting the constant $c$ so that $F(c)=1-\alpha / 2$. This holds if $c$ equals the $1-\alpha / 2$ quantile of the $t _ {n-k}$ distribution. As there is no closed form expression for these quantiles we compute their values numerically. For example, by `tinv(1-alpha/2,n-k)` in MATLAB. With this choice the confidence interval (5.8) has exact coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion: Requires $\alpha \in (0, 1)$, $n \gt k \ge 1$, $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$. Two analytical details make the proof self-contained without relying on unverified `Exercise 5.8`: (1) By `Theorem 5.8`, $T(\beta _ {j}) \sim t _ {n-k}$ both conditionally on $𝑿$ and unconditionally, with continuous strictly positive density $f _ {n-k}(u) = \frac{\Gamma((n-k+1)/2)}{\sqrt{(n-k)\pi}\Gamma((n-k)/2)}\bigl(1 + \frac{u^{2}}{n-k}\bigr)^{-(n-k+1)/2} \gt 0$ on $ℝ$, so $ℙ(s(\widehat{\beta} _ {j}) \gt 0) = 1$, $ℙ(T(\beta _ {j}) = -c) = 0$ (justifying $ℙ[-c \le T(\beta _ {j}) \le c] = F(c) - F(-c)$ without a point-mass correction at $-c$), and $F : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection, ensuring a unique $c = F^{-1}(1 - \alpha/2) \gt 0$ since $1 - \alpha/2 \in (1/2, 1)$ and $F(0) = 1/2$. (2) Because $f _ {n-k}(-u) = f _ {n-k}(u)$ on $ℝ$ and $\int _ {-\infty}^{\infty} f _ {n-k}(v)\thinspace dv = 1$, substituting $v = -w$ gives $F(-c) = \int _ {-\infty}^{-c} f _ {n-k}(w)\thinspace dw = \int _ {c}^{\infty} f _ {n-k}(v)\thinspace dv = 1 - F(c)$. Hence $ℙ[\beta _ {j} \in \widehat{C} \mid 𝑿] = ℙ[\beta _ {j} \in \widehat{C}] = 2F(c) - 1 = 1 - \alpha$ holds both conditionally on $𝑿$ and unconditionally.

**Note.** The text converts interval coverage into a two-sided t probability and solves for the quantile. The proof uses the symmetry identity of Exercise 5.8, marked UNVERIFIED. Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 482-482; proof lines 462-479; manuscript p. 148.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1004-L1073)

---

### Theorem 5.10

**Depends on:** Definition (5.10 symmetric coefficient interval), Theorem 5.9

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). At least 61 residual degrees of freedom.

**Delivers.** Coverage of at least 0.95 for the two-standard-error interval.

**Statement.**
**Theorem 5.10** In the normal regression model, if $n-k \geq 61$ then (5.10) has coverage probability $ℙ[\beta \in \widehat{C}] \geq 0.95$.

**Proof.**
When the degree of freedom is large the distinction between the student $t$ and the normal distribution is negligible. In particular, for $n-k \geq 61$ we have $c \leq 2.00$ for a 95\% interval. Using this value we obtain the most commonly used confidence interval in applied econometric practice:

$$
    \widehat{C}=[\widehat{\beta}-2 s(\widehat{\beta}), \quad \widehat{\beta}+2 s(\widehat{\beta})] . \qquad (5.10)
$$

**Note (addendum).** Mathematical completion: Under the hypotheses of `Theorem 5.9` with integer residual degrees of freedom $r := n - k \ge 61$, we prove rigorously that $ℙ[\beta _ {j} \in \widehat{C} \mid 𝑿] = ℙ[\beta _ {j} \in \widehat{C}] = 2F _ {r}(2) - 1 \ge 0.95$ (and that $r = 61$ is sharp). First, by `hansen_2022_probabilitystatistics :: Theorem 5.20`, for $T _ {r} = Z/\sqrt{Q _ {r}/r} \sim t _ {r}$ ($Z \sim \mathrm{N}(0, 1) \perp Q _ {r} \sim \chi _ {r}^{2}$) and any fixed $x \gt 0$, conditioning on $Q _ {r}$ gives $2F _ {r}(x) - 1 = ℙ(\vert T _ {r}\vert \le x) = 𝔼[\psi(Q _ {r}/r)]$ where $\psi(u) := 2\Phi(xu^{1/2}) - 1$ on $(0, \infty)$. Differentiating twice gives $\psi'(u) = xu^{-1/2}\phi(xu^{1/2}) \gt 0$ and $\psi''(u) = -\frac{1}{2}xu^{-3/2}\phi(xu^{1/2})(1 + x^{2}u) \lt 0$ for all $u \gt 0$, so $\psi$ is strictly concave on $(0, \infty)$. Coupling $S _ {r+1} = \sum _ {i=1}^{r+1} Z _ {i}^{2} \sim \chi _ {r+1}^{2}$ and $S _ {r,(-m)} = \sum _ {i \ne m} Z _ {i}^{2} \sim \chi _ {r}^{2}$ for i.i.d. $Z _ {1}, \dots, Z _ {r+1} \sim \mathrm{N}(0, 1)$ gives $\frac{S _ {r+1}}{r+1} = \frac{1}{r+1}\sum _ {m=1}^{r+1}\frac{S _ {r,(-m)}}{r}$, so strict concavity of $\psi$ yields $𝔼[\psi(S _ {r+1}/(r+1))] \gt \frac{1}{r+1}\sum _ {m=1}^{r+1}𝔼[\psi(S _ {r,(-m)}/r)] = 𝔼[\psi(Q _ {r}/r)]$; thus $r \mapsto 2F _ {r}(2) - 1$ is strictly increasing in $r \ge 1$ (and $r \mapsto F _ {r}^{-1}(0.975)$ is strictly decreasing toward $\Phi^{-1}(0.975) \approx 1.95996$). Direct numerical evaluation of the incomplete beta representation $2F _ {r}(2) - 1 = I _ {4/(r+4)}(1/2, r/2)$ at $r = 61$ gives $2F _ {61}(2) - 1 \approx 0.950042 \gt 0.95$ ($F _ {61}^{-1}(0.975) \approx 1.99962 \lt 2$), whereas at $r = 60$, $2F _ {60}(2) - 1 \approx 0.949967 \lt 0.95$ ($F _ {60}^{-1}(0.975) \approx 2.00030 \gt 2$), so $2F _ {r}(2) - 1 \gt 0.95$ for every $r = n - k \ge 61$.

**Note.** The paragraph and formula preceding the box compare the 95% critical value with 2. Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 492-492; proof lines 484-488; manuscript p. 149.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1572-L1610)

---

### Theorem 5.11

**Depends on:** Definition (5.5 normal regression model), Theorem 5.7, Definition (5.10 confidence interval and coverage probability)

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Positive residual degrees of freedom.

**Delivers.** Exact equal-tail confidence interval for the error variance.

**Statement.**
**Theorem 5.11** In the normal regression model (5.12) has coverage probability $ℙ\left[\sigma^{2} \in \widehat{C}\right]=1-\alpha$.

**Proof.**
We can also construct a confidence interval for the regression error variance $\sigma^{2}$ using the sampling distribution of $s^{2}$ from Theorem 5.7. This states that in the normal regression model

$$
    \frac{(n-k) s^{2}}{\sigma^{2}} \sim \chi _ {n-k}^{2} . \qquad (5.11)
$$

Let $F(u)$ denote the $\chi _ {n-k}^{2}$ distribution function and for some $\alpha$ set $c _ {1}=F^{-1}(\alpha / 2)$ and $c _ {2}=F^{-1}(1-\alpha / 2)$ (the $\alpha / 2$ and $1-\alpha / 2$ quantiles of the $\chi _ {n-k}^{2}$ distribution). Equation (5.11) implies that

$$
    ℙ\left[c _ {1} \leq \frac{(n-k) s^{2}}{\sigma^{2}} \leq c _ {2}\right]=F\left(c _ {2}\right)-F\left(c _ {1}\right)=1-\alpha .
$$

Rewriting the inequalities we find

$$
    ℙ\left[\frac{(n-k) s^{2}}{c _ {2}} \leq \sigma^{2} \leq \frac{(n-k) s^{2}}{c _ {1}}\right]=1-\alpha .
$$

This shows that an exact $1-\alpha$ confidence interval for $\sigma^{2}$ is

$$
    \widehat{C}=\left[\frac{(n-k) s^{2}}{c _ {2}}, \quad \frac{(n-k) s^{2}}{c _ {1}}\right] . \qquad (5.12)
$$

**Note (addendum).** Mathematical completion: Requires $\alpha \in (0, 1)$, $n \gt k \ge 1$, $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ (for $n \le k$, $s^{2}$ is undefined; for $\sigma^{2} = 0$, $s^{2} = 0$ a.s. so $\widehat{C} = [0, 0]$ has coverage $1 \ne 1 - \alpha$). By `Theorem 5.7`, $Q := (n - k)s^{2}/\sigma^{2} \sim \chi _ {n-k}^{2}$ both conditionally on $𝑿$ and unconditionally, with continuous strictly positive density on $(0, \infty)$; thus its CDF $F : (0, \infty) \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection, ensuring $0 \lt c _ {1} = F^{-1}(\alpha/2) \lt c _ {2} = F^{-1}(1 - \alpha/2) \lt \infty$, $ℙ(Q = c _ {1}) = 0$, and $ℙ(s^{2} \gt 0) = 1$. On the $\text{probability-}{1}$ event $\lbrace s^{2} \gt 0\rbrace$ with $\sigma^{2}, c _ {1}, c _ {2} \gt 0$, reciprocating $c _ {1} \le (n - k)s^{2}/\sigma^{2} \le c _ {2}$ reverses the inequalities to $(n - k)s^{2}/c _ {2} \le \sigma^{2} \le (n - k)s^{2}/c _ {1}$, yielding $ℙ[\sigma^{2} \in \widehat{C} \mid 𝑿] = ℙ[\sigma^{2} \in \widehat{C}] = F(c _ {2}) - F(c _ {1}) = 1 - \alpha$ both conditionally on $𝑿$ and unconditionally.

**Note.** Section 5.11 inverts the chi-square pivot using its two quantiles before the box. Section 5.11 Confidence Intervals for Error Variance. Source passage: Ch_05/Ch_05.md, lines 522-522; proof lines 498-520; manuscript p. 149.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1654-L1724)

---

### Definition (5.12 hypothesis testing)

**Depends on:** none

**Statement.**
A typical goal in an econometric exercise is to assess whether or not a coefficient $\beta$ equals a specific value $\beta _ {0}$. Often the specific value to be tested is $\beta _ {0}=0$ but this is not essential. This is called **hypothesis testing**, a subject which will be explored in detail in Chapter 9.

For simplicity write the coefficient to be tested as $\beta$. The **null hypothesis** is

$$
    ℍ _ {0}: \beta=\beta _ {0} . \qquad (5.13)
$$

This states that the hypothesis is that the true value of $\beta$ equals the hypothesized value $\beta _ {0}$.

The alternative hypothesis is the complement of $ℍ _ {0}$, and is written as

$$
    ℍ _ {1}: \beta \neq \beta _ {0} .
$$

This states that the true value of $\beta$ does not equal the hypothesized value.

We are interested in testing $ℍ _ {0}$ against $ℍ _ {1}$. The method is to design a statistic which is informative about $ℍ _ {1}$. If the observed value of the statistic is consistent with random variation under the assumption that $ℍ _ {0}$ is true, then we deduce that there is no evidence against $ℍ _ {0}$ and consequently do not reject $ℍ _ {0}$. However, if the statistic takes a value which is unlikely to occur under the assumption that $ℍ _ {0}$ is true, then we deduce that there is evidence against $ℍ _ {0}$ and consequently we reject $ℍ _ {0}$ in favor of $ℍ _ {1}$. The main steps are to design a test statistic and to characterize its sampling distribution.

**Note (addendum).** Mathematical completion: In the full normal regression model parameterized by $(\beta _ {1}, \dots, \beta _ {k}, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$ (plus the unrestricted regressor law $G _ {X}$), testing a single coordinate $ℍ _ {0} : \beta _ {j} = \beta _ {0}$ against $ℍ _ {1} : \beta _ {j} \ne \beta _ {0}$ specifies a **composite** null hypothesis $\Theta _ {0} = \lbrace(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty) : \beta _ {j} = \beta _ {0}\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 13.4`) rather than a simple singleton hypothesis, because the remaining $k - 1$ coefficients $\beta _ {-j} \in ℝ^{k-1}$ and the error variance $\sigma^{2} \gt 0$ are unrestricted nuisance parameters under $ℍ _ {0}$.

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 528-528, 531-547; manuscript p. 150.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (5.12 two-sided t test)

**Depends on:** Definition (5.12 hypothesis testing), Definition (5.9 t-ratio)

**Statement.**
The standard statistic to test $ℍ _ {0}$ against $ℍ _ {1}$ is the absolute value of the t-statistic

$$
    \vert T\vert=\left\vert\frac{\widehat{\beta}-\beta _ {0}}{s(\widehat{\beta})}\right\vert . \qquad (5.14)
$$

If $ℍ _ {0}$ is true then we expect $\vert T\vert$ to be small, but if $ℍ _ {1}$ is true then we would expect $\vert T\vert$ to be large. Hence the standard rule is to reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ for large values of the t-statistic $\vert T\vert$ and otherwise fail to reject $ℍ _ {0}$. Thus the hypothesis test takes the form

$$
    \text { Reject } ℍ _ {0} \text { if }\vert T\vert\gt c \text {. }
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $s^{2} \gt 0$ (so $s(\widehat{\beta} _ {j}) \gt 0$), and nonnegativity of the critical value $c \ge 0$. Under `Definition (5.5 normal regression model)` with $\sigma^{2} \gt 0$ at an arbitrary true parameter $\beta _ {j} \in ℝ$, decomposing $T = \frac{\widehat{\beta} _ {j} - \beta _ {j}}{s(\widehat{\beta} _ {j})} + \frac{\beta _ {j} - \beta _ {0}}{s(\widehat{\beta} _ {j})} = \frac{Z _ {j} + \delta _ {j}(𝑿)}{\sqrt{Q/(n - k)}}$ where $\delta _ {j}(𝑿) := (\beta _ {j} - \beta _ {0})/\sqrt{\sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj}}$ shows that conditional on $𝑿$, $T$ follows a noncentral $t _ {n-k}(\delta _ {j}(𝑿))$ distribution, whose stochastic dominance in $\vert\delta _ {j}(𝑿)\vert$ makes $ℙ _ {\beta _ {j}}(\vert T\vert \gt c \mid 𝑿) \gt \alpha$ strictly increasing in $\vert\beta _ {j} - \beta _ {0}\vert$ (so the two-sided $t$-test is strictly unbiased).

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 549-559; manuscript p. 150.

---

### Definition (5.12 critical value and significance level)

**Depends on:** Definition (5.12 two-sided t test)

**Statement.**
The constant $c$ which appears in the statement of the test is called the **critical value**. Its value is selected to control the probability of false rejections.

We select the value $c$ so that this probability equals a pre-selected value called the **significance level** which is typically written as $\alpha$. It is conventional to set $\alpha=0.05$, though this is not a hard rule.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 13.6`, `hansen_2022_probabilitystatistics :: Definition 13.8`), the significance level $\alpha \in (0, 1)$ bounds the worst-case Type I error $\sup _ {(\beta, \sigma^{2}) \in \Theta _ {0}} P _ {\beta, \sigma^{2}, G _ {X}}(\vert T\vert \gt c) \le \alpha$ over the composite null $\Theta _ {0}$. Because $T$ is pivotal on $\Theta _ {0}$ (`Theorem 5.8`), $P _ {\beta, \sigma^{2}, G _ {X}}(\vert T\vert \gt c) = 2(1 - F _ {t _ {n-k}}(c))$ is constant across all $(\beta, \sigma^{2}) \in \Theta _ {0}$ and full-rank regressor laws $G _ {X}$ (a Neyman-similar test), so choosing $c = F _ {t _ {n-k}}^{-1}(1 - \alpha/2)$ achieves exact uniform size $\alpha$.

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 561-561, 574-574; manuscript p. 150.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

[Previous part](part_01.md) · [Next part](part_03.md)
