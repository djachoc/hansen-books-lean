# Probability and Statistics: Method of Moments, examples

Records of *Probability and Statistics for Economists* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Example (11.2 wage and education means)

**Depends on:** Result (11.2 multivariate sample mean inference)

**Statement.**
To illustrate, the sample mean and covariance matrix of wages and education are

$$
    \begin{array}{r}
    \widehat{\mu}_{\text {wage }}=31.9 \cr
    \widehat{\mu}_{\text {education }}=14.0 \cr
    \widehat{\Sigma}=\left[\begin{array}{cc}
    834 & 35 \cr
    35 & 7.2
    \end{array}\right] .
    \end{array}
$$

The standard errors for the two mean estimates are

$$
    \begin{aligned}
    s\left(\widehat{\mu}_{\text {wage }}\right) & =\sqrt{834 / 529}=1.3 \cr
    s\left(\widehat{\mu}_{\text {education }}\right) & =\sqrt{7.2 / 529}=0.1 .
    \end{aligned}
$$

**Note.** The sample in Section 11.1 consists of 529 married white male wage earners with 20 years of potential work experience. Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 58-78; manuscript p. 226.

---

### Example (11.3 hourly wage moments)

**Depends on:** Definition (11.3 sample raw moment), Result (11.3 asymptotic variance of a raw moment)

**Statement.**
To illustrate, Table 11.1 displays the estimated moments of the hourly wage, expressed in units of \$100. Moments 1 through 4 are reported in the first column. Standard errors are reported in the second column.

Table 11.1: Moments of Hourly Wage (in \$100)

| Moment | $\widehat{\mu}_{m}^{\prime}$ | $s\left(\widehat{\mu}_{m}^{\prime}\right)$ | $\widehat{\mu}_{m}$ | $s\left(\widehat{\mu}_{m}\right)$ |
| :--- | :--- | :--- | :--- | :--- |
| 1 | 0.32 | 0.01 | 0.32 | 0.01 |
| 2 | 0.19 | 0.02 | 0.08 | 0.01 |
| 3 | 0.19 | 0.03 | 0.07 | 0.02 |
| 4 | 0.25 | 0.06 | 0.10 | 0.02 |

**Note.** Section 11.3 Moments. Source passage: Ch_11/Ch_11.md, lines 108-117; manuscript p. 226-227.

---

### Example (11.4 geometric mean)

**Depends on:** Result (11.4 smooth function inference)

**Statement.**
**Example**: Geometric Mean. The geometric mean of a random variable $X$ is

$$
    \beta=\exp (\mathbb{E}[\log (X)]) .
$$

In this case $h(\theta)=\exp (\theta)$. The plug-in-estimator equals

$$
    \begin{aligned}
    & \widehat{\beta}=\exp (\widehat{\theta}) \cr
    & \widehat{\theta}=\frac{1}{n} \sum_{i=1}^{n} \log \left(X_{i}\right) .
    \end{aligned}
$$

Since $H=\exp (\theta)=\beta$ the asymptotic variance of $\widehat{\beta}$ is

$$
    \begin{aligned}
    V_{\beta} & =\beta^{2} \sigma_{\theta}^{2} \cr
    \sigma_{\theta}^{2} & =\mathbb{E}[\log (X)-\mathbb{E}[\log (X)]]^{2} .
    \end{aligned}
$$

An estimator of the asymptotic variance is

$$
    \begin{aligned}
    \widehat{V}_{\beta} & =\widehat{\beta}^{2} \widehat{\sigma}_{\theta}^{2} \cr
    \widehat{\sigma}_{\theta}^{2} & =\frac{1}{n-1} \sum_{i=1}^{n}\left(\log \left(X_{i}\right)-\widehat{\theta}\right)^{2} .
    \end{aligned}
$$

In our sample the estimated geometric mean of wages is $\widehat{\beta}=24.9$. It's standard error is $s(\widehat{\beta})=$ $\sqrt{n^{-1} \widehat{\beta}^{2} \widehat{\sigma}_{\theta}^{2}}=24.9 \times 0.66 / \sqrt{529}=0.7$.

**Note (printed slip).** The asymptotic variance component is printed as σ²_θ = 𝔼[log(X) − 𝔼[log(X)]]², placing the square outside the expectation; read σ²_θ = 𝔼[(log(X) − 𝔼[log(X)])²].

**Note (addendum).** Mathematical completion: Well-posedness of $\beta = \exp(\mathbb{E}[\log X])$ and $\widehat{\beta}$ requires $\mathbb{P}[X > 0] = 1$ and $\mathbb{E}\vert\log X\vert < \infty$ (cf. `Definition (6.7 geometric mean)`); valid asymptotic normality $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, \beta^{2}\sigma_{\theta}^{2})$ and consistency $\widehat{V}_{\beta} \xrightarrow{p} V_{\beta}$ via `Result (11.4 smooth function inference)` require i.i.d. observations $X_{1}, \dots, X_{n} > 0$ almost surely with $\mathbb{E}[(\log X)^{2}] < \infty$ and $n \ge 2$ (note that $\mathbb{P}[X > 0] = 1$ and $\mathbb{E}[X^{2}] < \infty$ do not by themselves imply $\mathbb{E}[(\log X)^{2}] < \infty$ near ${0}$, as shown by density $f(x) \propto x^{-1}(-\log x)^{-3}\mathbb{1}_{(0, 1/2)}(x)$).

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 161-194; manuscript p. 227-228.

---

### Example (11.4 ratio of means)

**Depends on:** Result (11.4 smooth function inference), Example (11.2 wage and education means)

**Statement.**
**Example**: Ratio of Means. Take a pair of random variables $(Y, X)$ with means $\left(\mu_{Y}, \mu_{X}\right)$. If $\mu_{X}>0$ the ratio of their means is

$$
    \beta=\frac{\mu_{Y}}{\mu_{X}} .
$$

In this case $h\left(\mu_{Y}, \mu_{X}\right)=\mu_{Y} / \mu_{X}$. The plug-in-estimator equals

$$
    \begin{aligned}
    \widehat{\mu}_{Y} & =\bar{Y}_{n} \cr
    \widehat{\mu}_{X} & =\bar{X}_{n} \cr
    \widehat{\beta} & =\frac{\widehat{\mu}_{Y}}{\widehat{\mu}_{X}} .
    \end{aligned}
$$

We calculate

$$
    \boldsymbol{H}(u)=\binom{\frac{\partial}{\partial u_{1}} \frac{u_{1}}{u_{2}}}{\frac{\partial}{\partial u_{2}} \frac{u_{1}}{u_{2}}}=\binom{\frac{1}{u_{2}}}{-\frac{u_{1}}{u_{2}^{2}}} .
$$

Evaluated at the true values this is

$$
    \boldsymbol{H}=\binom{\frac{1}{\mu_{X}}}{-\frac{\mu_{Y}}{\mu_{X}^{2}}} .
$$

Notice that

$$
    \boldsymbol{V}_{Y, X}=\left(\begin{array}{cc}
    \sigma_{Y}^{2} & \sigma_{Y X} \cr
    \sigma_{Y X} & \sigma_{X}^{2}
    \end{array}\right) .
$$

The asymptotic variance of $\widehat{\beta}$ is therefore

$$
    V_{\beta}=\boldsymbol{H}^{\prime} \boldsymbol{V}_{Y, X} \boldsymbol{H}=\frac{\sigma_{Y}^{2}}{\mu_{X}^{2}}-2 \frac{\sigma_{Y X} \mu_{Y}}{\mu_{X}^{3}}+\frac{\sigma_{X}^{2} \mu_{Y}^{2}}{\mu_{X}^{4}} .
$$

An estimator is

$$
    \widehat{V}_{\beta}=\frac{s_{Y}^{2}}{\widehat{\mu}_{X}^{2}}-2 \frac{s_{X Y} \widehat{\mu}_{Y}}{\widehat{\mu}_{X}^{3}}+\frac{s_{X}^{2} \widehat{\mu}_{Y}^{2}}{\widehat{\mu}_{X}^{4}} .
$$

For example, let $\beta$ be the ratio of the mean wage to mean years of education. The sample estimate is $\widehat{\beta}=31.9 / 14.0=2.23$. The estimated variance is

$$
    \widehat{V}_{\beta}=\frac{834}{14^{2}}-2 \frac{35 \times 31.9}{14^{3}}+\frac{7.2 \times 31.9^{2}}{14^{4}}=3.6 .
$$

The standard error is

$$
    s(\widehat{\beta})=\sqrt{\frac{\widehat{V}_{\beta}}{n}}=\sqrt{\frac{3.6}{529}}=0.08 .
$$

**Note (printed slip).** The wage-to-education ratio is printed as β̂ = 31.9 / 14.0 = 2.23; the displayed quotient equals approximately 2.28.

**Note (addendum).** Mathematical completion: Requires i.i.d. pairs $(Y_{i}, X_{i})$ ($n \ge 2$) with $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}[X^{2}] < \infty$, and $\mu_{X} \ne 0$ ($h(u_{1}, u_{2}) = u_{1}/u_{2}$ is $C^{\infty}$ on the open set $\{u \in \mathbb{R}^{2} : u_{2} \ne 0\}$, so $\mu_{X} > 0$ relaxes to $\mu_{X} \ne 0$). In finite samples $\widehat{\mu}_{X} = \bar{X}_{n}$ can vanish with positive probability (so $\mathbb{E}\vert\widehat{\beta}\vert$ need not exist, e.g. under bivariate Gaussian $(Y, X)$ by Theorem 5.24), whereas $\mathbb{P}[\bar{X}_{n} \ne 0] \to 1$ by Theorem 7.4 since $\mu_{X} \ne 0$, justifying `Result (11.4 smooth function inference)` (whereas if $\mu_{X} = 0$, $\widehat{\beta}$ converges to a non-Gaussian Cauchy-type ratio as in `hansen_2022_econometrics :: Result (12.35 asymptotic distribution of IV and t-statistic under identification failure)`). Note also the influence-function identity $V_{\beta} = \mu_{X}^{-2}\operatorname{var}[Y - \beta X] \ge 0$ and its sample counterpart $\widehat{V}_{\beta} = \widehat{\mu}_{X}^{-2}\frac{1}{n-1}\sum_{i=1}^{n}((Y_{i} - \bar{Y}_{n}) - \widehat{\beta}(X_{i} - \bar{X}_{n}))^{2} \ge 0$ on $\{\widehat{\mu}_{X} \ne 0\}$ (matching the scalar indirect least squares / Wald ratio in `hansen_2022_econometrics :: Definition (12.11 Wald estimator)`).

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 196-255; manuscript p. 228-229.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (11.4 variance)

**Depends on:** Result (11.4 smooth function inference)

**Statement.**
**Example**: Variance. The variance of $X$ is $\sigma^{2}=\mathbb{E}\left[X^{2}\right]-(\mathbb{E}[X])^{2}$. We can set $g(X)=\left(X, X^{2}\right)^{\prime}$ and $h\left(\mu_{1}, \mu_{2}\right)=$ $\mu_{2}-\mu_{1}^{2}$. The plug-in-estimator of $\sigma^{2}$ equals

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum_{i=1}^{n} X_{i}^{2}-\left(\frac{1}{n} \sum_{i=1}^{n} X_{i}\right)^{2} .
$$

We calculate

$$
    \boldsymbol{H}(u)=\binom{\frac{\partial}{\partial u_{1}}\left(u_{2}-u_{1}^{2}\right)}{\frac{\partial}{\partial u_{2}}\left(u_{2}-u_{1}^{2}\right)}=\binom{-2 u_{1}}{1} .
$$

Evaluated at the true values this is

$$
    \boldsymbol{H}=\binom{-2 \mathbb{E}[X]}{1} .
$$

Notice that

$$
    \boldsymbol{V}_{\theta}=\left(\begin{array}{cc}
    \operatorname{var}[X] & \operatorname{cov}\left(X, X^{2}\right) \cr
    \operatorname{cov}\left(X, X^{2}\right) & \operatorname{var}\left[X^{2}\right]
    \end{array}\right) .
$$

The asymptotic variance of $\widehat{\sigma}^{2}$ is therefore

$$
    V_{\sigma^{2}}=\boldsymbol{H}^{\prime} \boldsymbol{V}_{\theta} \boldsymbol{H}=\operatorname{var}\left[X^{2}\right]-4 \operatorname{cov}\left(X, X^{2}\right) \mathbb{E}[X]+4 \operatorname{var}[X](\mathbb{E}[X])^{2}
$$

which simplifies to

$$
    V_{\sigma^{2}}=\operatorname{var}\left[(X-\mathbb{E}[X])^{2}\right] .
$$

There are two ways to make this simplification. One is to expand out the second expression and verify that the two are the same. But it is hard to go the reverse direction to see the simplification. The second way is to appeal to invariance. The variance $\sigma^{2}$ is invariant to the mean $\mathbb{E}[X]$. So is the sample variance $\widehat{\sigma}^{2}$. Consequently the variance of the sample variance must be invariant to the mean $\mathbb{E}[X]$ and without loss of generality can be set to zero, which produces the simplified expression (if we are careful to recenter $X$ at $X-\mathbb{E}[X]$ ).

The estimator of the variance is

$$
    \widehat{V}_{\sigma^{2}}=\frac{1}{n} \sum_{i=1}^{n}\left(\left(X_{i}-\bar{X}_{n}\right)^{2}-\widehat{\sigma}^{2}\right)^{2} .
$$

The standard error is $s\left(\widehat{\sigma}^{2}\right)=\sqrt{n^{-1} \widehat{V}_{\sigma^{2}}}$.

Take, for example, the variance of the wage distribution. The point estimate is $\widehat{\sigma}^{2}=834$. The estimate of the variance of $\left(X-\bar{X}_{n}\right)^{2}$ is $\widehat{V}_{\sigma^{2}}=3011^{2}$. The standard error for $\widehat{\sigma}^{2}$ is

$$
    s\left(\widehat{\sigma}^{2}\right)=\sqrt{\frac{\widehat{V}_{\sigma^{2}}}{n}}=\frac{3011}{\sqrt{529}}=131 .
$$

**Note (addendum).** Mathematical completion: Applying `Result (11.4 smooth function inference)` to $g(X) = (X, X^{2})^{\prime}$ requires i.i.d. $X_{1}, \dots, X_{n}$ with $\mathbb{E}[X^{4}] < \infty$ (cf. van der Vaart (1998, Example 3.2); note also that the unbiased estimator $s^{2} = \frac{n}{n-1}\widehat{\sigma}^{2}$ of Theorem 6.9 satisfies $\sqrt{n}(s^{2} - \widehat{\sigma}^{2}) = \frac{1}{\sqrt{n}}s^{2} \xrightarrow{p} 0$, so $s^{2}$ has the identical normal limit). For the omitted algebraic simplification with $\mu = \mathbb{E}[X]$, shifting by the constant $\mu^{2}$ leaves variance unchanged, giving directly $\operatorname{var}[(X - \mu)^{2}] = \operatorname{var}[X^{2} - 2\mu X + \mu^{2}] = \operatorname{var}[X^{2} - 2\mu X] = \operatorname{var}[X^{2}] - 4\mu\operatorname{cov}(X, X^{2}) + 4\mu^{2}\operatorname{var}[X] = V_{\sigma^{2}} = \mu_{4} - \sigma^{4}$; equivalently, setting $\widetilde{X}_{i} := X_{i} - \mu$ gives $X_{i} - \bar{X}_{n} = \widetilde{X}_{i} - \bar{\widetilde{X}}_{n}$ identically for every sample, so $\widehat{\sigma}^{2}$ has the exact same finite-sample law under $X$ as under $\widetilde{X}$ (where $\mathbb{E}[\widetilde{X}] = 0$). Finally, to prove consistency $\widehat{V}_{\sigma^{2}} \xrightarrow{p} V_{\sigma^{2}}$, note $\widehat{V}_{\sigma^{2}} = \frac{1}{n}\sum_{i=1}^{n}((X_{i} - \bar{X}_{n})^{2} - \widehat{\sigma}^{2})^{2} = \frac{1}{n}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{4} - (\widehat{\sigma}^{2})^{2} \ge 0$; substituting $X_{i} - \bar{X}_{n} = \widetilde{X}_{i} - \bar{\widetilde{X}}_{n}$ yields $\frac{1}{n}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{4} = \sum_{k=0}^{4}\binom{4}{k}(-\bar{\widetilde{X}}_{n})^{4-k}(\frac{1}{n}\sum_{i=1}^{n}\widetilde{X}_{i}^{k}) \xrightarrow{p} \mathbb{E}[\widetilde{X}^{4}] = \mu_{4}$ by Theorem 7.4 and Theorem 7.7 since $\bar{\widetilde{X}}_{n} \xrightarrow{p} 0$ and $\mathbb{E}\vert\widetilde{X}\vert^{4} \le 8(\mathbb{E}[X^{4}] + \mu^{4}) < \infty$.

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 257-310; manuscript p. 229.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (11.5 hourly wage central moments)

**Depends on:** Definition (11.5 central moments and sample analogs), Result (11.5 central moment variance), Example (11.3 hourly wage moments)

**Statement.**
To illustrate, Table 11.1 displays the estimated central moments of the hourly wage, expressed in units of \$100 for scaling. Central moments 1 through 4 are reported in the third column, with standard errors in final column. The standard errors are reasonably small relative to the estimates, indicating precision.

**Note (printed slip).** The text prints “Central moments 1 through 4 are reported in the third column”; in Table 11.1, row 1 of the μ̂ₘ column reports the sample mean (0.32) rather than the first central moment (which is zero), and rows 2–4 report central moments.

**Note.** Table 11.1 is reproduced with the Section 11.3 hourly wage moments example. Section 11.5 Central Moments. Source passage: Ch_11/Ch_11.md, lines 416-416; manuscript p. 231.

---

### Example (11.6 tilted auxiliary density)

**Depends on:** none

**Statement.**
To illustrate, Figure 11.1(a) displays an example density $f(x)=(3 / 4)\left(1-x^{2}\right)$ on [-1, 1] with auxiliary density $f_{\mu}(x)=f(x)(1+x)$. We can see how the auxiliary density is a tilted version of the original density $f(x)$.

Let $\mathbb{E}_{\mu}$ denote expectation with respect to the auxiliary density. Since $\int_{\mathscr{X}} x f(x) d x=0$ and $\int_{\mathscr{X}} x^{2} f(x) d x=$ $\sigma^{2}$, we find

$$
    \mathbb{E}_{\mu}[X]=\int_{\mathscr{X}} x f_{\mu}(x) d x=\int_{\mathscr{X}} x f(x) d x+\int_{\mathscr{X}} x^{2} f(x) d x \mu / \sigma^{2}=\mu .
$$

Thus the auxiliary density has expectation $\mu$. In Figure 11.1(a), the mean of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, since the density has been tilted to the right. You can also show that the auxiliary density has a finite variance.

*[Figure 11.1: image not reproduced; see manuscript p. 233.]*

(a) True and Auxiliary Densities

(b) Space of Distribution Functions

Figure 11.1: Best Unbiased Estimation

**Note (addendum).** Mathematical completion: For $f(x) = \frac{3}{4}(1 - x^{2})$ on $\mathscr{X} = [-1, 1]$, we have $\int_{-1}^{1}f(x)\,dx = 1$, $\mathbb{E}[X] = 0$, and $\sigma^{2} = \int_{-1}^{1}\frac{3}{4}x^{2}(1 - x^{2})\,dx = \frac{1}{5}$, so the tilted family (11.2) is $f_{\mu}(x) = f(x)(1 + 5\mu x)$. Nonnegativity $1 + 5\mu x \ge 0$ for all $x \in [-1, 1]$ holds for $\mu \in [-1/5, 1/5]$ (with open interior $B = (-1/5, 1/5)$ around $\mu_{0} = 0$ ensuring strict positivity $1 + 5\mu x > 0$ on $(-1, 1)$ and constant support $[-1, 1]$), and the plotted curve $f_{\mu}(x) = f(x)(1 + x)$ corresponds to the upper boundary value $\mu = \sigma^{2} = 1/5$. Because $\mathscr{X} = [-1, 1]$ is bounded, every $f_{\mu}$ has finite variance $\operatorname{var}_{\mu}[X] = \int_{-1}^{1}x^{2}f(x)(1 + 5\mu x)\,dx - \mu^{2} = \frac{1}{5} - \mu^{2} < \infty$ (since $x^{3}f(x)$ is odd on $[-1, 1]$).

**Note.** In Section 11.6 the support is denoted by script X, σ² is the variance under f, and the subscript μ identifies expectation under the tilted density. Section 11.6 Best Unbiased Estimation. Source passage: Ch_11/Ch_11.md, lines 448-456, 468-474; manuscript p. 232-233.

---

### Example (11.8 exponential)

**Depends on:** Procedure (11.7 parametric method of moments), Result (11.2 multivariate sample mean inference)

**Statement.**
**Example**: Exponential. The density is $f(x \mid \lambda)=\frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right)$. In this model $\lambda=\mathbb{E}[X]$. The expected value $\mathbb{E}[X]$ is estimated by the sample mean $\bar{X}_{n}$. The unknown $\lambda$ is then estimated by matching the moment equation, e.g.

$$
    \widehat{\lambda}=\bar{X}_{n} .
$$

In this case we have the simple solution $\widehat{\lambda}=\bar{X}_{n}$.

In this example we have the immediate answer for the asymptotic distribution

$$
    \sqrt{n}(\widehat{\lambda}-\lambda) \underset{d}{\longrightarrow} \mathrm{~N}\left(0, \sigma_{X}^{2}\right) .
$$

Given the exponential assumption, we can write the variance as $\sigma_{X}^{2}=\lambda^{2}$ if desired. Estimators for the asymptotic variance include $\widehat{\sigma}_{X}^{2}$ and $\widehat{\lambda}^{2}=\bar{X}_{n}^{2}$ (the second is valid due to the parametric assumption).

**Note (addendum).** Mathematical completion: The exponential density (`Definition (3.9 exponential distribution)`) requires support $x > 0$ (or $x \ge 0$) and parameter $\lambda > 0$. For any i.i.d. distribution with $\mathbb{E}[X^{2}] < \infty$, $\widehat{\lambda} = \bar{X}_{n}$ estimates $\mathbb{E}[X]$ with $\sqrt{n}(\bar{X}_{n} - \mathbb{E}[X]) \xrightarrow{d} \mathrm{N}(0, \operatorname{var}[X])$ and $\widehat{\sigma}_{X}^{2} \xrightarrow{p} \operatorname{var}[X]$ remains consistent even under distributional misspecification (cf. Theorem 10.16), whereas $\widehat{\lambda}^{2} = \bar{X}_{n}^{2} \xrightarrow{p} (\mathbb{E}[X])^{2}$ by Theorem 7.4 and Theorem 7.7 is consistent for $\sigma_{X}^{2}$ if and only if $\operatorname{var}[X] = (\mathbb{E}[X])^{2}$ (as holds under $X \sim \operatorname{Exponential}(\lambda)$, where $\widehat{\lambda} = \bar{X}_{n}$ also coincides with the exact MLE and attains the Cramér-Rao bound $\lambda^{2}$).

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 534-548; manuscript p. 234.

---

### Example (11.8 normal)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.2 multivariate sample mean), Definition (11.5 central moments and sample analogs)

**Statement.**
**Example**: $\mathrm{N}\left(\mu, \sigma^{2}\right)$. The mean and variance are $\mu$ and $\sigma^{2}$. The estimators are $\widehat{\mu}=\bar{X}_{n}$ and $\widehat{\sigma}^{2}$.

**Note (addendum).** Mathematical completion: Requires $(\mu, \sigma^{2}) \in \mathbb{R} \times (0, \infty)$ (`Definition 5.2`), with $\widehat{\sigma}^{2} > 0$ a.s. for $n \ge 2$ under i.i.d. sampling from $\mathrm{N}(\mu, \sigma^{2})$. Because $(X, X^{2})$ is the natural sufficient statistic of the Gaussian exponential family, $(\bar{X}_{n}, \widehat{\sigma}^{2})$ coincides with the exact Gaussian MLE (`Theorem 10.1`) and attains the Cramér-Rao lower bound $\operatorname{diag}(\sigma^{2}, 2\sigma^{4})$.

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 550-550; manuscript p. 234.

---

### Example (11.8 gamma)

**Depends on:** Procedure (11.7 parametric method of moments), Result (11.7 parametric moment estimator limit)

**Statement.**
**Example**: Gamma $(\alpha, \beta)$. The first two central moments are

$$
    \begin{aligned}
    \mathbb{E}[X] & =\frac{\alpha}{\beta} \cr
    \operatorname{var}[X] & =\frac{\alpha}{\beta^{2}} .
    \end{aligned}
$$

Solving for the parameters in terms of the moments we find

$$
    \begin{aligned}
    \alpha & =\frac{(\mathbb{E}[X])^{2}}{\operatorname{var}[X]} \cr
    \beta & =\frac{\mathbb{E}[X]}{\operatorname{var}[X]} .
    \end{aligned}
$$

The method-of-moments estimators are

$$
    \begin{aligned}
    & \widehat{\alpha}=\frac{\bar{X}_{n}^{2}}{\widehat{\sigma}^{2}} \cr
    & \widehat{\beta}=\frac{\bar{X}_{n}}{\widehat{\sigma}^{2}} .
    \end{aligned}
$$

To illustrate, consider estimation of the parameters using the wage observations. We have $\bar{X}_{n}=31.9$ and $\widehat{\sigma}^{2}=834$. This implies $\widehat{\alpha}=1.2$ and $\widehat{\beta}=0.04$.

Now consider the asymptotic variance. Take $\widehat{\alpha}$. It can be written as

$$
    \begin{aligned}
    \widehat{\alpha} & =h\left(\widehat{\mu}_{1}, \widehat{\mu}_{2}\right)=\frac{\widehat{\mu}_{1}^{2}}{\widehat{\mu}_{2}-\widehat{\mu}_{1}^{2}} \cr
    \widehat{\mu}_{1} & =\frac{1}{n} \sum_{i=1}^{n} X_{i} \cr
    \widehat{\mu}_{2} & =\frac{1}{n} \sum_{i=1}^{n} X_{i}^{2} .
    \end{aligned}
$$

The asymptotic variance is

$$
    V_{\alpha}=\boldsymbol{H}^{\prime} \boldsymbol{V} \boldsymbol{H}
$$

where

$$
    \boldsymbol{V}=\left(\begin{array}{cc}
    \operatorname{var}[X] & \operatorname{cov}\left(X, X^{2}\right) \cr
    \operatorname{cov}\left(X, X^{2}\right) & \operatorname{var}\left[X^{2}\right]
    \end{array}\right)
$$

and $\boldsymbol{H}$ is the vector of derivatives of $h\left(\mu_{1}, \mu_{2}\right)$. To calculate it:

$$
    \boldsymbol{H}\left(\mu_{1}, \mu_{2}\right)=\binom{\frac{\partial}{\partial \mu_{1}} \frac{\mu_{1}^{2}}{\mu_{2}-\mu_{1}^{2}}}{\frac{\partial}{\partial \mu_{2}} \frac{\mu_{1}^{2}}{\mu_{2}-\mu_{1}^{2}}}=\binom{\frac{2 \mu_{1} \mu_{2}}{\left(\mu_{2}-\mu_{1}^{2}\right)^{2}}}{\frac{-2 \mu_{1}^{2}}{\left(\mu_{2}-\mu_{1}^{2}\right)^{2}}}=\binom{\frac{2 \mathbb{E}[X]\left(\operatorname{var}[X]+(\mathbb{E}[X])^{2}\right)}{\operatorname{var}[X]^{2}}}{\frac{-2(\mathbb{E}[X])^{2}}{\operatorname{var}[X]^{2}}}=\binom{2 \beta(1+\alpha)}{-2 \beta^{2}} .
$$

**Note (printed slip).** The opening sentence prints “The first two central moments are” before displaying 𝔼[X] = α/β and var[X] = α/β²; 𝔼[X] is the mean (first raw moment) and var[X] is the second central moment.

**Note (printed slip).** In the second row of H(μ₁, μ₂), differentiating μ₁²/(μ₂ − μ₁²) with respect to μ₂ is printed as −2μ₁²/(μ₂ − μ₁²)² = −2(𝔼[X])²/var[X]² = −2β²; omit the spurious factor of 2 throughout to read −μ₁²/(μ₂ − μ₁²)² = −(𝔼[X])²/var[X]² = −β².

**Note (addendum).** Mathematical completion: Requires support $x > 0$ and parameters $\alpha > 0, \beta > 0$ (`Definition (3.17 gamma distribution)`), with $\widehat{\sigma}^{2} > 0$ in finite samples (which holds with probability ${1}$ for $n \ge 2$ under any continuous distribution) and $\mathbb{E}[X^{4}] < \infty$ for semiparametric validity of `Result (11.7 parametric moment estimator limit)`. Completing the omitted evaluation under $X \sim \operatorname{Gamma}(\alpha, \beta)$, raw moments $\mathbb{E}[X^{k}] = \beta^{-k}\prod_{j=0}^{k-1}(\alpha + j)$ (`Result (3.17 gamma moments)`) give $\operatorname{var}[X] = \alpha / \beta^{2}$, $\operatorname{cov}(X, X^{2}) = 2\alpha(\alpha + 1) / \beta^{3}$, and $\operatorname{var}[X^{2}] = 2\alpha(\alpha + 1)(2\alpha + 3) / \beta^{4}$; substituting the corrected derivative $\boldsymbol{H} = (2\beta(1 + \alpha), -\beta^{2})^{\prime}$ yields the scale-free closed form $V_{\alpha} = \boldsymbol{H}^{\prime}\boldsymbol{V}\boldsymbol{H} = 4\alpha(\alpha + 1)^{2} - 8\alpha(\alpha + 1)^{2} + 2\alpha(\alpha + 1)(2\alpha + 3) = 2\alpha(\alpha + 1)$ (and analogously $V_{\beta} = \beta^{2}(2\alpha + 3) / \alpha$ for $\widehat{\beta} = \widehat{\mu}_{1}/(\widehat{\mu}_{2} - \widehat{\mu}_{1}^{2})$, strictly exceeding the Gamma MLE Cramér-Rao bound of Newey and McFadden (1994, Theorem 5.1) because $\log X$ is omitted from $(X, X^{2})$).

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 552-610; manuscript p. 234-235.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Example (11.8 log normal)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.2 transformed sample mean)

**Statement.**
**Example**: Log Normal. The density is $f\left(x \mid \theta, v^{2}\right)=\frac{1}{\sqrt{2 \pi v^{2}}} x^{-1} \exp \left(-(\log x-\theta)^{2} / 2 v^{2}\right)$. Moments of $X$ can be calculated and matched to find estimators of $\theta$ and $v^{2}$. A simpler (and preferred) method is use the property that $\log X \sim \mathrm{~N}\left(\theta, v^{2}\right)$. Hence the mean and variance are $\theta$ and $v^{2}$, so moment estimators are the sample mean and variance of $\log X$. Thus

$$
    \begin{aligned}
    \widehat{\theta} & =\frac{1}{n} \sum_{i=1}^{n} \log X_{i} \cr
    \widehat{v}^{2} & =\frac{1}{n-1} \sum_{i=1}^{n}\left(\log X_{i}-\widehat{\theta}\right)^{2} .
    \end{aligned}
$$

Using the wage data we find $\widehat{\theta}=3.2$ and $\widehat{v}^{2}=0.43$.

**Note (addendum).** Mathematical completion: Requires support $x > 0$, $v^{2} > 0$ (`Definition (3.22 lognormal distribution)`), and $n \ge 2$ for $\widehat{v}^{2}$. Matching the sample mean and variance of $\log X$ is preferred over matching raw moments of $X$ ($\mathbb{E}[X] = e^{\theta + v^{2}/2}$, $\mathbb{E}[X^{2}] = e^{2\theta + 2v^{2}}$ by `Result (3.22 lognormal moments)`) because $(\widehat{\theta}, \frac{n-1}{n}\widehat{v}^{2})$ coincides with the exact lognormal MLE and attains the Cramér-Rao lower bound $\operatorname{diag}(v^{2}, 2v^{4})$ (Newey and McFadden (1994, Theorem 5.1)), whereas raw-moment estimators depend on $X^{2}$ whose variance $e^{4\theta + 4v^{2}}(e^{4v^{2}} - 1)$ grows exponentially in $v^{2}$.

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 612-621; manuscript p. 235-236.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Example (11.8 scaled student t)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.5 central moments and sample analogs)

**Statement.**
**Example**: Scaled student t. $X$ has a scaled student t distribution if $T=(X-\theta) / v$ has a student $t$ distribution with degree of freedom parameter $r$. If $r>4$ the first four central moments of $X$ are

$$
    \begin{aligned}
    \mu & =\theta \cr
    \mu_{2} & =\frac{r}{r-2} v^{2} \cr
    \mu_{3} & =0 \cr
    \mu_{4} & =\frac{3 r^{2}}{(r-2)(r-4)} v^{4} .
    \end{aligned}
$$

Inverting and using the fact that $\mu_{4} \geq 3 \mu_{2}$ (for the student t distribution) we can find that

$$
    \begin{aligned}
    \theta & =\mu \cr
    v^{2} & =\frac{\mu_{4} \mu_{2}}{2 \mu_{4}-3 \mu_{2}^{2}} \cr
    r & =\frac{4 \mu_{4}-6 \mu_{2}^{2}}{\mu_{4}-3 \mu_{2}^{2}} .
    \end{aligned}
$$

To estimate the parameters ( $\theta, v^{2}, r$ ) we can use the first, second and fourth moments. Let $\bar{X}_{n}, \widehat{\sigma}^{2}$, and $\widehat{\mu}_{4}$ be the sample mean, variance, and centered fourth moment. We have the moment equations

$$
    \begin{aligned}
    \widehat{\theta} & =\bar{X}_{n} \cr
    \widehat{v}^{2} & =\frac{\widehat{\mu}_{4} \widehat{\sigma}^{2}}{2 \widehat{\mu}_{4}-3 \widehat{\sigma}^{4}} \cr
    \widehat{r} & =\frac{4 \widehat{\mu}_{4}-6 \widehat{\sigma}^{4}}{\widehat{\mu}_{4}-3 \widehat{\sigma}^{4}} .
    \end{aligned}
$$

Using the wage data we find $\widehat{\theta}=32, \widehat{v}^{2}=467$ and $\widehat{r}=4.55$. The point estimate for the degree of freedom parameter is only slightly above the threshold for a finite fourth moment.

**Note (printed slip).** The text prints “the first four central moments of X are” before listing μ = θ, μ₂, μ₃, and μ₄; the first entry μ = θ is the mean rather than a central moment, while μ₂, μ₃, and μ₄ are the second through fourth central moments.

**Note (printed slip).** Inverting the moments uses a condition printed as μ₄ ≥ 3μ₂; read μ₄ > 3μ₂² (or μ₄ ≥ 3μ₂²), matching the denominator μ₄ − 3μ₂² in the formula for r.

**Note (addendum).** Mathematical completion: Assumes scale $v > 0$ and $r > 4$ (`Definition (3.14 scaled Student t distribution)` and `Result (3.14 Student t moments)`). Writing the kurtosis $\kappa := \mu_{4}/\mu_{2}^{2} = \frac{3(r-2)}{r-4} = 3 + \frac{6}{r-4} > 3$ yields $r = 4 + \frac{6}{\kappa - 3} = \frac{4\mu_{4} - 6\mu_{2}^{2}}{\mu_{4} - 3\mu_{2}^{2}}$ and $v^{2} = \frac{r-2}{r}\mu_{2} = \frac{\mu_{4}\mu_{2}}{2\mu_{4} - 3\mu_{2}^{2}}$. In finite samples, $\widehat{r} > 4$ and $\widehat{v}^{2} > 0$ require sample excess kurtosis $\widehat{\mu}_{4} > 3\widehat{\sigma}^{4} > 0$ (which holds with probability tending to ${1}$ whenever $r > 4$). Crucially, while $r > 4$ ($\mathbb{E}[X^{4}] < \infty$) suffices for consistency $(\widehat{\theta}, \widehat{v}^{2}, \widehat{r}) \xrightarrow{p} (\theta, v^{2}, r)$ by Theorem 7.4 and Theorem 7.7, standard $\sqrt{n}$-asymptotic normality of $(\widehat{v}^{2}, \widehat{r})$ via `Result (11.7 parametric moment estimator limit)` requires $\operatorname{var}[X^{4}] < \infty$, i.e. $\mathbb{E}[X^{8}] < \infty \iff r > 8$ (so at a true value near $\widehat{r} = 4.55 \in (4, 8]$, $\widehat{\mu}_{4}$ and $\widehat{r}$ fail $\sqrt{n}$-normality and converge at the slower heavy-tailed rate $n^{1 - 4/r}$ to a non-Gaussian stable law).

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 623-654; manuscript p. 236.

---

### Example (11.8 fitted wage densities)

**Depends on:** Example (11.8 normal), Example (11.8 gamma), Example (11.8 log normal), Example (11.8 scaled student t)

**Statement.**
In Figure 11.2 we display the density functions implied by method of moments estimates using four distributions. Displayed are the densities N(32,834), Gamma(1.2,0.04), LogNormal(3.2,0.43), and t(32, 467, 4.55). The normal and t densities spill over into the negative $x$ axis. The gamma and log normal densities are highly skewed. The four estimated densities are, naturally, quite different from one another as the four models are quite distinct. Thus, to reiterate, any fitted model should be viewed as mis-specified. Some may be reasonable approximations, but some may not.

*[Figure 11.2: image not reproduced; see manuscript p. 237.]*

Figure 11.2: Parametric Models fit to Wage Data using Method of Moments

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 656-656, 664-666; manuscript p. 236-237.

---

### Example (11.9 mean and variance equations)

**Depends on:** Definition (11.9 moment equation estimator)

**Statement.**
For example, the mean and variance satisfy

$$
    \mathbb{E}\left[\begin{array}{c}
    (X-\mu)^{2}-\sigma^{2} \cr
    (X-\mu)
    \end{array}\right]=0 .
$$

We can set

$$
    m\left(x, \mu, \sigma^{2}\right)=\binom{(x-\mu)^{2}-\sigma^{2}}{(x-\mu)} .
$$

The population moment condition is

$$
    \mathbb{E}\left[m\left(X, \mu, \sigma^{2}\right)\right]=0 .
$$

The sample estimator of $\mathbb{E}\left[m\left(X, \mu, \sigma^{2}\right)\right]$ is

$$
    0=\bar{m}_{n}\left(\mu, \sigma^{2}\right)=\binom{\frac{1}{n} \sum_{i=1}^{n}\left(X_{i}-\mu\right)^{2}-\sigma^{2}}{\frac{1}{n} \sum_{i=1}^{n}\left(X_{i}-\mu\right)} .
$$

The estimators $\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)$ solve

$$
    0=\bar{m}_{n}\left(\widehat{\mu}, \widehat{\sigma}^{2}\right) .
$$

These are identical to the sample mean and variance.

**Note (printed slip).** The definition of the sample moment vector prints “0 = m̄ₙ(μ, σ²) = …”; omit the leading “0 =”, since m̄ₙ vanishes at the estimators (μ̂, σ̂²) in the next display rather than at the population parameters (μ, σ²).

**Note (addendum).** Mathematical completion: Well-posedness of $\mathbb{E}[m(X, \mu, \sigma^{2})]$ requires $\mathbb{E}[X^{2}] < \infty$, while Theorem 11.4 requires $\mathbb{E}\Vert m(X, \mu, \sigma^{2})\Vert^{2} < \infty \iff \mathbb{E}[X^{4}] < \infty$ and $\sigma^{2} > 0$ for interiority in $\mathbb{R} \times (0, \infty)$. The sample equations form a sequential two-step system that solves uniquely for every sample: $\frac{1}{n}\sum_{i=1}^{n}(X_{i} - \widehat{\mu}) = 0$ gives $\widehat{\mu} = \bar{X}_{n}$, and substituting $\widehat{\mu}$ into the first coordinate gives $\widehat{\sigma}^{2} = \frac{1}{n}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{2}$. Moreover, evaluating the transposed Jacobian $\boldsymbol{Q} = \mathbb{E}[\frac{\partial}{\partial(\mu, \sigma^{2})}m(X, \mu, \sigma^{2})^{\prime}]$ at the truth gives anti-diagonal $\boldsymbol{Q} = \bigl(\begin{smallmatrix} 0 & -1 \cr -1 & 0 \end{smallmatrix}\bigr)$ because the cross-derivative $\mathbb{E}[\frac{\partial}{\partial \mu}((X - \mu)^{2} - \sigma^{2})] = -2\mathbb{E}[X - \mu] = 0$ vanishes; by Newey and McFadden (1994, Theorem 6.1), first-step estimation of $\widehat{\mu}$ has zero first-order asymptotic effect on $\widehat{\sigma}^{2}$, recovering $\boldsymbol{Q}^{-1\prime}\Omega\boldsymbol{Q}^{-1} = \bigl(\begin{smallmatrix} \sigma^{2} & \mu_{3} \cr \mu_{3} & \mu_{4} - \sigma^{4} \end{smallmatrix}\bigr)$ and matching `Example (11.4 variance)`.

**Note.** Section 11.9 Moment Equations. Source passage: Ch_11/Ch_11.md, lines 687-720; manuscript p. 237-238.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Example (Section 11.11 Euler Equation)

**Depends on:** Definition (11.9 moment equation estimator), Theorem 11.4, Definition (11.10 plug-in moment covariance estimator)

**Statement.**
The following is a simplified version of a classic economic model which leads to a nonlinear moment equation.

Take a consumer who consumes $C_{t}$ in period $t$ and $C_{t+1}$ in period $t+1$. Their utility is

$$
    U\left(C_{t}, C_{t+1}\right)=u\left(C_{t}\right)+\frac{1}{\beta} u\left(C_{t+1}\right)
$$

for some utility function $u(c)$ and some discount factor $\beta$. The consumer has the budget constraint

$$
    C_{t}+\frac{C_{t+1}}{R_{t+1}} \leq W_{t}
$$

where $W_{t}$ is their endowment and $R_{t+1}=1+r_{t+1}$ is the uncertain return on investment.

The expected utility from consumption of $C_{t}$ in period $t$ is

$$
    U^{*}\left(C_{t}\right)=\mathbb{E}\left[u\left(C_{t}\right)+\frac{1}{\beta} u\left(\left(W_{t}-C_{t}\right)\left(R_{t+1}\right)\right)\right]
$$

where we have substituted the budget constraint for the second period. The first order condition for selection of $C_{t}$ is

$$
    0=u^{\prime}\left(C_{t}\right)-\mathbb{E}\left[\frac{R_{t+1}}{\beta} u^{\prime}\left(C_{t+1}\right)\right] .
$$

Suppose that the consumer's utility function is constant relative risk aversion $u(c)=c^{1-\alpha} /(1-\alpha)$. Then $u^{\prime}(c)=c^{-\alpha}$ and the above equation is

$$
    0=C_{t}^{-\alpha}-\mathbb{E}\left[\frac{R_{t+1}}{\beta} C_{t+1}^{-\alpha}\right]
$$

which can be rearranged as

$$
    \mathbb{E}\left[R_{t+1}\left(\frac{C_{t+1}}{C_{t}}\right)^{-\alpha}-\beta\right]=0
$$

since $C_{t}$ is treated as known (as it is selected by the consumer at time $t$ ).

For simplicity suppose that $\beta$ is known. Then the equation is the expectation of a nonlinear equation of consumption growth $C_{t+1} / C_{t}$, the return on investment $R_{t+1}$, and the risk aversion parameter $\alpha$.

We can put this in the method of moments framework by defining

$$
    m\left(R_{t+1}, C_{t+1}, C_{t}, \alpha\right)=R_{t+1}\left(\frac{C_{t+1}}{C_{t}}\right)^{-\alpha}-\beta .
$$

The population parameter satisfies

$$
    \mathbb{E}\left[m\left(R_{t+1}, C_{t+1}, C_{t}, \alpha\right)\right]=0 .
$$

The sample estimator of $\mathbb{E}[m(X, \alpha)]$ is

$$
    \bar{m}_{n}(\alpha)=\frac{1}{n} \sum_{t=1}^{n} R_{t+1}\left(\frac{C_{t+1}}{C_{t}}\right)^{-\alpha}-\beta .
$$

The estimator $\widehat{\alpha}$ solves

$$
    \bar{m}_{n}(\widehat{\alpha})=0 .
$$

The solution is found numerically. The function $\bar{m}_{n}(\alpha)$ tends to be monotonic in $\alpha$ so there is a unique solution $\widehat{\alpha}$.

The asymptotic distribution of the method of moments estimator is

$$
    \sqrt{n}(\widehat{\alpha}-\alpha) \underset{d}{\longrightarrow} \mathrm{~N}(0, V)
$$

$$
    V=\frac{\operatorname{var}\left[R_{t+1}\left(\frac{C_{t+1}}{C_{t}}\right)^{-\alpha}-\beta\right]}{\left(\mathbb{E}\left[R_{t+1}\left(\frac{C_{t+1}}{C_{t}}\right)^{-\alpha} \log \left(\frac{C_{t+1}}{C_{t}}\right)\right]\right)^{2}} .
$$

The asymptotic variance can be estimated by

$$
    \widehat{V}=\frac{\frac{1}{n} \sum_{t=1}^{n}\left(R_{t+1}\left(\frac{C_{t+1}}{C_{t}}\right)^{-\widehat{\alpha}}-\frac{1}{n} \sum_{t=1}^{n} R_{t+1}\left(\frac{C_{t+1}}{C_{t}}\right)^{-\widehat{\alpha}}\right)^{2}}{\left(\frac{1}{n} \sum_{t=1}^{n} R_{t+1}\left(\frac{C_{t+1}}{C_{t}}\right)^{-\widehat{\alpha}} \log \left(\frac{C_{t+1}}{C_{t}}\right)\right)^{2}} .
$$

**Note (addendum).** Mathematical completion: Requires $C_{t} > 0$, $C_{t+1} > 0$, $R_{t+1} > 0$ a.s., and $\beta > 0$ (at $\alpha = 1$, CRRA utility is interpreted by its limit $u(c) = \log c$, preserving $u^{\prime}(c) = c^{-1} = c^{-\alpha}$ so $m(X, \alpha)$ is $C^{\infty}$ in $\alpha \in \mathbb{R}$; cf. Hansen and Singleton (1982) and `hansen_2022_econometrics :: Definition (13.27 conditional moment equation model)`). Deriving the Euler equation assumes an interior optimum $C_{t} \in (0, W_{t})$ with integrable dominance (Newey and McFadden (1994, Lemma 3.6)) to differentiate under the period-$t$ conditional expectation $\mathbb{E}_{t}[\cdot]$, after which the Law of Iterated Expectations (Theorem 4.13) yields the unconditional moment $\mathbb{E}[R_{t+1}(C_{t+1}/C_{t})^{-\alpha} - \beta] = 0$. Regarding global monotonicity of $\bar{m}_{n}(\alpha)$: $\bar{m}_{n}^{\prime}(\alpha) = -\frac{1}{n}\sum_{t=1}^{n}R_{t+1}(C_{t+1}/C_{t})^{-\alpha}\log(C_{t+1}/C_{t})$ and $\bar{m}_{n}^{\prime\prime}(\alpha) = \frac{1}{n}\sum_{t=1}^{n}R_{t+1}(C_{t+1}/C_{t})^{-\alpha}[\log(C_{t+1}/C_{t})]^{2} \ge 0$, so $\bar{m}_{n}$ is globally strictly decreasing (with unique root on $\mathbb{R}$) if $C_{t+1}/C_{t} > 1$ for all $t$, whereas if $C_{t+1}/C_{t}$ takes values both $> 1$ and $< 1$ then $\lim_{\alpha \to \pm\infty}\bar{m}_{n}(\alpha) = +\infty$ so $\bar{m}_{n}$ is U-shaped strictly convex rather than globally monotonic, requiring restriction to a compact interval $B$ on which $\alpha_{0}$ is uniquely identified and $Q = -\mathbb{E}[R_{t+1}(C_{t+1}/C_{t})^{-\alpha_{0}}\log(C_{t+1}/C_{t})] \ne 0$ (Newey and McFadden (1994, Theorem 3.4)). Finally, Theorem 11.4 assumes i.i.d. draws $(R_{t+1}, C_{t+1}/C_{t})$ (in time series, rational-expectations Euler errors form a martingale difference sequence $\mathbb{E}_{t}[m_{t+1}(\alpha_{0})] = 0$ with zero autocorrelation, so Hall and Heyde (1980, Theorem 3.2) delivers the identical asymptotic variance $V = \Omega / Q^{2}$ under stationary ergodicity), and when $\bar{m}_{n}(\widehat{\alpha}) = 0$ the sample mean subtracted in the numerator of $\widehat{V}$ equals $\beta$, matching $\widehat{\Omega}$.

**Note.** Section 11.11 Example: Euler Equation. Source passage: Ch_11/Ch_11.md, lines 787-871; manuscript p. 239-240.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Hansen, Lars Peter and Kenneth J. Singleton (1982): “Generalized instrumental variables estimation of nonlinear rational expectations models,” *Econometrica*, 50, 1269-1286. · [DOI 10.2307/1911873](https://doi.org/10.2307/1911873) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Example (11.12 wage empirical distribution)

**Depends on:** Definition (11.12 empirical distribution function)

**Statement.**
To illustrate, Figure 11.3(a) displays the empirical distribution function of the 20-observation sample from Table 6.1. You can see that it is a step function with each step of height 1/20. Each line segment takes the half open form $[a, b)$. The steps occur at the sample values, which are marked on the x-axis with with the crosses "X".

*[Figure 11.3: image not reproduced; see manuscript p. 242.]*

(a) Empirical Distribution Function

(b) Empirical Quantile Function

Figure 11.3: Empirical Distribution and Quantile Functions

**Note.** Section 11.12 Empirical Distribution Function. Source passage: Ch_11/Ch_11.md, lines 893-893, 916-922; manuscript p. 241-242.

---

### Example (11.13 empirical wage quantiles)

**Depends on:** Theorem 11.6, Example (11.12 wage empirical distribution)

**Statement.**
To illustrate, consider estimation of the median wage from the dataset reported in Table 6.1. In this example, $n=20$ and $\alpha=0.5$. Thus $n \alpha=10$ is an integer. The $10^{t h}$ order statistic for the wage (the $10^{t h}$ smallest observed wage) is $\mathit{wage}_{(10)}=23.08$. This is the empirical median $\widehat{q}(0.5)=23.08$. To estimate the 0.66 quantile of this distribution, $n \alpha=13.2$, so we round up to 14 . The $14^{t h}$ order statistic (and empirical 0.66 quantile) is $\widehat{q}(0.66)=31.73$.

Figure 11.3(b) displays the empirical quantile function of the 20-observation sample from Figure 11.3(a). It is a step function with steps at 1/20, 2/20, etc. The height of the function at each step is the associated order statistic.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 934-936; manuscript p. 242.

---

### Example (11.13 median log wage)

**Depends on:** Example (11.13 empirical wage quantiles), Result (11.13 quantile equivariance)

**Statement.**
To illustrate with our empirical example, the log of the median wage is $\log (\widehat{q}(0.5))=\log (23.08)=3.14$. This equals the $10^{t h}$ order statistic of the log(wage) observations. The two are identical because of the equivariance property.

**Note (addendum).** Mathematical completion: Requires positive observations $X_{i} > 0$ and relies specifically on the Type 1 order-statistic median $\widehat{q}^{1}(0.5) = X_{(10)}$ (Theorem 11.6); for the interpolated Type 2/5/7 median $\frac{1}{2}(X_{(10)} + X_{(11)})$ of `Example (11.13 wage quantile interpolation)`, strict concavity of $\log$ (Theorem 2.9) gives $\log(\frac{1}{2}(X_{(10)} + X_{(11)})) > \frac{1}{2}(\log X_{(10)} + \log X_{(11)})$ whenever $X_{(10)} \ne X_{(11)}$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 940-940; manuscript p. 242.

---

### Example (11.13 wage quantile interpolation)

**Depends on:** Definition (11.13 quantile estimator types), Example (11.13 empirical wage quantiles)

**Statement.**
To illustrate, consider again estimation of the median wage from Table 6.1. The $10^{t h}$ and $11^{t h}$ order statistics are 23.08 and 24.04, respectively, and $n \alpha=10$ is an integer, so the empirical quantile interval for the median is [23.08,24.04]. The point estimates are $\widehat{q}^{1}(0.5)=23.08$ and $\widehat{q}^{2}(0.5)=\widehat{q}^{5}(0.5)=\widehat{q}^{7}(0.5)=23.56$.

Consider the 0.66 quantile. The point estimates are $\widehat{q}^{1}(0.66)=\widehat{q}^{2}(0.66)=31.73, \widehat{q}^{5}(0.66)=31.15$, and $\hat{q}^{7}(0.66)=30.85$. Note that the latter two are smaller than the empirical quantile 31.73.

The differences can be greatest at the extreme quantiles. Consider the 0.95 quantile. The empirical quantile is the $19^{t h}$ order statistic $\widehat{q}^{1}(0.95)=43.08$. $\widehat{q}^{2}(0.95)=\widehat{q}^{5}(0.95)=48.85$ is average of the $19^{t h}$ and $20^{t h}$ order statistics, and $\widehat{q}^{7}(0.95)=43.65$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 966-970; manuscript p. 243.
