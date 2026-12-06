[Probability and Statistics: records](../README.md) / [`examples_ch11`](../examples_ch11.md) / part 1 of 2

### Example (11.2 wage and education means)

**Depends on:** Result (11.2 multivariate sample mean inference)

**Statement.**
To illustrate, the sample mean and covariance matrix of wages and education are

$$
    \begin{array}{r}
    \widehat{\mu} _ {\text {wage }}=31.9 \cr
    \widehat{\mu} _ {\text {education }}=14.0 \cr
    \widehat{\Sigma}=\left[\begin{array}{cc}
    834 & 35 \cr
    35 & 7.2
    \end{array}\right] .
    \end{array}
$$

The standard errors for the two mean estimates are

$$
    \begin{aligned}
    s\left(\widehat{\mu} _ {\text {wage }}\right) & =\sqrt{834 / 529}=1.3 \cr
    s\left(\widehat{\mu} _ {\text {education }}\right) & =\sqrt{7.2 / 529}=0.1 .
    \end{aligned}
$$

**Note.** The sample in Section 11.1 consists of 529 married white male wage earners with 20 years of potential work experience. Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 58-78; manuscript p. 226.

---

### Example (11.3 hourly wage moments)

**Depends on:** Definition (11.3 sample raw moment), Result (11.3 asymptotic variance of a raw moment)

**Statement.**
To illustrate, Table 11.1 displays the estimated moments of the hourly wage, expressed in units of &#8203;\$100. Moments 1 through 4 are reported in the first column. Standard errors are reported in the second column.

Table 11.1: Moments of Hourly Wage (in &#8203;\$100)

| Moment | $\widehat{\mu} _ {m}^{\prime}$ | $s\left(\widehat{\mu} _ {m}^{\prime}\right)$ | $\widehat{\mu} _ {m}$ | $s\left(\widehat{\mu} _ {m}\right)$ |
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
    \beta=\exp (𝔼[\log (X)]) .
$$

In this case $h(\theta)=\exp (\theta)$. The plug-in-estimator equals

$$
    \begin{aligned}
    & \widehat{\beta}=\exp (\widehat{\theta}) \cr
    & \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} \log \left(X _ {i}\right) .
    \end{aligned}
$$

Since $H=\exp (\theta)=\beta$ the asymptotic variance of $\widehat{\beta}$ is

$$
    \begin{aligned}
    V _ {\beta} & =\beta^{2} \sigma _ {\theta}^{2} \cr
    \sigma _ {\theta}^{2} & =𝔼[\log (X)-𝔼[\log (X)]]^{2} .
    \end{aligned}
$$

An estimator of the asymptotic variance is

$$
    \begin{aligned}
    \widehat{V} _ {\beta} & =\widehat{\beta}^{2} \widehat{\sigma} _ {\theta}^{2} \cr
    \widehat{\sigma} _ {\theta}^{2} & =\frac{1}{n-1} \sum _ {i=1}^{n}\left(\log \left(X _ {i}\right)-\widehat{\theta}\right)^{2} .
    \end{aligned}
$$

In our sample the estimated geometric mean of wages is $\widehat{\beta}=24.9$. It's standard error is $s(\widehat{\beta})=$ $\sqrt{n^{-1} \widehat{\beta}^{2} \widehat{\sigma} _ {\theta}^{2}}=24.9 \times 0.66 / \sqrt{529}=0.7$.

**Note (printed slip).** The asymptotic variance component is printed as σ²_θ = 𝔼[log(X) − 𝔼[log(X)]]², placing the square outside the expectation; read σ²_θ = 𝔼[(log(X) − 𝔼[log(X)])²].

**Note (addendum).** Mathematical completion: Well-posedness of $\beta = \exp(𝔼[\log X])$ and $\widehat{\beta}$ requires $ℙ[X \gt 0] = 1$ and $𝔼\vert\log X\vert \lt \infty$ (cf. `Definition (6.7 geometric mean)`); valid asymptotic normality $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, \beta^{2}\sigma _ {\theta}^{2})$ and consistency $\widehat{V} _ {\beta} \xrightarrow{p} V _ {\beta}$ via `Result (11.4 smooth function inference)` require i.i.d. observations $X _ {1}, \dots, X _ {n} \gt 0$ almost surely with $𝔼[(\log X)^{2}] \lt \infty$ and $n \ge 2$ (note that $ℙ[X \gt 0] = 1$ and $𝔼[X^{2}] \lt \infty$ do not by themselves imply $𝔼[(\log X)^{2}] \lt \infty$ near ${0}$, as shown by density $f(x) \propto x^{-1}(-\log x)^{-3}\mathbb{1} _ {(0, 1/2)}(x){}$).

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 161-194; manuscript p. 227-228.

---

### Example (11.4 ratio of means)

**Depends on:** Result (11.4 smooth function inference), Example (11.2 wage and education means)

**Statement.**
**Example**: Ratio of Means. Take a pair of random variables $(Y, X)$ with means $\left(\mu _ {Y}, \mu _ {X}\right)$. If $\mu _ {X}\gt0$ the ratio of their means is

$$
    \beta=\frac{\mu _ {Y}}{\mu _ {X}} .
$$

In this case $h\left(\mu _ {Y}, \mu _ {X}\right)=\mu _ {Y} / \mu _ {X}$. The plug-in-estimator equals

$$
    \begin{aligned}
    \widehat{\mu} _ {Y} & =\bar{Y} _ {n} \cr
    \widehat{\mu} _ {X} & =\bar{X} _ {n} \cr
    \widehat{\beta} & =\frac{\widehat{\mu} _ {Y}}{\widehat{\mu} _ {X}} .
    \end{aligned}
$$

We calculate

$$
    𝑯(u)=\binom{\frac{\partial}{\partial u _ {1}} \frac{u _ {1}}{u _ {2}}}{\frac{\partial}{\partial u _ {2}} \frac{u _ {1}}{u _ {2}}}=\binom{\frac{1}{u _ {2}}}{-\frac{u _ {1}}{u _ {2}^{2}}} .
$$

Evaluated at the true values this is

$$
    𝑯=\binom{\frac{1}{\mu _ {X}}}{-\frac{\mu _ {Y}}{\mu _ {X}^{2}}} .
$$

Notice that

$$
    𝑽 _ {Y, X}=\left(\begin{array}{cc}
    \sigma _ {Y}^{2} & \sigma _ {Y X} \cr
    \sigma _ {Y X} & \sigma _ {X}^{2}
    \end{array}\right) .
$$

The asymptotic variance of $\widehat{\beta}$ is therefore

$$
    V _ {\beta}=𝑯^{\prime} 𝑽 _ {Y, X} 𝑯=\frac{\sigma _ {Y}^{2}}{\mu _ {X}^{2}}-2 \frac{\sigma _ {Y X} \mu _ {Y}}{\mu _ {X}^{3}}+\frac{\sigma _ {X}^{2} \mu _ {Y}^{2}}{\mu _ {X}^{4}} .
$$

An estimator is

$$
    \widehat{V} _ {\beta}=\frac{s _ {Y}^{2}}{\widehat{\mu} _ {X}^{2}}-2 \frac{s _ {X Y} \widehat{\mu} _ {Y}}{\widehat{\mu} _ {X}^{3}}+\frac{s _ {X}^{2} \widehat{\mu} _ {Y}^{2}}{\widehat{\mu} _ {X}^{4}} .
$$

For example, let $\beta$ be the ratio of the mean wage to mean years of education. The sample estimate is $\widehat{\beta}=31.9 / 14.0=2.23$. The estimated variance is

$$
    \widehat{V} _ {\beta}=\frac{834}{14^{2}}-2 \frac{35 \times 31.9}{14^{3}}+\frac{7.2 \times 31.9^{2}}{14^{4}}=3.6 .
$$

The standard error is

$$
    s(\widehat{\beta})=\sqrt{\frac{\widehat{V} _ {\beta}}{n}}=\sqrt{\frac{3.6}{529}}=0.08 .
$$

**Note (printed slip).** The wage-to-education ratio is printed as β̂ = 31.9 / 14.0 = 2.23; the displayed quotient equals approximately 2.28.

**Note (addendum).** Mathematical completion: Requires i.i.d. pairs $(Y _ {i}, X _ {i})$ ($n \ge 2$) with $𝔼[Y^{2}] \lt \infty$, $𝔼[X^{2}] \lt \infty$, and $\mu _ {X} \ne 0$ ($h(u _ {1}, u _ {2}) = u _ {1}/u _ {2}$ is $C^{\infty}$ on the open set $\lbrace u \in ℝ^{2} : u _ {2} \ne 0\rbrace$, so $\mu _ {X} \gt 0$ relaxes to $\mu _ {X} \ne 0$). In finite samples $\widehat{\mu} _ {X} = \bar{X} _ {n}$ can vanish with positive probability (so $𝔼\vert\widehat{\beta}\vert$ need not exist, e.g. under bivariate Gaussian $(Y, X)$ by Theorem 5.24), whereas $ℙ[\bar{X} _ {n} \ne 0] \to 1$ by Theorem 7.4 since $\mu _ {X} \ne 0$, justifying `Result (11.4 smooth function inference)` (whereas if $\mu _ {X} = 0$, $\widehat{\beta}$ converges to a non-Gaussian Cauchy-type ratio as in `hansen_2022_econometrics :: Result (12.35 asymptotic distribution of IV and t-statistic under identification failure)`). Note also the influence-function identity $V _ {\beta} = \mu _ {X}^{-2}\mathop{\mathrm{var}}\nolimits[Y - \beta X] \ge 0$ and its sample counterpart $\widehat{V} _ {\beta} = \widehat{\mu} _ {X}^{-2}\frac{1}{n-1}\sum _ {i=1}^{n}((Y _ {i} - \bar{Y} _ {n}) - \widehat{\beta}(X _ {i} - \bar{X} _ {n}))^{2} \ge 0$ on $\lbrace\widehat{\mu} _ {X} \ne 0\rbrace$ (matching the scalar indirect least squares / Wald ratio in `hansen_2022_econometrics :: Definition (12.11 Wald estimator)`).

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 196-255; manuscript p. 228-229.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (11.4 variance)

**Depends on:** Result (11.4 smooth function inference)

**Statement.**
**Example**: Variance. The variance of $X$ is $\sigma^{2}=𝔼\left[X^{2}\right]-(𝔼[X])^{2}$. We can set $g(X)=\left(X, X^{2}\right)^{\prime}$ and $h\left(\mu _ {1}, \mu _ {2}\right)=$ $\mu _ {2}-\mu _ {1}^{2}$. The plug-in-estimator of $\sigma^{2}$ equals

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i}\right)^{2} .
$$

We calculate

$$
    𝑯(u)=\binom{\frac{\partial}{\partial u _ {1}}\left(u _ {2}-u _ {1}^{2}\right)}{\frac{\partial}{\partial u _ {2}}\left(u _ {2}-u _ {1}^{2}\right)}=\binom{-2 u _ {1}}{1} .
$$

Evaluated at the true values this is

$$
    𝑯=\binom{-2 𝔼[X]}{1} .
$$

Notice that

$$
    𝑽 _ {\theta}=\left(\begin{array}{cc}
    \mathop{\mathrm{var}}\nolimits[X] & \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) \cr
    \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) & \mathop{\mathrm{var}}\nolimits\left[X^{2}\right]
    \end{array}\right) .
$$

The asymptotic variance of $\widehat{\sigma}^{2}$ is therefore

$$
    V _ {\sigma^{2}}=𝑯^{\prime} 𝑽 _ {\theta} 𝑯=\mathop{\mathrm{var}}\nolimits\left[X^{2}\right]-4 \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) 𝔼[X]+4 \mathop{\mathrm{var}}\nolimits[X] (𝔼[X])^{2}
$$

which simplifies to

$$
    V _ {\sigma^{2}}=\mathop{\mathrm{var}}\nolimits\left[(X-𝔼[X])^{2}\right] .
$$

There are two ways to make this simplification. One is to expand out the second expression and verify that the two are the same. But it is hard to go the reverse direction to see the simplification. The second way is to appeal to invariance. The variance $\sigma^{2}$ is invariant to the mean $𝔼[X]$. So is the sample variance $\widehat{\sigma}^{2}$. Consequently the variance of the sample variance must be invariant to the mean $𝔼[X]$ and without loss of generality can be set to zero, which produces the simplified expression (if we are careful to recenter $X$ at $X-𝔼[X]$ ).

The estimator of the variance is

$$
    \widehat{V} _ {\sigma^{2}}=\frac{1}{n} \sum _ {i=1}^{n}\left(\left(X _ {i}-\bar{X} _ {n}\right)^{2}-\widehat{\sigma}^{2}\right)^{2} .
$$

The standard error is $s\left(\widehat{\sigma}^{2}\right)=\sqrt{n^{-1} \widehat{V} _ {\sigma^{2}}}$.

Take, for example, the variance of the wage distribution. The point estimate is $\widehat{\sigma}^{2}=834$. The estimate of the variance of $\left(X-\bar{X} _ {n}\right)^{2}$ is $\widehat{V} _ {\sigma^{2}}=3011^{2}$. The standard error for $\widehat{\sigma}^{2}$ is

$$
    s\left(\widehat{\sigma}^{2}\right)=\sqrt{\frac{\widehat{V} _ {\sigma^{2}}}{n}}=\frac{3011}{\sqrt{529}}=131 .
$$

**Note (addendum).** Mathematical completion: Applying `Result (11.4 smooth function inference)` to $g(X) = (X, X^{2})^{\prime}$ requires i.i.d. $X _ {1}, \dots, X _ {n}$ with $𝔼[X^{4}] \lt \infty$ (cf. van der Vaart (1998, Example 3.2); note also that the unbiased estimator $s^{2} = \frac{n}{n-1}\widehat{\sigma}^{2}$ of Theorem 6.9 satisfies $\sqrt{n}(s^{2} - \widehat{\sigma}^{2}) = \frac{1}{\sqrt{n}}s^{2} \xrightarrow{p} 0$, so $s^{2}$ has the identical normal limit). For the omitted algebraic simplification with $\mu = 𝔼[X]$, shifting by the constant $\mu^{2}$ leaves variance unchanged, giving directly $\mathop{\mathrm{var}}\nolimits[(X - \mu)^{2}] = \mathop{\mathrm{var}}\nolimits[X^{2} - 2\mu X + \mu^{2}] = \mathop{\mathrm{var}}\nolimits[X^{2} - 2\mu X] = \mathop{\mathrm{var}}\nolimits[X^{2}] - 4\mu\mathop{\mathrm{cov}}\nolimits(X, X^{2}) + 4\mu^{2}\mathop{\mathrm{var}}\nolimits[X] = V _ {\sigma^{2}} = \mu _ {4} - \sigma^{4}$; equivalently, setting $\widetilde{X} _ {i} := X _ {i} - \mu$ gives $X _ {i} - \bar{X} _ {n} = \widetilde{X} _ {i} - \bar{\widetilde{X}} _ {n}$ identically for every sample, so $\widehat{\sigma}^{2}$ has the exact same finite-sample law under $X$ as under $\widetilde{X}$ (where $𝔼[\widetilde{X}] = 0$). Finally, to prove consistency $\widehat{V} _ {\sigma^{2}} \xrightarrow{p} V _ {\sigma^{2}}$, note $\widehat{V} _ {\sigma^{2}} = \frac{1}{n}\sum _ {i=1}^{n}((X _ {i} - \bar{X} _ {n})^{2} - \widehat{\sigma}^{2})^{2} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{4} - (\widehat{\sigma}^{2})^{2} \ge 0$; substituting $X _ {i} - \bar{X} _ {n} = \widetilde{X} _ {i} - \bar{\widetilde{X}} _ {n}$ yields $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{4} = \sum _ {k=0}^{4}\binom{4}{k}(-\bar{\widetilde{X}} _ {n})^{4-k}(\frac{1}{n}\sum _ {i=1}^{n}\widetilde{X} _ {i}^{k}) \xrightarrow{p} 𝔼[\widetilde{X}^{4}] = \mu _ {4}$ by Theorem 7.4 and Theorem 7.7 since $\bar{\widetilde{X}} _ {n} \xrightarrow{p} 0$ and $𝔼\vert\widetilde{X}\vert^{4} \le 8(𝔼[X^{4}] + \mu^{4}) \lt \infty$.

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 257-310; manuscript p. 229.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (11.5 hourly wage central moments)

**Depends on:** Definition (11.5 central moments and sample analogs), Result (11.5 central moment variance), Example (11.3 hourly wage moments)

**Statement.**
To illustrate, Table 11.1 displays the estimated central moments of the hourly wage, expressed in units of &#8203;\$100 for scaling. Central moments 1 through 4 are reported in the third column, with standard errors in final column. The standard errors are reasonably small relative to the estimates, indicating precision.

**Note (printed slip).** The text prints “Central moments 1 through 4 are reported in the third column”; in Table 11.1, row 1 of the μ̂ₘ column reports the sample mean (0.32) rather than the first central moment (which is zero), and rows 2–4 report central moments.

**Note.** Table 11.1 is reproduced with the Section 11.3 hourly wage moments example. Section 11.5 Central Moments. Source passage: Ch_11/Ch_11.md, lines 416-416; manuscript p. 231.

---

### Example (11.6 tilted auxiliary density)

**Depends on:** none

**Statement.**
To illustrate, Figure 11.1(a) displays an example density $f(x)=(3 / 4)\left(1-x^{2}\right)$ on [-1, 1] with auxiliary density $f _ {\mu}(x)=f(x)(1+x)$. We can see how the auxiliary density is a tilted version of the original density $f(x)$.

Let $𝔼 _ {\mu}$ denote expectation with respect to the auxiliary density. Since $\int _ {𝒳} x f(x) d x=0$ and $\int _ {𝒳} x^{2} f(x) d x=$ $\sigma^{2}$, we find

$$
    𝔼 _ {\mu}[X]=\int _ {𝒳} x f _ {\mu}(x) d x=\int _ {𝒳} x f(x) d x+\int _ {𝒳} x^{2} f(x) d x \mu / \sigma^{2}=\mu .
$$

Thus the auxiliary density has expectation $\mu$. In Figure 11.1(a), the mean of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, since the density has been tilted to the right. You can also show that the auxiliary density has a finite variance.

*[Figure 11.1: image not reproduced; see manuscript p. 233.]*

(a) True and Auxiliary Densities

(b) Space of Distribution Functions

Figure 11.1: Best Unbiased Estimation

**Note (addendum).** Mathematical completion: For $f(x) = \frac{3}{4}(1 - x^{2})$ on $𝒳 = [-1, 1]$, we have $\int _ {-1}^{1}f(x)\thinspace dx = 1$, $𝔼[X] = 0$, and $\sigma^{2} = \int _ {-1}^{1}\frac{3}{4}x^{2}(1 - x^{2})\thinspace dx = \frac{1}{5}$, so the tilted family (11.2) is $f _ {\mu}(x) = f(x)(1 + 5\mu x)$. Nonnegativity $1 + 5\mu x \ge 0$ for all $x \in [-1, 1]$ holds for $\mu \in [-1/5, 1/5]$ (with open interior $B = (-1/5, 1/5)$ around $\mu _ {0} = 0$ ensuring strict positivity $1 + 5\mu x \gt 0$ on $(-1, 1)$ and constant support $[-1, 1]$), and the plotted curve $f _ {\mu}(x) = f(x)(1 + x)$ corresponds to the upper boundary value $\mu = \sigma^{2} = 1/5$. Because $𝒳 = [-1, 1]$ is bounded, every $f _ {\mu}$ has finite variance $\mathop{\mathrm{var}}\nolimits _ {\mu}[X] = \int _ {-1}^{1}x^{2}f(x)(1 + 5\mu x)\thinspace dx - \mu^{2} = \frac{1}{5} - \mu^{2} \lt \infty$ (since $x^{3}f(x)$ is odd on $[-1, 1]$).

**Note.** In Section 11.6 the support is denoted by script X, σ² is the variance under f, and the subscript μ identifies expectation under the tilted density. Section 11.6 Best Unbiased Estimation. Source passage: Ch_11/Ch_11.md, lines 448-456, 468-474; manuscript p. 232-233.

---

### Example (11.8 exponential)

**Depends on:** Procedure (11.7 parametric method of moments), Result (11.2 multivariate sample mean inference)

**Statement.**
**Example**: Exponential. The density is $f(x \mid \lambda)=\frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right)$. In this model $\lambda=𝔼[X]$. The expected value $𝔼[X]$ is estimated by the sample mean $\bar{X} _ {n}$. The unknown $\lambda$ is then estimated by matching the moment equation, e.g.

$$
    \widehat{\lambda}=\bar{X} _ {n} .
$$

In this case we have the simple solution $\widehat{\lambda}=\bar{X} _ {n}$.

In this example we have the immediate answer for the asymptotic distribution

$$
    \sqrt{n}(\widehat{\lambda}-\lambda) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \sigma _ {X}^{2}\right) .
$$

Given the exponential assumption, we can write the variance as $\sigma _ {X}^{2}=\lambda^{2}$ if desired. Estimators for the asymptotic variance include $\widehat{\sigma} _ {X}^{2}$ and $\widehat{\lambda}^{2}=\bar{X} _ {n}^{2}$ (the second is valid due to the parametric assumption).

**Note (addendum).** Mathematical completion: The exponential density (`Definition (3.9 exponential distribution)`) requires support $x \gt 0$ (or $x \ge 0$) and parameter ${\lambda \gt 0}$. For any i.i.d. distribution with $𝔼[X^{2}] \lt \infty$, $\widehat{\lambda} = \bar{X} _ {n}$ estimates $𝔼[X]$ with $\sqrt{n}(\bar{X} _ {n} - 𝔼[X]) \xrightarrow{d} \mathrm{N}(0, \mathop{\mathrm{var}}\nolimits[X])$ and $\widehat{\sigma} _ {X}^{2} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[X]$ remains consistent even under distributional misspecification (cf. Theorem 10.16), whereas $\widehat{\lambda}^{2} = \bar{X} _ {n}^{2} \xrightarrow{p} (𝔼[X])^{2}$ by Theorem 7.4 and Theorem 7.7 is consistent for $\sigma _ {X}^{2}$ if and only if $\mathop{\mathrm{var}}\nolimits[X] = (𝔼[X])^{2}$ (as holds under $X \sim \mathop{\mathrm{Exponential}}\nolimits(\lambda)$, where $\widehat{\lambda} = \bar{X} _ {n}$ also coincides with the exact MLE and attains the Cramér-Rao bound $\lambda^{2}$).

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 534-548; manuscript p. 234.

---

### Example (11.8 normal)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.2 multivariate sample mean), Definition (11.5 central moments and sample analogs)

**Statement.**
**Example**: $\mathrm{N}\left(\mu, \sigma^{2}\right)$. The mean and variance are $\mu$ and $\sigma^{2}$. The estimators are $\widehat{\mu}=\bar{X} _ {n}$ and $\widehat{\sigma}^{2}$.

**Note (addendum).** Mathematical completion: Requires $(\mu, \sigma^{2}) \in ℝ \times (0, \infty)$ (`Definition 5.2`), with $\widehat{\sigma}^{2} \gt 0$ a.s. for $n \ge 2$ under i.i.d. sampling from $\mathrm{N}(\mu, \sigma^{2})$. Because $(X, X^{2})$ is the natural sufficient statistic of the Gaussian exponential family, $(\bar{X} _ {n}, \widehat{\sigma}^{2})$ coincides with the exact Gaussian MLE (`Theorem 10.1`) and attains the Cramér-Rao lower bound $\mathop{\mathrm{diag}}\nolimits(\sigma^{2}, 2\sigma^{4})$.

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 550-550; manuscript p. 234.

---

[Next part](part_02.md)
