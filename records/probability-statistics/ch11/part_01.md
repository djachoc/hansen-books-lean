[Probability and Statistics: records](../README.md) / [`ch11`](../ch11.md) / part 1 of 3

### Definition (11.1 semi-parametric estimation)

**Depends on:** none

**Statement.**
The method of moments allows for **semi-parametric** models. The term semi-parametric is used for estimation of finite-dimensional parameters when the distribution is not parametric. An example is estimation of the mean $\theta=𝔼[X]$ (which is a finite dimensional parameter) when the distribution of $X$ is unspecified.

**Note.** Section 11.1 Introduction. Source passage: Ch_11/Ch_11.md, lines 9-9; manuscript p. 225.

---

### Definition (11.1 nonparametric distribution)

**Depends on:** none

**Statement.**
A distribution is called **nonparametric** if it cannot be described by a finite list of parameters.

**Note.** Section 11.1 Introduction. Source passage: Ch_11/Ch_11.md, lines 10-10; manuscript p. 225.

---

### Definition (11.2 multivariate sample mean)

**Depends on:** none

**Statement.**
The multivariate expectation of the random vector $X$ is $\mu=𝔼[X]$. The analog estimator is

$$
    \widehat{\mu}=\bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} .
$$

**Note.** Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 16-20; manuscript p. 225.

---

### Result (11.2 multivariate sample mean inference)

**Depends on:** Definition (11.2 multivariate sample mean), Theorem 8.5

**Regime.** i.i.d. random vectors with finite covariance, inherited: Theorem 8.5.

**Delivers.** Multivariate normal limit, consistent covariance estimation and componentwise standard errors.

**Statement.**
The asymptotic distribution of $\widehat{\beta}$ is provided by Theorem 8.5:

$$
    \sqrt{n}(\widehat{\mu}-\mu) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)
$$

where $\Sigma=\mathop{\mathrm{var}}\nolimits[X]$.

The asymptotic covariance matrix $\Sigma$ is estimated by the sample covariance matrix

$$
    \widehat{\Sigma}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)\left(X _ {i}-\bar{X} _ {n}\right)^{\prime} .
$$

This estimator is consistent for $\Sigma: \widehat{\Sigma} \xrightarrow[p]{} \Sigma$. Standard errors for the elements of $\widehat{\mu}$ are square roots of the diagonal elements of $n^{-1} \widehat{\Sigma}$.

**Proof.** Not proved in source. The book says: “The asymptotic distribution of β̂ is provided by Theorem 8.5:”

**Note (printed slip).** The lead-in sentence prints “The asymptotic distribution of β̂ is provided by Theorem 8.5”; read μ̂, matching the estimator in the adjoining display.

**Note (addendum).** Mathematical completion (omitted proof of asymptotic normality and covariance consistency): Assume $X _ {1}, \dots, X _ {n} \in ℝ^{k}$ are i.i.d. Borel-measurable random vectors with $𝔼\Vert X\Vert^{2} \lt \infty$ (so $\mu = 𝔼[X] \in ℝ^{k}$ and $\Sigma = 𝔼[(X - \mu)(X - \mu)^{\prime}] \in ℝ^{k \times k}$ exist and are finite, with $\Sigma$ symmetric positive semidefinite) and $n \ge 2$ so $\widehat{\Sigma}$ is well-defined; when $\Sigma$ is singular, $\mathrm{N}(0, \Sigma)$ denotes the centered Gaussian law with characteristic function $t \mapsto \exp(-t^{\prime}\Sigma t / 2)$ (cf. `hansen_2022_econometrics :: Result (6.4 singular covariance in the CLT)`), while nondegenerate componentwise studentized inference additionally requires $\Sigma _ {jj} \gt 0$. (1) *Finite-sample properties*: By linearity of expectation and independence, $𝔼[\widehat{\mu}] = \mu$, $\mathop{\mathrm{var}}\nolimits[\widehat{\mu}] = n^{-1}\Sigma$, $v^{\prime}\widehat{\Sigma}v = \frac{1}{n-1}\sum _ {i=1}^{n}(v^{\prime}(X _ {i} - \bar{X} _ {n}))^{2} \ge 0$ for all $v \in ℝ^{k}$ (so $\widehat{\Sigma} _ {jj} \ge 0$ and $s(\widehat{\mu} _ {j}) = \sqrt{n^{-1}\widehat{\Sigma} _ {jj}} \in [0, \infty)$ is always real), and expanding $\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} = \sum _ {i=1}^{n}(X _ {i} - \mu)(X _ {i} - \mu)^{\prime} - n(\bar{X} _ {n} - \mu)(\bar{X} _ {n} - \mu)^{\prime}$ gives $𝔼[\widehat{\Sigma}] = \frac{1}{n-1}(n\Sigma - n(n^{-1}\Sigma)) = \Sigma$ (`Result (6.15 properties of multivariate sample means)`). (2) *Asymptotic normality*: Theorem 8.5 (`hansen_2022_econometrics :: Theorem 6.3`; van der Vaart (1998, Example 2.18)) directly yields $\sqrt{n}(\widehat{\mu} - \mu) \xrightarrow{d} \mathrm{N}(0, \Sigma)$. (3) *Covariance consistency without fourth moments*: Write $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} - \bar{X} _ {n}\bar{X} _ {n}^{\prime}$. By Cauchy-Schwarz (Theorem 4.11), each entry satisfies $𝔼\vert X _ {ia}X _ {ib}\vert \le (𝔼[X _ {ia}^{2}]𝔼[X _ {ib}^{2}])^{1/2} \le 𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert X\Vert \le (𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, so Theorem 7.6 (`hansen_2022_econometrics :: Theorem 6.2`) gives $\frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \xrightarrow{p} 𝔼[XX^{\prime}]$ and $\bar{X} _ {n} \xrightarrow{p} \mu$. Since $\frac{n}{n-1} \to 1$, Theorem 7.7 and Theorem 8.7 yield $\widehat{\Sigma} = \frac{n}{n-1}(\frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} - \bar{X} _ {n}\bar{X} _ {n}^{\prime}) \xrightarrow{p} 𝔼[XX^{\prime}] - \mu\mu^{\prime} = \Sigma$, and for each coordinate $j \in \lbrace1, \dots, k\rbrace$, $\sqrt{n}\thinspace s(\widehat{\mu} _ {j}) = \sqrt{\widehat{\Sigma} _ {jj}} \xrightarrow{p} \sqrt{\Sigma _ {jj}}$ (with $(\widehat{\mu} _ {j} - \mu _ {j})/s(\widehat{\mu} _ {j}) \xrightarrow{d} \mathrm{N}(0, 1)$ whenever $\Sigma _ {jj} \gt 0$).

**Note.** Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 22-36; manuscript p. 225.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L321-L347). Also: [`result_11_2_multivariate_sample_mean_inference_part1`](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L277-L290)

---

### Definition (11.2 transformed sample mean)

**Depends on:** none

**Statement.**
Similarly, the expected value of any transformation $g(X)$ is $\theta=𝔼[g(X)]$. The analog estimator is

$$
    \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $g : ℝ^{m} \to ℝ^{\ell}$ to be Borel measurable (so each $g(X _ {i})$ is a random vector by `Result (6.2 transformations of an i.i.d. sample)`) and $𝔼\Vert g(X)\Vert \lt \infty$ so $\theta = 𝔼[g(X)] \in ℝ^{\ell}$ exists and is finite (cf. `hansen_2022_econometrics :: Definition (6.6 plug-in estimator)`); for identically distributed $X _ {1}, \dots, X _ {n}$ ($n \ge 1$), linearity of expectation gives $𝔼[\widehat{\theta}] = \theta$.

**Note.** Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 38-42; manuscript p. 225.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (11.2 inference for a transformed mean)

**Depends on:** Definition (11.2 transformed sample mean), Result (11.2 multivariate sample mean inference)

**Regime.** i.i.d. observations with finite covariance for the transformed vector, inherited: Result (11.2 multivariate sample mean inference).

**Delivers.** Normal limit with covariance Vθ and a consistent sample covariance estimator for standard errors.

**Statement.**
The asymptotic distribution of $\widehat{\theta}$ is

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)
$$

where $𝑽 _ {\theta}=\mathop{\mathrm{var}}\nolimits[g(X)]$. The asymptotic covariance matrix is estimated by

$$
    \widehat{𝑽} _ {\theta}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(g\left(X _ {i}\right)-\widehat{\theta}\right)\left(g\left(X _ {i}\right)-\widehat{\theta}\right)^{\prime} . \qquad (11.1)
$$

It is consistent for $𝑽 _ {\theta}: \widehat{𝑽} _ {\theta} \xrightarrow[p]{ } 𝑽 _ {\theta}$. Standard errors for the elements of $\widehat{\theta}$ are square roots of the diagonal elements of $n^{-1} \widehat{𝑽} _ {\theta}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of transformed-mean inference): Assume $X _ {1}, \dots, X _ {n} \in ℝ^{m}$ are i.i.d., $g : ℝ^{m} \to ℝ^{\ell}$ is Borel measurable with $𝔼\Vert g(X)\Vert^{2} \lt \infty$, and $n \ge 2$. Set $Y _ {i} := g(X _ {i}) \in ℝ^{\ell}$ for $i = 1, \dots, n$. By `Result (6.2 transformations of an i.i.d. sample)`, $Y _ {1}, \dots, Y _ {n}$ are i.i.d. with finite mean $𝔼[Y _ {i}] = \theta$, finite second moment $𝔼\Vert Y _ {i}\Vert^{2} = 𝔼\Vert g(X)\Vert^{2} \lt \infty$, and symmetric positive semidefinite covariance $\mathop{\mathrm{var}}\nolimits[Y _ {i}] = 𝑽 _ {\theta}$. Observing that $\widehat{\theta} = \bar{Y} _ {n}$ and $\widehat{𝑽} _ {\theta} = \frac{1}{n-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y} _ {n})(Y _ {i} - \bar{Y} _ {n})^{\prime} \ge 0$ (11.1), applying `Result (11.2 multivariate sample mean inference)` (via Theorem 8.5, Theorem 7.6, and Theorem 7.7; cf. `hansen_2022_econometrics :: Theorem 6.2` and `hansen_2022_econometrics :: Theorem 6.3`) to $\lbrace Y _ {i}\rbrace _ {i=1}^{n}$ directly establishes $𝔼[\widehat{\theta}] = \theta$, $𝔼[\widehat{𝑽} _ {\theta}] = 𝑽 _ {\theta}$, $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\theta})$, and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta}$ (with $\sqrt{n}\thinspace s(\widehat{\theta} _ {j}) = \sqrt{\widehat{V} _ {\theta,jj}} \xrightarrow{p} \sqrt{V _ {\theta,jj}}$ for each $j = 1, \dots, \ell$).

**Note.** Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 44-56; manuscript p. 226.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L244-L275). Also: [`result_11_2_inference_transformed_mean_part1`](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L149-L176)

---

### Definition (11.3 sample raw moment)

**Depends on:** Definition (11.2 transformed sample mean)

**Statement.**
The $m^{t h}$ moment of $X$ is $\mu _ {m}^{\prime}=𝔼\left[X^{m}\right]$. The sample analog estimator is

$$
    \widehat{\mu} _ {m}^{\prime}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{m} .
$$

**Note.** Section 11.3 Moments. Source passage: Ch_11/Ch_11.md, lines 82-86; manuscript p. 226.

---

### Result (11.3 asymptotic variance of a raw moment)

**Depends on:** Definition (11.3 sample raw moment), Result (11.2 inference for a transformed mean)

**Regime.** i.i.d. observations with finite variance of the mth power, inherited: Result (11.2 inference for a transformed mean).

**Delivers.** Normal limit, a consistent variance estimate and a standard error for the sample raw moment.

**Statement.**
The asymptotic distribution of $\widehat{\mu} _ {m}^{\prime}$ is

$$
    \sqrt{n}\left(\widehat{\mu} _ {m}^{\prime}-\mu _ {m}^{\prime}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, V _ {m}\right)
$$

where

$$
    V _ {m}=𝔼\left[\left(X^{m}-\mu _ {m}^{\prime}\right)^{2}\right]=𝔼\left[X^{2 m}\right]-\left(𝔼\left[X^{m}\right]\right)^{2}=\mu _ {2 m}-\mu _ {m}^{2} .
$$

A consistent estimator of the asymptotic variance is

$$
    \widehat{V} _ {m}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}^{m}-\widehat{\mu} _ {m}^{\prime}\right)^{2} \xrightarrow[p]{ } V _ {m} .
$$

A standard error for $\widehat{\mu} _ {m}^{\prime}$ is $s\left(\widehat{\mu} _ {m}^{\prime}\right)=\sqrt{n^{-1} \widehat{V} _ {m}}$.

**Proof.** Not proved in source.

**Note (printed slip).** In the variance display Vₘ = 𝔼[(Xᵐ − μ′ₘ)²] = 𝔼[X²ᵐ] − (𝔼[Xᵐ])² = μ₂ₘ − μₘ², the final expression omits the primes on the uncentered moments; read μ′₂ₘ − (μ′ₘ)².

**Note (addendum).** Mathematical completion (omitted proof of raw-moment asymptotics): Assume $X _ {1}, \dots, X _ {n} \in ℝ$ are i.i.d. scalar random variables, $m \in ℕ$ ($m \ge 1$), $𝔼[X^{2m}] \lt \infty$, and $n \ge 2$. By Cauchy-Schwarz (Theorem 4.11), $𝔼\vert X\vert^{m} \le (𝔼[X^{2m}])^{1/2} \lt \infty$, so both $\mu _ {m}^{\prime} = 𝔼[X^{m}]$ and $\mu _ {2m}^{\prime} = 𝔼[X^{2m}]$ exist and are finite (a nondegenerate Gaussian limit $V _ {m} \gt 0$ additionally requires $X^{m}$ to be non-constant almost surely, i.e., $X$ non-constant a.s. for odd $m$ and $\vert X\vert$ non-constant a.s. for even $m$, since Rademacher $X \in \lbrace-1, +1\rbrace$ has $V _ {2} = 0$). Specializing `Result (11.2 inference for a transformed mean)` to the continuous Borel map $g(x) = x^{m}$, we have $𝔼[g(X)^{2}] = 𝔼[X^{2m}] \lt \infty$, $\theta = \mu _ {m}^{\prime}$, $\widehat{\theta} = \widehat{\mu} _ {m}^{\prime}$, $𝑽 _ {\theta} = \mathop{\mathrm{var}}\nolimits[X^{m}] = 𝔼[(X^{m} - \mu _ {m}^{\prime})^{2}] = \mu _ {2m}^{\prime} - (\mu _ {m}^{\prime})^{2} = V _ {m} \ge 0$, and $\widehat{𝑽} _ {\theta} = \widehat{V} _ {m} \ge 0$, yielding $\sqrt{n}(\widehat{\mu} _ {m}^{\prime} - \mu _ {m}^{\prime}) \xrightarrow{d} \mathrm{N}(0, V _ {m})$ and $\widehat{V} _ {m} \xrightarrow{p} V _ {m}$.

**Note.** Section 11.3 Moments. Source passage: Ch_11/Ch_11.md, lines 88-106; manuscript p. 226.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L399-L468)

---

### Definition (11.4 smooth function model)

**Depends on:** Definition (11.2 transformed sample mean)

**Statement.**
Many parameters of interest can be written in the form

$$
    \beta=h(\theta)=h(𝔼[g(X)])
$$

where $X, g$, and $h$ are possibly vector-valued. When $h$ is continuously differentiable this is often called the **smooth function model**. The standard estimators take the plug-in form

$$
    \begin{aligned}
    & \widehat{\beta}=h(\widehat{\theta}) \cr
    & \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires $g : ℝ^{m} \to ℝ^{\ell}$ to be Borel measurable with $𝔼\Vert g(X)\Vert \lt \infty$, while $h : U \to ℝ^{k}$ need only be defined and continuously differentiable on an open neighborhood $U \subseteq ℝ^{\ell}$ of $\theta = 𝔼[g(X)]$ (as in ratios or variance functions where denominators or square-root arguments degenerate outside $U$; cf. `hansen_2022_econometrics :: Definition (6.6 smooth function model)` and `hansen_2022_econometrics :: Definition (6.6 plug-in estimator)`). When $U \subsetneq ℝ^{\ell}$, $\widehat{\theta}$ may fall outside $U$ with positive finite-sample probability, so $\widehat{\beta} = h(\widehat{\theta})$ is defined on the event $\lbrace\widehat{\theta} \in U\rbrace$; in Lean 4 / `Mathlib` one extends $h$ Borel-measurably by a default value (such as ${0}$) on $ℝ^{\ell} \setminus U$, which leaves all asymptotic limits unchanged whenever $\widehat{\theta} \xrightarrow{p} \theta \in U$ so $ℙ[\widehat{\theta} \in U] \to 1$.

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 122-135; manuscript p. 227.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (11.4 smooth function inference)

**Depends on:** Definition (11.4 smooth function model), Result (11.2 inference for a transformed mean), Theorem 8.9

**Regime.** i.i.d. observations, finite second moment of the transformed vector and continuous derivative of h at θ, inherited: Theorem 8.9.

**Delivers.** Delta-method normal limit and plug-in covariance estimate for a smooth function of moments.

**Statement.**
The asymptotic distribution of $\widehat{\beta}$ is provided by Theorem 8.9

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑽 _ {\beta}=𝑯^{\prime} 𝑽 _ {\boldsymbol{\theta}} 𝑯, 𝑽 _ {\theta}=\mathop{\mathrm{var}}\nolimits[g(X)]$ and $𝑯=\frac{\partial}{\partial \theta} h(\theta)^{\prime}$.

The asymptotic covariance matrix $𝑽 _ {\beta}$ is estimated by replacing the components by sample estimators. The estimator of $𝑽 _ {\theta}$ is (11.1), that of $𝑯$ is

$$
    \widehat{𝑯}=\frac{\partial}{\partial \theta} h(\widehat{\theta})^{\prime},
$$

and that of $𝑽 _ {\beta}$ is

$$
    \widehat{𝑽} _ {\beta}=\widehat{𝑯}^{\prime} \widehat{𝑽} _ {\theta} \widehat{𝑯} .
$$

This estimator is consistent: $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\theta}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(g\left(X _ {i}\right)-\widehat{\theta}\right)\left(g\left(X _ {i}\right)-\widehat{\theta}\right)^{\prime} . \qquad (11.1)
$$

**Proof.** Not proved in source. The book says: “The asymptotic distribution of β̂ is provided by Theorem 8.9”.

**Note (addendum).** Mathematical completion (omitted proof of smooth-function asymptotics and plug-in covariance consistency): Assume $X _ {1}, \dots, X _ {n} \in ℝ^{m}$ are i.i.d., $g : ℝ^{m} \to ℝ^{\ell}$ is Borel measurable with $𝔼\Vert g(X)\Vert^{2} \lt \infty$, $n \ge 2$, and $h : U \to ℝ^{k}$ (extended Borel-measurably outside open $U \subseteq ℝ^{\ell}$ containing $\theta = 𝔼[g(X)]$) is continuously differentiable on $U$, where under the book's transposed-Jacobian convention $𝑯(u) = \frac{\partial}{\partial u}h(u)^{\prime} \in ℝ^{\ell \times k}$ has $(a, b)$ entry $\partial h _ {b}(u)/\partial u _ {a}$ (a nondegenerate Gaussian limit $𝑽 _ {\beta} \gt 0$ additionally requires $\mathop{\mathrm{rank}}\nolimits(𝑽 _ {\theta}^{1/2}𝑯) = k$; if $𝑯^{\prime}𝑽 _ {\theta}𝑯 = 𝟎$, the $\sqrt{n}$-limit degenerates to $\delta _ {0}$). *Proof* (cf. Theorem 8.9, Theorem 8.10, `hansen_2022_econometrics :: Theorem 6.8`, `hansen_2022_econometrics :: Theorem 6.10`, and van der Vaart (1998, Theorem 3.1)): By `Result (11.2 inference for a transformed mean)`, $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \xi \sim \mathrm{N}(0, 𝑽 _ {\theta})$ and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta}$, whence $\widehat{\theta} - \theta = n^{-1/2}\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{p} 0$ by Theorem 8.7 (and $\widehat{\beta} = h(\widehat{\theta}) \xrightarrow{p} \beta$ by Theorem 7.7; `hansen_2022_econometrics :: Theorem 6.9`). Fix a convex open ball $B(\theta, r _ {0}) \subseteq U$, so $ℙ[E _ {n}] \to 1$ for $E _ {n} := \lbrace\widehat{\theta} \in B(\theta, r _ {0})\rbrace$. On $E _ {n}$, applying the scalar Mean Value Theorem to each coordinate $h _ {b}$ ($1 \le b \le k$) along the segment between $\theta$ and $\widehat{\theta}$ gives $h _ {b}(\widehat{\theta}) - h _ {b}(\theta) = \nabla h _ {b}(\theta _ {n,b}^{\ast})^{\prime}(\widehat{\theta} - \theta)$ for intermediate points $\theta _ {n,b}^{\ast}$ satisfying $\Vert\theta _ {n,b}^{\ast} - \theta\Vert \le \Vert\widehat{\theta} - \theta\Vert \xrightarrow{p} 0$. Stacking the $k$ coordinates yields $\sqrt{n}(\widehat{\beta} - \beta) = \widetilde{𝑯} _ {n}^{\prime}\sqrt{n}(\widehat{\theta} - \theta)$ on $E _ {n}$, where column $b$ of $\widetilde{𝑯} _ {n}$ is $\nabla h _ {b}(\theta _ {n,b}^{\ast})$. By continuity of $u \mapsto 𝑯(u)$ at $\theta$ and Theorem 7.7, $\widetilde{𝑯} _ {n} \xrightarrow{p} 𝑯$ and $\widehat{𝑯} = 𝑯(\widehat{\theta}) \xrightarrow{p} 𝑯$ (note that total Fréchet differentiability of $h$ at $\theta$ alone already suffices for $\sqrt{n}(\widehat{\beta} - \beta) = 𝑯^{\prime}\sqrt{n}(\widehat{\theta} - \theta) + o _ {p}(1)$ by van der Vaart (1998, Theorem 3.1)). By Theorem 8.7 and Theorem 5.15, $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} 𝑯^{\prime}\xi \sim \mathrm{N}(0, 𝑯^{\prime}𝑽 _ {\theta}𝑯)$, and continuity of matrix multiplication gives $\widehat{𝑽} _ {\beta} = \widehat{𝑯}^{\prime}\widehat{𝑽} _ {\theta}\widehat{𝑯} \xrightarrow{p} 𝑯^{\prime}𝑽 _ {\theta}𝑯 = 𝑽 _ {\beta}$ (with $\widehat{𝑽} _ {\beta} \ge 0$ on $\lbrace\widehat{\theta} \in U\rbrace$).

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 137-157; manuscript p. 227.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L512-L542)

---

### Definition (11.5 central moments and sample analogs)

**Depends on:** Definition (11.3 sample raw moment), Definition (11.2 multivariate sample mean)

**Statement.**
The $m^{t h}$ central moment of $X$ (for $m \geq 2$ ) is

$$
    \mu _ {m}=𝔼\left[(X-𝔼[X])^{m}\right] .
$$

By the binomial theorem (Theorem 1.11) this can be written as

$$
    \begin{aligned}
    \mu _ {m} & =\sum _ {k=0}^{m}\binom{m}{k}(-1)^{m-k} \mu _ {k}^{\prime} \mu^{m-k} \cr
    & =(-1)^{m} \mu^{m}+m(-1)^{m-1} \mu^{m}+\sum _ {k=2}^{m}\binom{m}{k}(-1)^{m-k} \mu _ {k}^{\prime} \mu^{m-k} \cr
    & =(-1)^{m}(1-m) \mu^{m}+\sum _ {k=2}^{m-1}\binom{m}{k}(-1)^{m-k} \mu _ {k}^{\prime} \mu^{m-k}+\mu _ {m}^{\prime} .
    \end{aligned}
$$

This is a nonlinear function of the uncentered moments $k=1, \ldots, m$. The sample analog estimator is

$$
    \begin{aligned}
    \widehat{\mu} _ {m} & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{m} \cr
    & =\sum _ {k=0}^{m}\binom{m}{k}(-1)^{m-k} \widehat{\mu} _ {k}^{\prime} \widehat{\mu}^{m-k} \cr
    & =(-1)^{m}(1-m) \bar{X} _ {n}^{m}+\sum _ {k=2}^{m-1}\binom{m}{k}(-1)^{m-k} \widehat{\mu} _ {k}^{\prime} \widehat{\mu}^{m-k}+\widehat{\mu} _ {m}^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Existence of $\mu _ {m}$ and all raw moments $\mu _ {k}^{\prime} = 𝔼[X^{k}]$ ($0 \le k \le m$) in the binomial expansion (Theorem 1.11) requires $𝔼\vert X\vert^{m} \lt \infty$ (so $𝔼\vert X\vert^{k} \le 1 + 𝔼\vert X\vert^{m} \lt \infty$ by `Result (2.26 finiteness of lower moments)` justifies termwise expectation), using $\mu _ {0}^{\prime} = \widehat{\mu} _ {0}^{\prime} = 1$, $\mu _ {1}^{\prime} = \mu$, $\widehat{\mu} _ {1}^{\prime} = \widehat{\mu} = \bar{X} _ {n}$, the convention $0^{0} = 1$ when $\mu = 0$ or $\bar{X} _ {n} = 0$, and the empty-sum convention $\sum _ {k=2}^{1}(\cdot) = 0$ at $m = 2$. Note that $\widehat{\mu} _ {m}$ is strictly invariant to location shifts $X _ {i} \mapsto X _ {i} + c$ and consistent under $𝔼\vert X\vert^{m} \lt \infty$, though generally biased in finite samples (for example, $𝔼[\widehat{\mu} _ {2}] = \frac{n-1}{n}\mu _ {2}$ by Theorem 6.8).

**Note.** The text uses the binomial theorem (Theorem 1.11) to express the same population and sample moments in terms of uncentered moments. Section 11.5 Central Moments. Source passage: Ch_11/Ch_11.md, lines 314-338; manuscript p. 230.

---

### Result (11.5 central moment variance)

**Depends on:** Definition (11.5 central moments and sample analogs), Result (11.4 smooth function inference)

**Regime.** i.i.d. observations with moments through order 2m, evaluated after centering, inherited: Result (11.4 smooth function inference).

**Delivers.** Asymptotic variance and a plug-in standard error for the sample central moment.

**Statement.**
We deduce that the asymptotic variance of $\widehat{\mu} _ {m}$ is

$$
    \begin{aligned}
    V _ {m} & =𝑯^{\prime} 𝑽 _ {\theta} 𝑯 \cr
    & =m^{2} \mu _ {m-1}^{2} \mathop{\mathrm{var}}\nolimits[\tilde{X}]-2 m \mu _ {m-1} \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{m}, \widetilde{X}\right)+\mathop{\mathrm{var}}\nolimits\left[\widetilde{X}^{m}\right] \cr
    & =m^{2} \mu _ {m-1}^{2} \mathop{\mathrm{var}}\nolimits[X]-2 m \mu _ {m-1} \mu _ {m+1}+\mu _ {2 m}-\mu _ {m}^{2}
    \end{aligned}
$$

where we use $\mathop{\mathrm{var}}\nolimits\left[\widetilde{X}^{m}\right]=\mu _ {2 m}-\mu _ {m}^{2}$ and

$$
    \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{m}, \widetilde{X}\right)=𝔼\left[\left((X-𝔼[X])^{m}-\mu _ {m}\right)(X-𝔼[X])\right]=𝔼\left[(X-𝔼[X])^{m+1}\right]=\mu _ {m+1} .
$$

An estimator is

$$
    \widehat{V} _ {m}=m^{2} \widehat{\mu} _ {m-1}^{2} \widehat{\sigma}^{2}-2 m \widehat{\mu} _ {m-1} \widehat{\mu} _ {m+1}+\widehat{\mu} _ {2 m}-\widehat{\mu} _ {m}^{2} .
$$

The standard error for $\widehat{\mu} _ {m}$ is $s\left(\widehat{\mu} _ {m}\right)=\sqrt{n^{-1} \widehat{V} _ {m}}$.

**Proof.**
This estimator falls in the class of smooth function models. Since $\widehat{\mu} _ {m}$ is invariant to $\mu$ we can assume $\mu=0$ for the distribution theory if we center $X$ at $\mu$. Set $\widetilde{X}=X-\mu$,

$$
    Z=\left(\begin{array}{c}
    \widetilde{X} \cr
    \widetilde{X}^{2} \cr
    \vdots \cr
    \widetilde{X}^{m}
    \end{array}\right),
$$

and

$$
    𝑽 _ {\theta}=\left(\begin{array}{cccc}
    \mathop{\mathrm{var}}\nolimits[\widetilde{X}] & \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}, \widetilde{X}^{2}\right) & \cdots & \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}, \widetilde{X}^{m}\right) \cr
    \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{2}, \widetilde{X}\right) & \mathop{\mathrm{var}}\nolimits\left[\widetilde{X}^{2}\right] & \cdots & \mathop{\mathrm{cov}}\nolimits\left(X^{2}, \widetilde{X}^{m}\right) \cr
    \vdots & \vdots & \ddots & \vdots \cr
    \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{m}, \widetilde{X}\right) & \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{m}, \widetilde{X}^{2}\right) & \cdots & \mathop{\mathrm{var}}\nolimits\left[\widetilde{X}^{m}\right]
    \end{array}\right) .
$$

Set

$$
    h(u)=\left[(-1)^{m}(1-m) u _ {1}^{m}+\sum _ {k=2}^{m-1}\binom{m}{k}(-1)^{m-k} u _ {k} u _ {1}^{m-k}+u _ {m}\right] .
$$

It has derivative vector

$$
    𝑯(u)=\left(\begin{array}{c}
    (-1)^{m}(1-m) m u _ {1}^{m-1}+\sum _ {k=2}^{m-1}(-1)^{m-k}\binom{m}{k}(m-k) u _ {k} u _ {1}^{m-k-1} \cr
    (-1)^{m-2}\binom{m}{2} u _ {1}^{m-2} \cr
    \vdots \cr
    (-1)\binom{m}{m-1} u _ {1} \cr
    1
    \end{array}\right) .
$$

Evaluated at the moments (and using $\mu=0$ ),

$$
    𝑯=\left(\begin{array}{c}
    -m \mu _ {m-1} \cr
    0 \cr
    \vdots \cr
    0 \cr
    1
    \end{array}\right) .
$$

**Note (printed slip).** In the covariance matrix V_θ of centered powers, the row-2, column-m entry is printed as cov(X², X̃ᵐ); read cov(X̃², X̃ᵐ).

**Note (addendum).** Mathematical completion: Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. scalar random variables with $m \ge 2$ and $𝔼[X^{2m}] \lt \infty$ (hence $𝔼\vert\widetilde{X}\vert^{2m} \le 2^{2m-1}(𝔼\vert X\vert^{2m} + \vert\mu\vert^{2m}) \lt \infty$), and adopt the central-moment convention $\mu _ {1} = 𝔼[X - \mu] = 0$ and $\widehat{\mu} _ {1} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n}) = 0$ (cf. `Definition (2.17 first central moment convention)`) when evaluating $V _ {m}$ and $\widehat{V} _ {m}$ at $m = 2$ (where rows $2, \dots, m-1$ of $𝑯(u)$ are empty and row ${1}$ is $-2u _ {1} = 0$, giving $𝑯 = (0, 1)^{\prime}$, $V _ {2} = \mu _ {4} - \mu _ {2}^{2}$, and $\widehat{V} _ {2} = \widehat{\mu} _ {4} - \widehat{\mu} _ {2}^{2}$). For $m \ge 3$, evaluating $𝑯(u)$ at $u = 𝔼[Z] = (0, \mu _ {2}, \dots, \mu _ {m})^{\prime}$ annihilates $(-1)^{m}(1-m)m u _ {1}^{m-1}$ and every $2 \le k \le m - 2$ summand in row ${1}$ (each carrying a positive power $u _ {1}^{m-k-1}$) as well as rows $2, \dots, m-1$ (carrying $u _ {1}^{m-k}$), leaving only the $k = m - 1$ summand $(-1)^{1}\binom{m}{m-1}(1)\mu _ {m-1} = -m\mu _ {m-1}$ in row ${1}$ and ${1}$ in row $m$. Because $X _ {i} - \bar{X} _ {n} = \widetilde{X} _ {i} - \bar{\widetilde{X}} _ {n}$, $\widehat{\mu} _ {m} = h(\frac{1}{n}\sum _ {i=1}^{n}Z _ {i})$ identically, so `Result (11.4 smooth function inference)` (van der Vaart (1998, Theorem 3.1)) yields $\sqrt{n}(\widehat{\mu} _ {m} - \mu _ {m}) \xrightarrow{d} \mathrm{N}(0, V _ {m})$ with influence-function variance $V _ {m} = \mathop{\mathrm{var}}\nolimits[\widetilde{X}^{m} - m\mu _ {m-1}\widetilde{X}] \ge 0$. Moreover, with $d _ {i} := X _ {i} - \bar{X} _ {n}$ ($\frac{1}{n}\sum _ {i=1}^{n}d _ {i} = 0$), expanding $\frac{1}{n}\sum _ {i=1}^{n}(d _ {i}^{m} - m\widehat{\mu} _ {m-1}d _ {i} - \widehat{\mu} _ {m})^{2}$ gives the exact identity $\widehat{V} _ {m} = \frac{1}{n}\sum _ {i=1}^{n}(d _ {i}^{m} - m\widehat{\mu} _ {m-1}d _ {i} - \widehat{\mu} _ {m})^{2} \ge 0$ when $\widehat{\sigma}^{2} = \widehat{\mu} _ {2}$ (and ${\ge 0}$ a fortiori when $\widehat{\sigma}^{2} = s^{2} = \frac{n}{n-1}\widehat{\mu} _ {2}$ for $n \ge 2$), ensuring $s(\widehat{\mu} _ {m})$ is always real; and for every $1 \le r \le 2m$, $\widehat{\mu} _ {r} = \sum _ {k=0}^{r}\binom{r}{k}(-\bar{\widetilde{X}} _ {n})^{r-k}(\frac{1}{n}\sum _ {i=1}^{n}\widetilde{X} _ {i}^{k}) \xrightarrow{p} \mu _ {r}$ by Theorem 7.4 and Theorem 7.7, proving $\widehat{V} _ {m} \xrightarrow{p} V _ {m}$.

**Note.** The argument preceding the variance formula constructs the covariance matrix of centered powers and evaluates the derivative at the centered distribution. The identities following the variance formula finish its simplification. Section 11.5 Central Moments. Source passage: Ch_11/Ch_11.md, lines 392-414; proof lines 340-390; manuscript p. 231.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L741-L1158)

---

[Next part](part_02.md)
