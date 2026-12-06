[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 13 of 14

### Definition (12.37 Bekker many-instrument asymptotic specification)

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
Again for simplicity we assume that there are no included exogenous regressors so that the model is

$$
    \begin{aligned}
    & Y=X^{\prime} \beta+e  \qquad (12.73)\cr
    & X=\Gamma^{\prime} Z+u _ {2}
    \end{aligned}
$$

with $Z$ ${\ell \times 1}$. We also make the simplifying assumption that the reduced form errors are conditionally homoskedastic. Specifically,

$$
    𝔼\left[u u^{\prime} \mid Z\right]=\Sigma=\left[\begin{array}{cc}
    \Sigma _ {11} & \Sigma _ {12} \cr
    \Sigma _ {21} & \Sigma _ {22}
    \end{array}\right] . \qquad (12.74)
$$

In addition we assume that the conditional fourth moments are bounded

$$
    𝔼\left[\Vert u\Vert^{4} \mid Z\right] \leq B\lt\infty . \qquad (12.75)
$$

The idea that there are "many instruments" is formalized by the assumption that the number of instruments is increasing proportionately with the sample size

$$
    \frac{\ell}{n} \longrightarrow \alpha . \qquad (12.76)
$$

The best way to think about this is to view $\alpha$ as the ratio of $\ell$ to $n$ in a given sample. Thus if an application has $n=100$ observations and $\ell=10$ instruments, then we should treat $\alpha=0.10$.

Suppose that there is a single endogenous regressor $X$. Calculate its variance using the reduced form: $\mathop{\mathrm{var}}\nolimits[X]=\mathop{\mathrm{var}}\nolimits\left[Z^{\prime} \Gamma\right]+\mathop{\mathrm{var}}\nolimits[u]$. Suppose as well that $\mathop{\mathrm{var}}\nolimits[X]$ and $\mathop{\mathrm{var}}\nolimits[u]$ are unchanging as $\ell$ increases. This implies that $\mathop{\mathrm{var}}\nolimits\left[Z^{\prime} \Gamma\right]$ is unchanging even though the dimension $\ell$ is increasing. This is a useful assumption as it implies that the population $R^{2}$ of the reduced form is not changing with $\ell$. We don't need this exact condition, rather we simply assume that the sample version converges in probability to a fixed constant. Specifically, we assume that

$$
    \frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} Z _ {i}^{\prime} \Gamma \underset{p}{\longrightarrow} 𝑯 \qquad (12.77)
$$

for some matrix $𝑯\gt0$. Again, this essentially implies that the $R^{2}$ of the reduced form regressions for each component of $X$ converge to constants.

**Note (addendum).** Mathematical completion: Formally, Bekker's (1994, Section 2) specification indexes the dimension $\ell = \ell _ {n} \in ℕ$, instrument vectors $Z _ {ni} \in ℝ^{\ell _ {n}}$, and reduced-form matrices $\Gamma _ {n} \in ℝ^{\ell _ {n} \times k}$ as a triangular array as $n \to \infty$ (with structural slope $\beta \in ℝ^{k}$ and reduced-form error covariance $\Sigma \in ℝ^{(1 + k) \times (1 + k)}$ held fixed; note in the variance paragraph $\mathop{\mathrm{var}}\nolimits[u]$ denotes $\mathop{\mathrm{var}}\nolimits[u _ {2}] = \Sigma _ {22}$). Crucially, in (12.76) ($\ell _ {n}/n \to \alpha$), the limiting instrument-to-sample ratio must satisfy **$\alpha \in [0, 1)$** (strictly less than ${1}$!) together with $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {n}) = \ell _ {n}$ w.p.a. 1 and ${\Sigma \gt 0}$: if $\alpha = 1$ with $\ell _ {n} = n$, $𝑴 _ {𝒁 _ {n}} = 0$ identically so LIML is undefined and 2SLS collapses to inconsistent OLS! Distinguish also this *many-strong-instrument* regime (12.77) ($𝒁 _ {n}\Gamma _ {n}$ has total signal $\Gamma _ {n}^{\prime}𝒁 _ {n}^{\prime}𝒁 _ {n}\Gamma _ {n} \asymp n𝑯$ of order $O _ {p}(n)$, under which LIML is $\sqrt{n}$-consistent for $\alpha \in (0, 1)$, Bekker (1994, Theorem 2)) from the *many-weak-instrument* regime of Chao and Swanson (2005, Theorem 2.1), where $\Gamma _ {n}^{\prime}𝒁 _ {n}^{\prime}𝒁 _ {n}\Gamma _ {n}/r _ {n} \xrightarrow{p} 𝑯 \gt 0$ with $\sqrt{\ell _ {n}} \ll r _ {n} \ll n$ and $\ell _ {n}/n \to 0$ (under which 2SLS is inconsistent whenever $\ell _ {n}/r _ {n} \not\to 0$, while LIML remains consistent at the slower rate $\sqrt{r _ {n}}$).

**Note.** Defines Bekker's (1994) proportional instrument-count asymptotic regime $\ell / n \to \alpha$ in (12.76) for model (12.73) under conditional homoskedasticity (12.74), bounded conditional fourth moments (12.75), and concentration convergence $n^{-1}\sum _ {i=1}^n \Gamma' Z _ i Z _ i' \Gamma \xrightarrow{p} 𝑯 \gt 0$ in (12.77). Section 12.37 Many Instruments. Source passage: Ch_12/Ch_12.md, lines 2795-2833; manuscript p. 389-390.

**Note (references).** (1) Bekker, Paul A. (1994): “Alternative approximations to the distributions of instrumental variable estimators,” *Econometrica*, 62, 657-681. · [DOI 10.2307/2951662](https://doi.org/10.2307/2951662) (2) Chao, John C. and Norman R. Swanson (2005): “Consistent estimation with a large number of weak instruments,” *Econometrica*, 73, 1673-1692. · [DOI 10.1111/j.1468-0262.2005.00632.x](https://doi.org/10.1111/j.1468-0262.2005.00632.x)

---

### Theorem 12.19

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Result (12.13 k-class representation of the LIML estimator), Definition (12.37 Bekker many-instrument asymptotic specification), Result (Markov's Inequality (standard form) B.36)

**Regime.** independent observations in model (12.73) under conditional homoskedasticity (12.74), bounded fourth moments (12.75), proportional instrument count ell/n -> alpha in [0, 1) (12.76), and signal convergence (12.77)

**Delivers.** inconsistency limits of OLS and 2SLS (beta + (H + alpha Sigma_22)^{-1} alpha Sigma\_{2e}) and consistency of LIML (beta_hat_liml ->\_p beta)

**Statement.**
**Theorem 12.19** In model (12.73), under assumptions (12.74), (12.75) and (12.76), then as $n \rightarrow \infty$.

$$
    \begin{aligned}
    & \widehat{\beta} _ {\mathrm{ols}} \underset{p}{\longrightarrow} \beta+\left(𝑯+\Sigma _ {22}\right)^{-1} \Sigma _ {2 e} \cr
    & \widehat{\beta} _ {2 \mathrm{sls}} \underset{p}{\longrightarrow} \beta+\left(𝑯+\alpha \Sigma _ {22}\right)^{-1} \alpha \Sigma _ {2 e} \cr
    & \widehat{\beta} _ {\mathrm{liml}} \underset{p}{\longrightarrow} \beta .
    \end{aligned}
$$

**Referenced equations:**

$$
    \begin{aligned}
    & Y=X^{\prime} \beta+e  \qquad (12.73)\cr
    & X=\Gamma^{\prime} Z+u _ {2}
    \end{aligned}
$$

$$
    𝔼\left[u u^{\prime} \mid Z\right]=\Sigma=\left[\begin{array}{cc}
    \Sigma _ {11} & \Sigma _ {12} \cr
    \Sigma _ {21} & \Sigma _ {22}
    \end{array}\right] . \qquad (12.74)
$$

$$
    𝔼\left[\Vert u\Vert^{4} \mid Z\right] \leq B\lt\infty . \qquad (12.75)
$$

$$
    \frac{\ell}{n} \longrightarrow \alpha . \qquad (12.76)
$$

$$
    \frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} Z _ {i}^{\prime} \Gamma \underset{p}{\longrightarrow} 𝑯 \qquad (12.77)
$$

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

**Proof.**
As a baseline it is useful to examine the behavior of the least squares estimator of $\beta$. First, observe that the variance of $\mathop{\mathrm{vec}}\nolimits\left(n^{-1} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} u _ {i}^{\prime}\right)$, conditional on $𝒁$, is

$$
    \Sigma \otimes n^{-2} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} Z _ {i}^{\prime} \Gamma \underset{p}{\longrightarrow} 0
$$

by (12.77). Thus it converges in probability to zero:

$$
    n^{-1} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} u _ {i}^{\prime} \underset{p}{\longrightarrow} 0 . \qquad (12.78)
$$

Combined with (12.77) and the WLLN we find

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i} e _ {i}=\frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} e _ {i}+\frac{1}{n} \sum _ {i=1}^{n} u _ {2 i} e _ {i} \underset{p}{\longrightarrow} \Sigma _ {2 e}
$$

and

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}=\frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} Z _ {i}^{\prime} \Gamma+\frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} u _ {2 i}^{\prime}+\frac{1}{n} \sum _ {i=1}^{n} u _ {2 i} Z _ {i}^{\prime} \Gamma+\frac{1}{n} \sum _ {i=1}^{n} u _ {2 i} u _ {2 i}^{\prime} \underset{p}{\rightarrow} 𝑯+\Sigma _ {22} .
$$

Hence

$$
    \widehat{\beta} _ {\text {ols }}=\beta+\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} e _ {i}\right) \xrightarrow[p]{ } \beta+\left(𝑯+\Sigma _ {22}\right)^{-1} \Sigma _ {2 e} .
$$

Thus least squares is inconsistent for $\beta$.

Now consider the 2SLS estimator. In matrix notation, setting $𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}$,

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta & =\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒆\right) \cr
    & =\left(\frac{1}{n} \bar{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \bar{\Gamma}+\frac{1}{n} \bar{\Gamma}^{\prime} 𝒁^{\prime} 𝒖 _ {2}+\frac{1}{n} 𝒖 _ {2}^{\prime} 𝒁 \bar{\Gamma}+\frac{1}{n} 𝒖 _ {2}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {2}\right)^{-1}\left(\frac{1}{n} \Gamma^{\prime} 𝒁^{\prime} 𝒆+\frac{1}{n} 𝒖 _ {2}^{\prime} 𝑷 _ {𝒁} 𝒆\right) . \qquad (12.79)
    \end{aligned}
$$

In the expression on the right-side of (12.79) several of the components have been examined in (12.77) and (12.78). We now examine the remaining components $\frac{1}{n} 𝒖 _ {2}^{\prime} 𝑷 _ {𝒁} 𝒆$ and $\frac{1}{n} 𝒖 _ {2}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {2}$ which are sub-components of the matrix $\frac{1}{n} 𝒖^{\prime} 𝑷 _ {𝒁} 𝒖$. Take the $j k^{t h}$ element $\frac{1}{n} 𝒖 _ {j}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {k}$.

First, take its expectation. We have (given under the conditional homoskedasticity assumption (12.74))

$$
    𝔼\left[\left.\frac{1}{n} 𝒖 _ {j}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {k} \right\rvert\thinspace 𝒁\right]=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝔼\left[𝑷 _ {𝒁} 𝒖 _ {𝒌} 𝒖 _ {j}^{\prime} \mid 𝒁\right]\right)=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {𝒁}\right) \Sigma _ {j k}=\frac{\ell}{n} \Sigma _ {j k} \rightarrow \alpha \Sigma _ {j k} \qquad (12.80)
$$

using $\mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {𝒁}\right)=\ell$.

Second, we calculate its variance which is a more cumbersome exercise. Let $P _ {i m}=Z _ {i}^{\prime}\left(𝒁^{\prime} 𝒁\right)^{-1} Z _ {m}$ be the $i m^{t h}$ element of $𝑷 _ {𝒁}$. Then $𝒖 _ {j}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {k}=\sum _ {i=1}^{n} \sum _ {m=1}^{n} u _ {j i} u _ {k m} P _ {i m}$. The matrix $𝑷 _ {𝒁}$ is idempotent. It therefore has the properties $\sum _ {i=1}^{n} P _ {i i}=\mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {𝒁}\right)=\ell$ and $0 \leq P _ {i i} \leq 1$. The property $𝑷 _ {𝒁} 𝑷 _ {𝒁}=𝑷 _ {𝒁}$ also implies $\sum _ {m=1}^{n} P _ {i m}^{2}=P _ {i i}$. Then

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\left.\frac{1}{n} 𝒖 _ {j}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {k} \right\rvert\thinspace 𝒁\right] & =\frac{1}{n^{2}} 𝔼\left[\sum _ {i=1}^{n} \mkern0mu \sum _ {m=1}^{n}\left(u _ {j i} u _ {k m}-𝔼\left[u _ {j i} u _ {k m}\right] \mathbb{1}\lbrace i=m\rbrace\right) P _ {i m} \mid 𝒁\right]^{2} \cr
    & =\frac{1}{n^{2}} 𝔼\left[\sum _ {i=1}^{n} \mkern0mu \sum _ {m=1}^{n} \mkern0mu \sum _ {q=1}^{n} \mkern0mu \sum _ {r=1}^{n}\left(u _ {j i} u _ {k m}-\Sigma _ {j k} \mathbb{1}\lbrace i=m\rbrace\right) P _ {i m}\left(u _ {j q} u _ {k r}-\Sigma _ {j k} \mathbb{1}\lbrace q=r\rbrace\right) P _ {q r}\right] \cr
    & =\frac{1}{n^{2}} \sum _ {i=1}^{n} 𝔼\left[\left(u _ {j i} u _ {k i}-\Sigma _ {j k}\right)^{2}\right] P _ {i i}^{2} \cr
    & +\frac{1}{n^{2}} \sum _ {i=1}^{n} \sum _ {m \neq i} 𝔼\left[u _ {j i}^{2} \mkern0mu u _ {k m}^{2}\right] P _ {i m}^{2}+\frac{1}{n^{2}} \sum _ {i=1}^{n} \sum _ {m \neq i} 𝔼\left[u _ {j i} u _ {k m} u _ {j m} u _ {k i}\right] P _ {i m}^{2} \cr
    & \leq \frac{B}{n^{2}}\left(\sum _ {i=1}^{n} \mkern0mu P _ {i i}^{2}+2 \sum _ {i=1}^{n} \mkern0mu \sum _ {m=1}^{n} \mkern0mu P _ {i m}^{2}\right) \cr
    & \leq \frac{3 B}{n^{2}} \sum _ {i=1}^{n} P _ {i i} \cr
    & =3 B \frac{\ell}{n^{2}} \rightarrow 0 .
    \end{aligned}
$$

The third equality holds because the remaining cross-products have zero expectation as the observations are independent and the errors have zero mean. The first inequality is (12.75). The second uses $P _ {i i}^{2} \leq P _ {i i}$ and $\sum _ {m=1}^{n} P _ {i m}^{2}=P _ {i i}$. The final equality is $\sum _ {i=1}^{n} P _ {i i}=\ell$.

Using (12.76), (12.80), Markov's inequality (B.36), and combining across all $j$ and $k$ we deduce that

$$
    \frac{1}{n} 𝒖^{\prime} 𝑷 _ {𝒁} 𝒖 \underset{p}{\longrightarrow} \alpha \Sigma . \qquad (12.81)
$$

Returning to the 2SLS estimator (12.79) and combining (12.77), (12.78), and (12.81), we find

$$
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta \xrightarrow[p]{ }\left(𝑯+\alpha \Sigma _ {22}\right)^{-1} \alpha \Sigma _ {2 e} .
$$

Thus 2SLS is also inconsistent for $\beta$. The limit, however, depends on the magnitude of $\alpha$.

We finally examine the LIML estimator. (12.81) implies

$$
    \frac{1}{n} 𝒀^{\prime} 𝑴 _ {𝒁} 𝒀=\frac{1}{n} 𝒖^{\prime} 𝒖-\frac{1}{n} 𝒖^{\prime} 𝑷 _ {𝒁} 𝒖 \xrightarrow[p]{ }(1-\alpha) \Sigma .
$$

Similarly

$$
    \begin{aligned}
    \frac{1}{n} 𝒀^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 & =\bar{\beta}^{\prime} \Gamma^{\prime}\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right) \Gamma \bar{\beta}+\bar{\beta}^{\prime} \Gamma^{\prime}\left(\frac{1}{n} 𝒁^{\prime} 𝒖\right)+\left(\frac{1}{n} 𝒖^{\prime} 𝒁\right) \Gamma \bar{\beta}+\frac{1}{n} 𝒖^{\prime} 𝑷 _ {𝒁} 𝒖 \cr
    & \underset{d}{\longrightarrow} \bar{\beta}^{\prime} 𝑯 \bar{\beta}+\alpha \Sigma .
    \end{aligned}
$$

Hence

$$
    \widehat{\mu}=\min _ {\gamma} \frac{\gamma^{\prime} 𝒀^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 \gamma}{\gamma^{\prime} 𝒀^{\prime} 𝑴 _ {𝒁} 𝒀 \gamma} \underset{d}{\longrightarrow} \min _ {\gamma} \frac{\gamma^{\prime}\left(\bar{\beta}^{\prime} 𝑯 \bar{\beta}+\alpha \Sigma\right) \gamma}{\gamma^{\prime}(1-\alpha) \Sigma \gamma}=\frac{\alpha}{1-\alpha}
$$

and

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{liml}}-\beta & =\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-\widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒆-\widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝒆\right) \cr
    & \xrightarrow[d]{ }\left(𝑯+\alpha \Sigma _ {22}-\frac{\alpha}{1-\alpha}(1-\alpha) \Sigma _ {22}\right)^{-1}\left(\alpha \Sigma _ {2 e}-\frac{\alpha}{1-\alpha}(1-\alpha) \Sigma _ {2 e}\right) \cr
    & =𝑯^{-1} 0 \cr
    & =0 .
    \end{aligned}
$$

Thus LIML is consistent for $\beta$, unlike 2SLS.

We state these results formally.

**Note (addendum).** Mathematical completion: **Omitted hypotheses in the printed theorem statement** (Bekker (1994, Theorem 1); Chao and Swanson (2005, Theorem 2.1)): In addition to (12.74), (12.75), and (12.76), `Theorem 12.19` requires: (i) the signal convergence condition **(12.77)** ($n^{-1}\sum _ {i=1}^{n}\Gamma^{\prime}Z _ {i}Z _ {i}^{\prime}\Gamma \xrightarrow{p} 𝑯 \gt 0$, omitted from the theorem header even though $𝑯$ appears in the limits!); (ii) **$\alpha \in [0, 1)$** (strictly less than ${1}$: counterexample at $\alpha = 1$ with $\ell = n$ and invertible $𝒁 \in ℝ^{n \times n}$—then $𝑷 _ {𝒁} = 𝑰 _ {n}$ and $𝑴 _ {𝒁} = 0$, so $\widehat{\beta} _ {2\mathrm{sls}} = \widehat{\beta} _ {\mathrm{ols}} \xrightarrow{p} \beta + (𝑯 + \Sigma _ {22})^{-1}\Sigma _ {2e}$ matches the $\alpha = 1$ formula, whereas $\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} \equiv 0$ leaves $\widehat{\beta} _ {\mathrm{liml}}$ completely undefined!); (iii) row independence of $u _ {1}, \dots, u _ {n}$ *conditional on the full instrument matrix* $𝒁$ with **$𝔼[u _ {i} \mid 𝒁] = 0$** (strict conditional mean independence given $𝒁$, used in both (12.78) and the off-diagonal cross-product cancellation in the variance of $n^{-1}𝒖 _ {j}^{\prime}𝑷 _ {𝒁}𝒖 _ {k}$!), $\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$ w.p.a. 1 (so $\mathop{\mathrm{tr}}\nolimits(𝑷 _ {𝒁}) = \ell$), and **${\Sigma \gt 0}$** (so $(1 - \alpha)\Sigma \gt 0$ in the LIML denominator!). Also note two minor typography slips in the proof: in (12.79), read $\Gamma$ in place of $\bar{\Gamma}$ (there is no $X _ {1}$ in (12.73)), and in the LIML displays read $\overrightarrow{𝒀}$ for $𝒀$ and $\xrightarrow{p}$ for $\xrightarrow{d}$ (convergence in distribution to a constant equals convergence in probability by `hansen_2022_probabilitystatistics :: Result (8.2 convergence to a constant)`). Complete verification of three subtle steps in the proof: (1) In the conditional variance bound for $n^{-1}𝒖 _ {j}^{\prime}𝑷 _ {𝒁}𝒖 _ {k}$, under (12.75) ($𝔼[\Vert u _ {i}\Vert^{4} \mid 𝒁] \le B$), `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼[(u _ {ji}u _ {ki} - \Sigma _ {jk})^{2} \mid 𝒁] \le 𝔼[u _ {ji}^{2}u _ {ki}^{2} \mid 𝒁] \le 𝔼[\Vert u _ {i}\Vert^{4} \mid 𝒁] \le B$ and for $m \neq i$, $\vert 𝔼[u _ {ji}u _ {km}u _ {jm}u _ {ki} \mid 𝒁]\vert = \vert 𝔼[u _ {ji}u _ {ki} \mid 𝒁]𝔼[u _ {jm}u _ {km} \mid 𝒁]\vert = \Sigma _ {jk}^{2} \le \Sigma _ {jj}\Sigma _ {kk} \le B$ while $𝔼[u _ {ji}^{2}u _ {km}^{2} \mid 𝒁] = \Sigma _ {jj}\Sigma _ {kk} \le B$ (since $(𝔼[\Vert u _ {i}\Vert^{2} \mid 𝒁])^{2} \le 𝔼[\Vert u _ {i}\Vert^{4} \mid 𝒁] \le B$ by Jensen's inequality), justifying the factor $3B(\ell/n^{2}) \to 0$; Chebyshev / Markov conditional on $𝒁$ (`Result (Markov's Inequality (standard form) B.36)`) plus the law of iterated expectations (`Theorem 2.1`) applied to the conditional probabilities, whose bound $3B\ell/(n^{2}\epsilon^{2})$ is non-random, then yields unconditional convergence in probability (12.81)! (2) For the LIML minimum eigenvalue limit, write $\bar{\beta} := [\beta, 𝑰 _ {k}] \in ℝ^{k \times (1 + k)}$ so $\overrightarrow{𝒀} = [𝒀, 𝑿] = 𝒁\Gamma\bar{\beta} + 𝒖$. For any $\gamma = (\gamma _ {1}, \gamma _ {2}^{\prime})^{\prime} \in ℝ^{1 + k} \setminus \lbrace0\rbrace$, since $𝑯 \gt 0$ and $(1 - \alpha)\Sigma \gt 0$, we have $\frac{\gamma^{\prime}(\bar{\beta}^{\prime}𝑯\bar{\beta} + \alpha\Sigma)\gamma}{\gamma^{\prime}(1 - \alpha)\Sigma\gamma} = \frac{\alpha}{1 - \alpha} + \frac{\Vert 𝑯^{1/2}(\gamma _ {1}\beta + \gamma _ {2})\Vert^{2}}{(1 - \alpha)\gamma^{\prime}\Sigma\gamma} \ge \frac{\alpha}{1 - \alpha}$, with equality attained at $\gamma _ {0} = (1, -\beta^{\prime})^{\prime} \neq 0$ (where $\bar{\beta}\gamma _ {0} = \beta - \beta = 0$); Weyl/perturbation continuity of the minimum generalized eigenvalue (`Horn and Johnson (2012, Corollary 6.3.8)`) yields $\widehat{\mu} \xrightarrow{p} \frac{\alpha}{1 - \alpha}$! (3) *Fragility of LIML under heteroskedastic many instruments* (Chao and Swanson (2005, Section 3); Hausman, Newey, Woutersen, Chao, and Swanson (2012, Section 2)): If conditional homoskedasticity (12.74) fails so $𝔼[u _ {i}u _ {i}^{\prime} \mid 𝒁] = \Sigma _ {i}$ covaries with instrument leverage $P _ {i i}$, then $n^{-1}𝒖^{\prime}𝑷 _ {𝒁}𝒖 \approx n^{-1}\sum _ {i=1}^{n}P _ {ii}\Sigma _ {i}$ is no longer proportional to $n^{-1}𝒖^{\prime}𝑴 _ {𝒁}𝒖 \approx n^{-1}\sum _ {i=1}^{n}(1 - P _ {ii})\Sigma _ {i}$, rendering *both* 2SLS and LIML inconsistent while leave-one-out JIVE / HFUL estimators (`Definition (12.14 split-sample IV and jackknife IV estimators)`) remain consistent!

**Note.** The derivations of the probability limits for OLS, 2SLS, and LIML precede the theorem box in Section 12.37. In addition to (12.74)-(12.76) named in the theorem header, the probability limits and proof also maintain condition (12.77) ($n^{-1}\sum _ {i=1}^n \Gamma' Z _ i Z _ i' \Gamma \xrightarrow{p} 𝑯 \gt 0$), which defines $𝑯$. Section 12.37 Many Instruments. Source passage: Ch_12/Ch_12.md, lines 2952-2960; proof lines 2835-2950; manuscript p. 392.

**Note (references).** (1) Bekker, Paul A. (1994): “Alternative approximations to the distributions of instrumental variable estimators,” *Econometrica*, 62, 657-681. · [DOI 10.2307/2951662](https://doi.org/10.2307/2951662) (2) Chao, John C. and Norman R. Swanson (2005): “Consistent estimation with a large number of weak instruments,” *Econometrica*, 73, 1673-1692. · [DOI 10.1111/j.1468-0262.2005.00632.x](https://doi.org/10.1111/j.1468-0262.2005.00632.x) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Hausman, Jerry A., Whitney K. Newey, Tiemen Woutersen, John C. Chao, and Norman R. Swanson (2012): “Instrumental variable estimation with heteroskedasticity and many instruments,” *Quantitative Economics*, 3, 211-255. · [DOI 10.3982/qe89](https://doi.org/10.3982/qe89) (5) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/BekkerLimits.lean#L17-L167)

---

### Result (12.38 worst-case local-to-zero t-statistic distribution and noncentral chi-square tail probability)

**Depends on:** Definition (12.35 scalar homoskedastic model under complete identification failure), Definition (12.36 Staiger-Stock local-to-zero weak instrument specification), Theorem 12.18

**Regime.** i.i.d. scalar homoskedastic IV model (12.69)-(12.70) under local-to-zero first stage Gamma = n^{-1/2} mu

**Delivers.** worst-case (rho = 1) t-statistic representation S_1 = xi &#124;1 + xi/mu&#124; in (12.83), exact noncentral chi^2_1(mu^2/4) tail formula (12.84), and size-distortion threshold tau^2 = 1.70 for maximal size r = 0.15

**Statement.**
Can we use the distribution $S$ for inference on $\beta$ ? The distribution depends on two unknown parameters and neither is consistently estimable. This means we cannot use the distribution in (12.82) with $\rho$ and $\mu$ replaced with estimates. To eliminate the dependence on $\rho$ one possibility is to use the "worst case" value which turns out to be $\rho=1$. By worst-case we mean the value which causes the greatest distortion away from normal critical values. Setting $\rho=1$ we have the considerable simplification

$$
    S=S _ {1}=\xi\left\vert1+\frac{\xi}{\mu}\right\vert \qquad (12.83)
$$

where $\xi \sim \mathrm{N}(0,1)$. When the model is strongly identified (so $\vert\mu\vert$ is very large) then $S _ {1} \approx \xi$ is standard normal, consistent with classical theory. However when $\vert\mu\vert$ is very small (but non-zero) $\left\vert S _ {1}\right\vert \approx \xi^{2} / \mu$ (in the sense that this term dominates), which is a scaled $\chi _ {1}^{2}$ and quite far from normal. As ${\vert\mu\vert \rightarrow 0}$ we find the extreme case $\left\vert S _ {1}\right\vert \rightarrow _ {p} \infty$.

$$
    \begin{aligned}
    ℙ\left[\left\vert S _ {1}\right\vert \geq x\right] & =ℙ\left[\chi _ {1}^{2}\left(\frac{\mu^{2}}{4}\right) \geq \frac{\mu^{2}}{4}+x \mu\right]+ℙ\left[\chi _ {1}^{2}\left(\frac{\mu^{2}}{4}\right) \leq \frac{\mu^{2}}{4}-x \mu\right] \cr
    & =1-G\left(\frac{\mu^{2}}{4}+x \mu, \frac{\mu^{2}}{4}\right)+G\left(\frac{\mu^{2}}{4}-x \mu, \frac{\mu^{2}}{4}\right) \qquad (12.84)
    \end{aligned}
$$

where $G(u, \lambda)$ is the distribution function of $\chi _ {1}^{2}(\lambda)$. Hence the desired threshold $\tau^{2}$ solves

$$
    1-G\left(\frac{\tau^{2}}{4}+1.96 \tau, \frac{\tau^{2}}{4}\right)+G\left(\frac{\tau^{2}}{4}-1.96 \tau, \frac{\tau^{2}}{4}\right)=r
$$

**Referenced equations:**

$$
    \begin{aligned}
    & Y=X \beta+e  \qquad (12.69)\cr
    & X=Z \gamma+u
    \end{aligned}
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\left.\binom{e}{u} \right\rvert\thinspace Z\right]=\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right) . \qquad (12.70)
$$

**Proof.**
While the theory in Stock and Yogo allows for an arbitrary number of exogenous regressors and instruments, for the sake of clear exposition we will focus on the very simple case of no included exogenous variables ( $k _ {1}=0$ ) and just one exogenous instrument ( $\ell _ {2}=1$ ) which is model (12.69) from Section 12.35.

$$
    \begin{aligned}
    & Y=X \beta+e \cr
    & X=Z \Gamma+u .
    \end{aligned}
$$

Furthermore, as in Section 12.35 we assume conditional homoskedasticity and normalize the variances as in (12.70). Since the model is just-identified the 2SLS, LIML, and IV estimators are all equivalent.

The question of primary interest is to determine conditions on the reduced form under which the IV estimator of the structural equation is well behaved, and secondly, what statistical tests can be used to learn if these conditions are satisfied. As in Section 12.36 we assume that the reduced form coefficient $\Gamma$ is **local-to-zero**, specifically $\Gamma=n^{-1 / 2} \mu$. The asymptotic distribution of the IV estimator is presented in Theorem 12.18. Given the simplifying assumptions the result is

$$
    \widehat{\beta} _ {\mathrm{iv}}-\beta \underset{d}{\longrightarrow} \frac{\xi _ {e}}{\mu+\xi _ {2}}
$$

where $\left(\xi _ {e}, \xi _ {2}\right)$ are bivariate normal. For inference we also examine the behavior of the classical (homoskedastic) t-statistic for the IV estimator. Note

$$
    \begin{aligned}
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i} \widehat{\beta} _ {\mathrm{iv}}\right)^{2} \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2}-\frac{2}{n} \sum _ {i=1}^{n} e _ {i} X _ {i}\left(\widehat{\beta} _ {\mathrm{iv}}-\beta\right)+\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}\left(\widehat{\beta} _ {\mathrm{iv}}-\beta\right)^{2} \cr
    & \xrightarrow[d]{ } 1-2 \rho \frac{\xi _ {e}}{\mu+\xi _ {2}}+\left(\frac{\xi _ {e}}{\mu+\xi _ {2}}\right)^{2} .
    \end{aligned}
$$

Thus

$$
    T=\frac{\widehat{\beta} _ {\mathrm{iv}}-\beta}{\sqrt{\widehat{\sigma}^{2} \sum _ {i=1}^{n} z _ {i}^{2}} /\left\vert\sum _ {i=1}^{n} z _ {i} x _ {i}\right\vert} \underset{d}{\longrightarrow} \frac{\xi _ {1}}{\sqrt{1-2 \rho \frac{\xi _ {1}}{\mu+\xi _ {2}}+\left(\frac{\xi _ {1}}{\mu+\xi _ {2}}\right)^{2}}} \stackrel{\text{def}}{=} S . \qquad (12.82)
$$

In general, $S$ is non-normal and its distribution depends on the parameters $\rho$ and $\mu$.

The first step is to use the distribution (12.82) to determine the threshold $\tau^{2}$. Formally, the goal is to find the value of $\tau^{2}=\mu^{2}$ at which the asymptotic size of a nominal 5\% test is actually a given $r$ (e.g. $r=0.15)$, thus $ℙ\left[\left\vert S _ {1}\right\vert \geq 1.96\right] \leq r$. By some algebra and the quadratic formula the event $\vert\xi(1+\xi / \mu)\vert\lt x$ is the same as

$$
    \frac{\mu^{2}}{4}-x \mu\lt\left(\xi+\frac{\mu}{2}\right)^{2}\lt\frac{\mu^{2}}{4}+x \mu .
$$

The random variable between the inequalities is distributed $\chi _ {1}^{2}\left(\mu^{2} / 4\right)$, a noncentral chi-square with one degree of freedom and noncentrality parameter $\mu^{2} / 4$. Thus

or effectively

$$
    G\left(\frac{\tau^{2}}{4}+1.96 \tau, \frac{\tau^{2}}{4}\right)=1-r
$$

because $\tau^{2} / 4-1.96 \tau\lt0$ for relevant values of $\tau$. The numerical solution (computed with the non-central chi-square distribution function, e.g. `ncx2cdf` in MATLAB) is $\tau^{2}=1.70$ when $r=0.15$. (That is, the command

```matlab
ncx2cdf(1.7/4 + 1.96 * sqrt(1.7), 1, 1.7/4)
```

yields the answer `0.8500`. Stock and Yogo (2005) approximate the same calculation using simulation methods and report $\tau^{2}=1.82$.)

This calculation means that if the reduced form satisfies $\mu^{2} \geq 1.7$, or equivalently if $\Gamma^{2} \geq 1.7 / n$, then the asymptotic size of a nominal 5\% test on the structural parameter is no larger than 15\%.

To summarize the Stock-Yogo first step, we calculate the minimum value $\tau^{2}$ for $\mu^{2}$ sufficient to ensure that the asymptotic size of a nominal 5\% t-test does not exceed $r$, and find that $\tau^{2}=1.70$ for $r=0.15$.

**Note (printed slip).** In the derivation, equation (12.82) prints lowercase $z _ i^2$ and $z _ i x _ i$ in place of $Z _ i^2$ and $Z _ i X _ i$, writes $\xi _ 1$ in place of $\xi _ e$, and omits $\mathop{\mathrm{sgn}}\nolimits(\mu + \xi _ 2)$ in the numerator (which affects the sign of $S$ when $\mu + \xi _ 2 \lt 0$, though not $\vert S\vert$ or $\vert S _ 1\vert$ in (12.84)).

**Note (addendum).** Mathematical completion: Complete algebraic verification of (12.82)–(12.84) for all $\mu \in ℝ \setminus \lbrace0\rbrace$ and $x \gt 0$ (Staiger and Stock (1997, Section 3.C); Stock and Yogo (2005, Lemma 2)): (1) *Exact sign-preserving derivation of (12.82)–(12.83)*: Under the triangular array $X _ {ni} = n^{-1/2}\mu Z _ {i} + u _ {i}$, $Y _ {ni} = X _ {ni}\beta + e _ {i}$ with i.i.d. $(e _ {i}, u _ {i}, Z _ {i})$ satisfying $𝔼[(e _ {i}, u _ {i})^{\prime} \mid Z _ {i}] = 0$, (12.70), and $𝔼[Z _ {i}^{2}] = 1$, `Theorem 12.18` gives $(n^{-1/2}\sum _ {i=1}^{n}Z _ {i}e _ {i}, n^{-1/2}\sum _ {i=1}^{n}Z _ {i}X _ {ni})^{\prime} \xrightarrow{d} (\xi _ {e}, \mu + \xi _ {2})^{\prime}$ with $\mathop{\mathrm{Var}}\nolimits(\xi _ {e}) = \mathop{\mathrm{Var}}\nolimits(\xi _ {2}) = 1$, $\mathop{\mathrm{Cov}}\nolimits(\xi _ {e}, \xi _ {2}) = \rho$, and $\widehat{\beta} _ {\mathrm{iv}} - \beta \xrightarrow{d} \frac{\xi _ {e}}{\mu + \xi _ {2}}$. Multiplying numerator and denominator of $T$ by $n^{-1/2}$ gives $T \xrightarrow{d} S(\rho, \mu) := \frac{\xi _ {e}\mathop{\mathrm{sgn}}\nolimits(\mu + \xi _ {2})}{\sqrt{1 - 2\rho\frac{\xi _ {e}}{\mu + \xi _ {2}} + (\frac{\xi _ {e}}{\mu + \xi _ {2}})^{2}}}$. At $\rho = 1$, $\mathop{\mathrm{Var}}\nolimits(\xi _ {e} - \xi _ {2}) = 0 \implies \xi _ {e} = \xi _ {2} =: \xi \sim \mathrm{N}(0, 1)$ $ℙ$-a.s., so the radicand simplifies to $(1 - \frac{\xi}{\mu + \xi})^{2} = \frac{\mu^{2}}{(\mu + \xi)^{2}}$, giving $\sqrt{\cdots} = \frac{\vert\mu\vert}{\vert\mu + \xi\vert}$ and $S(1, \mu) = \frac{\xi\mathop{\mathrm{sgn}}\nolimits(\mu + \xi)\vert\mu + \xi\vert}{\vert\mu\vert} = \frac{\xi(\mu + \xi)}{\vert\mu\vert}$, whose absolute value $\vert S(1, \mu)\vert = \vert\xi\vert\cdot\vert1 + \xi/\mu\vert = \vert S _ {1}\vert$ matches (12.83) identically! (By symmetry $(-\xi) \stackrel{d}{=} \xi$, $\rho = -1$ gives the identical distribution for $\vert S(-1, \mu)\vert$, and for $x \ge 1$—such as $x = z _ {0.975} \approx 1.96$—Stock and Yogo (2005, Lemma 2) prove $\sup _ {\vert\rho\vert \le 1}ℙ(\vert S(\rho, \mu)\vert \ge x) = ℙ(\vert S _ {1}\vert \ge x)$ because $\vert\rho\vert = 1$ maximizes the probability that the estimated variance $\widehat{\sigma}^{2}$ collapses near $\mu + \xi _ {2} \approx 0$.) (2) *Sign-invariant form of (12.84)*: Replacing $\mu$ by ${\vert\mu\vert \gt 0}$ (since $\xi(1 + \xi/\mu) \stackrel{d}{=} (-\xi)(1 - \xi/\mu) = -\xi(1 + \xi/(-\mu))$ shows the law of $\vert S _ {1}\vert$ depends only on $\mu^{2}$! Notice that if ${\mu \lt 0}$ is plugged literally into $\frac{\mu^{2}}{4} + x\mu$ in (12.84), the upper and lower thresholds swap!), for any $x \gt 0$, $\vert S _ {1}\vert \lt x \iff \vert\xi^{2} + \vert\mu\vert\xi\vert \lt x\vert\mu\vert \iff -x\vert\mu\vert \lt \xi^{2} + \vert\mu\vert\xi \lt x\vert\mu\vert$. Completing the square by adding $\mu^{2}/4$ throughout gives $\frac{\mu^{2}}{4} - x\vert\mu\vert \lt (\xi + \frac{\vert\mu\vert}{2})^{2} \lt \frac{\mu^{2}}{4} + x\vert\mu\vert$. Since $\xi + \frac{\vert\mu\vert}{2} \sim \mathrm{N}(\frac{\vert\mu\vert}{2}, 1)$, its square $W := (\xi + \frac{\vert\mu\vert}{2})^{2} \sim \chi _ {1}^{2}(\frac{\mu^{2}}{4})$ (`Section 5.3`), proving $ℙ(\vert S _ {1}\vert \ge x) = 1 - G(\frac{\mu^{2}}{4} + x\vert\mu\vert, \frac{\mu^{2}}{4}) + G(\frac{\mu^{2}}{4} - x\vert\mu\vert, \frac{\mu^{2}}{4})$ (with $G(u, \lambda) = 0$ for $u \le 0$). At $x = 1.96$, the lower threshold $\frac{\tau^{2}}{4} - 1.96\vert\tau\vert$ is nonpositive whenever $\vert\tau\vert \le 4(1.96) = 7.84$ ($\tau^{2} \le 61.4656$), which holds with wide margin at the exact root $\tau^{2} \approx 1.703$ of $1 - G(\frac{\tau^{2}}{4} + 1.96\tau, \frac{\tau^{2}}{4}) = 0.15$.

**Note.** Section 12.38 derives the local-to-zero $t$-statistic limit (12.82), sets $\rho = 1$ to obtain (12.83), applies the quadratic-inequality transformation to obtain (12.84), and solves numerically for $\tau^2 = 1.70$. Footnote 1 on this passage defines the 'nominal size' of a test as its intended asymptotic rejection probability under strong instruments. Section 12.38 Testing for Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 3014-3020, 3036-3047; proof lines 2979-3012, 3028-3034, 3049-3065; manuscript p. 394-395.

**Note (references).** (1) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753) (2) Stock, James H. and Motohiro Yogo (2005): “Testing for weak instruments in linear IV regression,” in Donald W. K. Andrews and James H. Stock (editors), *Identification and Inference for Econometric Models: Essays in Honor of Thomas Rothenberg*, 80-108, Cambridge University Press. · [DOI 10.1017/cbo9780511614491.006](https://doi.org/10.1017/cbo9780511614491.006)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LATEAndWeakInstruments.lean#L187-L338)

---

[Previous part](part_12.md) · [Next part](part_14.md)
