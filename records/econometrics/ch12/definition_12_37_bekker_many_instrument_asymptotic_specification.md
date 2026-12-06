[Econometrics: records](../README.md) / [`ch12`](README.md)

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
