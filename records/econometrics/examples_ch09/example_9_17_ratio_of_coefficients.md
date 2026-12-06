[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.17 ratio of coefficients)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.2 absolute t-statistic)

**Statement.**
This point can be illustrated through an example based on Gregory and Veall (1985). Take the model

$$
    Y =\beta _ {0}+X _ {1} \beta _ {1}+X _ {2} \beta _ {2}+e \qquad (9.14)
$$

$$
    𝔼[X e] =0
$$

and the hypothesis $ℍ _ {0}: \frac{\beta _ {1}}{\beta _ {2}}=\theta _ {0}$ where $\theta _ {0}$ is a known constant. Equivalently, define $\theta=\beta _ {1} / \beta _ {2}$ so the hypothesis can be stated as $ℍ _ {0}: \theta=\theta _ {0}$.

Let $\widehat{\beta}=\left(\widehat{\beta} _ {0}, \widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ be the least squares estimator of (9.14), let $\widehat{𝑽} _ {\widehat{\beta}}$ be an estimator of the covariance matrix for $\widehat{\beta}$ and set $\widehat{\theta}=\widehat{\beta} _ {1} / \widehat{\beta} _ {2}$. Define

$$
    \widehat{𝑹} _ {1}=\left(\begin{array}{c}
    0 \cr
    \frac{1}{\widehat{\beta} _ {2}} \cr
    -\frac{\widehat{\beta} _ {1}}{\widehat{\beta} _ {2}^{2}}
    \end{array}\right)
$$

so that the standard error for $\widehat{\theta}$ is $s(\widehat{\theta})=\left(\widehat{𝑹} _ {1}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹} _ {1}\right)^{1 / 2}$. In this case a t-statistic for $ℍ _ {0}$ is

$$
    T _ {1}=\frac{\left(\frac{\widehat{\beta} _ {1}}{\widehat{\beta} _ {2}}-\theta _ {0}\right)}{s(\widehat{\theta})} .
$$

An alternative statistic can be constructed through reformulating the null hypothesis as

$$
    ℍ _ {0}: \beta _ {1}-\theta _ {0} \beta _ {2}=0 .
$$

A t-statistic based on this formulation of the hypothesis is

$$
    T _ {2}=\frac{\widehat{\beta} _ {1}-\theta _ {0} \widehat{\beta} _ {2}}{\left(𝑹 _ {2}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} 𝑹 _ {2}\right)^{1 / 2}}
$$

where

$$
    𝑹 _ {2}=\left(\begin{array}{c}
    0 \cr
    1 \cr
    -\theta _ {0}
    \end{array}\right) .
$$

To compare $T _ {1}$ and $T _ {2}$ we perform another simple Monte Carlo simulation. We let $X _ {1}$ and $X _ {2}$ be mutually independent $\mathrm{N}(0,1)$ variables, $e$ be an independent $\mathrm{N}\left(0, \sigma^{2}\right)$ draw with $\sigma=3$, and normalize $\beta _ {0}=0$ and $\beta _ {1}=1$. This leaves $\beta _ {2}$ as a free parameter along with sample size $n$. We vary $\beta _ {2}$ among 0.1, 0.25, 0.50, 0.75, and 1.0 and $n$ among 100 and 500.

The one-sided Type I error probabilities $ℙ[T\lt-1.645]$ and $ℙ[T\gt1.645]$ are calculated from 50,000 simulated samples. The results are presented in Table 9.3. Ideally, the entries in the table should be 0.05. However, the rejection rates for the $T _ {1}$ statistic diverge greatly from this value, especially for small values of $\beta _ {2}$. The left tail probabilities $ℙ\left[T _ {1}\lt-1.645\right]$ greatly exceed 5\%, while the right tail probabilities $ℙ\left[T _ {1}\gt1.645\right]$ are close to zero in most cases. In contrast, the rejection rates for the $T _ {2}$ statistic are invariant to the value of $\beta _ {2}$ and equal 5\% for both sample sizes. The implication of Table 9.3 is that the two t-ratios have dramatically different sampling behavior.

Table 9.3: Type I Error Probability of Asymptotic 5\% t-tests

| $\beta _ {2}$ | $n=100$ | &nbsp; | &nbsp; | &nbsp; | $n=500$ | &nbsp; | &nbsp; | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | $ℙ(T\lt-1.645)$ | &nbsp; | $ℙ(T\gt1.645)$ | &nbsp; | $ℙ(T\lt-1.645)$ | &nbsp; | $ℙ(T\gt1.645)$ | &nbsp; |
| &nbsp; | $T _ {1}$ | $T _ {2}$ | $T _ {1}$ | $T _ {2}$ | $T _ {1}$ | $T _ {2}$ | $T _ {1}$ | $T _ {2}$ |
| 0.10 | 0.47 | 0.05 | 0.00 | 0.05 | 0.28 | 0.05 | 0.00 | 0.05 |
| 0.25 | 0.27 | 0.05 | 0.00 | 0.05 | 0.16 | 0.05 | 0.00 | 0.05 |
| 0.50 | 0.14 | 0.05 | 0.00 | 0.05 | 0.12 | 0.05 | 0.00 | 0.05 |
| 0.75 | 0.03 | 0.05 | 0.00 | 0.05 | 0.08 | 0.05 | 0.01 | 0.05 |
| 1.00 | 0.00 | 0.05 | 0.00 | 0.05 | 0.03 | 0.05 | 0.03 | 0.05 |


Rejection frequencies from 50,000 simulated random samples.

**Note (addendum).** Mathematical completion (algebraic proof of the Table 9.3 tail asymmetry in Gregory and Veall (1985) and exact pivotality of $T _ {2}$): First, $ℍ _ {0} : \beta _ {1}/\beta _ {2} = \theta _ {0}$ requires $\beta _ {2} \neq 0$ (and $T _ {1}$ requires $\widehat{\beta} _ {2} \neq 0$), whereas $\beta _ {1} - \theta _ {0}\beta _ {2} = 0$ is defined on all of $ℝ^{3}$. Second, in the normal Monte Carlo DGP ($\beta _ {1} = 1, \beta _ {2} \gt 0, \theta _ {0} = 1/\beta _ {2} \gt 0$, independent $X _ {1}, X _ {2} \sim \mathrm{N}(0, 1)$ and $e \sim \mathrm{N}(0, \sigma^{2})$ with $\sigma = 3$), conditional on $𝑿$ (`Theorem 5.8`), $T _ {2}$ computed with the homoskedastic covariance estimator has an **exact** Student $t _ {n-3}$ null distribution completely free of $(\beta _ {1}, \beta _ {2}, \sigma^{2})$, explaining why $ℙ[T _ {2} \lt -1.645] = ℙ[T _ {2} \gt 1.645] = ℙ[t _ {n-3} \gt 1.645] \approx 0.0516$ ($n = 100$) and ${0.0503}$ ($n = 500$) across every row of Table 9.3! By contrast, using the diagonal population approximation $\widehat{𝑽} _ {\widehat{\beta},(1,2)} \approx \tau^{2}𝑰 _ {2}$ ($\tau = \sigma/\sqrt{n} = 0.30$ at $n = 100$), $s(\widehat{\theta}) \approx \frac{\tau}{\widehat{\beta} _ {2}^{2}}\sqrt{\widehat{\beta} _ {1}^{2} + \widehat{\beta} _ {2}^{2}}$ gives $T _ {1} \approx \frac{\mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {2})(\widehat{\beta} _ {1} - \theta _ {0}\widehat{\beta} _ {2})\vert\widehat{\beta} _ {2}\vert}{\tau\sqrt{\widehat{\beta} _ {1}^{2} + \widehat{\beta} _ {2}^{2}}}$: on the high-probability event $\lbrace\widehat{\beta} _ {1} \gt 0\rbrace$ ($ℙ[\widehat{\beta} _ {1} \gt 0] \approx \Phi(1/0.30) = 0.9996$), $T _ {1}$ can be positive *only* when $0 \lt \widehat{\beta} _ {2} \lt \beta _ {2}\widehat{\beta} _ {1}$, where setting $u := \widehat{\beta} _ {2}/\widehat{\beta} _ {1} \gt 0$ yields the deterministic ceiling $T _ {1} \approx \frac{\widehat{\beta} _ {1}}{\tau}\frac{u(1 - \theta _ {0}u)}{\sqrt{1 + u^{2}}} \lt \frac{\widehat{\beta} _ {1}}{\tau}\max _ {u \gt 0}[u(1 - \theta _ {0}u)] = \frac{\beta _ {2}\widehat{\beta} _ {1}}{4\tau}$! At $\beta _ {2} = 0.10, n = 100$ ($\tau = 0.30$), this upper bound is $\frac{\widehat{\beta} _ {1}}{12}$, so $T _ {1} \gt 1.645$ would require $\widehat{\beta} _ {1} \gt 19.74$ (${\gt 62}$ standard deviations above ${1}$), proving why $ℙ[T _ {1} \gt 1.645] \approx 0.00$, whereas *both* $\lbrace\widehat{\beta} _ {2} \gt \beta _ {2}\widehat{\beta} _ {1}\rbrace$ and the sign-flip event $\lbrace\widehat{\beta} _ {2} \lt 0 \lt \widehat{\beta} _ {1}\rbrace$ (probability $\approx \Phi(-0.10/0.30) \approx 0.37$, where $\widehat{\beta} _ {1}/\widehat{\beta} _ {2} \lt 0 \lt \theta _ {0}$) push $T _ {1}$ negative and inflate $ℙ[T _ {1} \lt -1.645] \approx 0.47$ (Nelson and Savin (1990)).

**Note.** Section 9.17 Problems with Tests of Nonlinear Hypotheses. Source passage: Ch_09/Ch_09.md, lines 647-673, 694-718, 722-735; manuscript p. 239-241.

**Note (references).** (1) Gregory, Allan W. and Michael R. Veall (1985): “On formulating Wald tests of nonlinear restrictions,” *Econometrica*, 53, 1465-1468. · [DOI 10.2307/1913221](https://doi.org/10.2307/1913221) (2) Nelson, Forrest D. and N. E. Savin (1990): “The danger of extrapolating asymptotic local power,” *Econometrica*, 58, 977-981. · [DOI 10.2307/2938360](https://doi.org/10.2307/2938360)
