[Probability and Statistics: records](../README.md) / [`examples_ch11`](../examples_ch11.md) / part 2 of 2

### Example (11.8 gamma)

**Depends on:** Procedure (11.7 parametric method of moments), Result (11.7 parametric moment estimator limit)

**Statement.**
**Example**: Gamma $(\alpha, \beta)$. The first two central moments are

$$
    \begin{aligned}
    𝔼[X] & =\frac{\alpha}{\beta} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{\alpha}{\beta^{2}} .
    \end{aligned}
$$

Solving for the parameters in terms of the moments we find

$$
    \begin{aligned}
    \alpha & =\frac{(𝔼[X])^{2}}{\mathop{\mathrm{var}}\nolimits[X]} \cr
    \beta & =\frac{𝔼[X]}{\mathop{\mathrm{var}}\nolimits[X]} .
    \end{aligned}
$$

The method-of-moments estimators are

$$
    \begin{aligned}
    & \widehat{\alpha}=\frac{\bar{X} _ {n}^{2}}{\widehat{\sigma}^{2}} \cr
    & \widehat{\beta}=\frac{\bar{X} _ {n}}{\widehat{\sigma}^{2}} .
    \end{aligned}
$$

To illustrate, consider estimation of the parameters using the wage observations. We have $\bar{X} _ {n}=31.9$ and $\widehat{\sigma}^{2}=834$. This implies $\widehat{\alpha}=1.2$ and $\widehat{\beta}=0.04$.

Now consider the asymptotic variance. Take $\widehat{\alpha}$. It can be written as

$$
    \begin{aligned}
    \widehat{\alpha} & =h\left(\widehat{\mu} _ {1}, \widehat{\mu} _ {2}\right)=\frac{\widehat{\mu} _ {1}^{2}}{\widehat{\mu} _ {2}-\widehat{\mu} _ {1}^{2}} \cr
    \widehat{\mu} _ {1} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i} \cr
    \widehat{\mu} _ {2} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2} .
    \end{aligned}
$$

The asymptotic variance is

$$
    V _ {\alpha}=𝑯^{\prime} 𝑽 𝑯
$$

where

$$
    𝑽=\left(\begin{array}{cc}
    \mathop{\mathrm{var}}\nolimits[X] & \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) \cr
    \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) & \mathop{\mathrm{var}}\nolimits\left[X^{2}\right]
    \end{array}\right)
$$

and $𝑯$ is the vector of derivatives of $h\left(\mu _ {1}, \mu _ {2}\right)$. To calculate it:

$$
    𝑯\left(\mu _ {1}, \mu _ {2}\right)=\binom{\frac{\partial}{\partial \mu _ {1}} \frac{\mu _ {1}^{2}}{\mu _ {2}-\mu _ {1}^{2}}}{\frac{\partial}{\partial \mu _ {2}} \frac{\mu _ {1}^{2}}{\mu _ {2}-\mu _ {1}^{2}}}=\binom{\frac{2 \mu _ {1} \mu _ {2}}{\left(\mu _ {2}-\mu _ {1}^{2}\right)^{2}}}{\frac{-2 \mu _ {1}^{2}}{\left(\mu _ {2}-\mu _ {1}^{2}\right)^{2}}}=\binom{\frac{2 𝔼[X]\left(\mathop{\mathrm{var}}\nolimits[X]+(𝔼[X])^{2}\right)}{\mathop{\mathrm{var}}\nolimits[X]^{2}}}{\frac{-2(𝔼[X])^{2}}{\mathop{\mathrm{var}}\nolimits[X]^{2}}}=\binom{2 \beta(1+\alpha)}{-2 \beta^{2}} .
$$

**Note (printed slip).** The opening sentence prints “The first two central moments are” before displaying 𝔼[X] = α/β and var[X] = α/β²; 𝔼[X] is the mean (first raw moment) and var[X] is the second central moment.

**Note (printed slip).** In the second row of H(μ₁, μ₂), differentiating μ₁²/(μ₂ − μ₁²) with respect to μ₂ is printed as −2μ₁²/(μ₂ − μ₁²)² = −2(𝔼[X])²/var[X]² = −2β²; omit the spurious factor of 2 throughout to read −μ₁²/(μ₂ − μ₁²)² = −(𝔼[X])²/var[X]² = −β².

**Note (addendum).** Mathematical completion: Requires support $x \gt 0$ and parameters ${\alpha \gt 0, \beta \gt 0}$ (`Definition (3.17 gamma distribution)`), with $\widehat{\sigma}^{2} \gt 0$ in finite samples (which holds with probability ${1}$ for $n \ge 2$ under any continuous distribution) and $𝔼[X^{4}] \lt \infty$ for semiparametric validity of `Result (11.7 parametric moment estimator limit)`. Completing the omitted evaluation under $X \sim \mathop{\mathrm{Gamma}}\nolimits(\alpha, \beta)$, raw moments $𝔼[X^{k}] = \beta^{-k}\prod _ {j=0}^{k-1}(\alpha + j)$ (`Result (3.17 gamma moments)`) give $\mathop{\mathrm{var}}\nolimits[X] = \alpha / \beta^{2}$, $\mathop{\mathrm{cov}}\nolimits(X, X^{2}) = 2\alpha(\alpha + 1) / \beta^{3}$, and $\mathop{\mathrm{var}}\nolimits[X^{2}] = 2\alpha(\alpha + 1)(2\alpha + 3) / \beta^{4}$; substituting the corrected derivative $𝑯 = (2\beta(1 + \alpha), -\beta^{2})^{\prime}$ yields the scale-free closed form $V _ {\alpha} = 𝑯^{\prime}𝑽𝑯 = 4\alpha(\alpha + 1)^{2} - 8\alpha(\alpha + 1)^{2} + 2\alpha(\alpha + 1)(2\alpha + 3) = 2\alpha(\alpha + 1)$ (and analogously $V _ {\beta} = \beta^{2}(2\alpha + 3) / \alpha$ for $\widehat{\beta} = \widehat{\mu} _ {1}/(\widehat{\mu} _ {2} - \widehat{\mu} _ {1}^{2})$, strictly exceeding the Gamma MLE Cramér-Rao bound of Newey and McFadden (1994, Theorem 5.1) because $\log X$ is omitted from $(X, X^{2}){}$).

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 552-610; manuscript p. 234-235.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Example (11.8 log normal)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.2 transformed sample mean)

**Statement.**
**Example**: Log Normal. The density is $f\left(x \mid \theta, v^{2}\right)=\frac{1}{\sqrt{2 \pi v^{2}}} x^{-1} \exp \left(-(\log x-\theta)^{2} / 2 v^{2}\right)$. Moments of $X$ can be calculated and matched to find estimators of $\theta$ and $v^{2}$. A simpler (and preferred) method is use the property that $\log X \sim \mathrm{\nobreakspace N}\left(\theta, v^{2}\right)$. Hence the mean and variance are $\theta$ and $v^{2}$, so moment estimators are the sample mean and variance of $\log X$. Thus

$$
    \begin{aligned}
    \widehat{\theta} & =\frac{1}{n} \sum _ {i=1}^{n} \log X _ {i} \cr
    \widehat{v}^{2} & =\frac{1}{n-1} \sum _ {i=1}^{n}\left(\log X _ {i}-\widehat{\theta}\right)^{2} .
    \end{aligned}
$$

Using the wage data we find $\widehat{\theta}=3.2$ and $\widehat{v}^{2}=0.43$.

**Note (addendum).** Mathematical completion: Requires support $x \gt 0$, $v^{2} \gt 0$ (`Definition (3.22 lognormal distribution)`), and $n \ge 2$ for $\widehat{v}^{2}$. Matching the sample mean and variance of $\log X$ is preferred over matching raw moments of $X$ ($𝔼[X] = e^{\theta + v^{2}/2}$, $𝔼[X^{2}] = e^{2\theta + 2v^{2}}$ by `Result (3.22 lognormal moments)`) because $(\widehat{\theta}, \frac{n-1}{n}\widehat{v}^{2})$ coincides with the exact lognormal MLE and attains the Cramér-Rao lower bound $\mathop{\mathrm{diag}}\nolimits(v^{2}, 2v^{4})$ (Newey and McFadden (1994, Theorem 5.1)), whereas raw-moment estimators depend on $X^{2}$ whose variance $e^{4\theta + 4v^{2}}(e^{4v^{2}} - 1)$ grows exponentially in $v^{2}$.

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 612-621; manuscript p. 235-236.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Example (11.8 scaled student t)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.5 central moments and sample analogs)

**Statement.**
**Example**: Scaled student t. $X$ has a scaled student t distribution if $T=(X-\theta) / v$ has a student $t$ distribution with degree of freedom parameter $r$. If $r\gt4$ the first four central moments of $X$ are

$$
    \begin{aligned}
    \mu & =\theta \cr
    \mu _ {2} & =\frac{r}{r-2} v^{2} \cr
    \mu _ {3} & =0 \cr
    \mu _ {4} & =\frac{3 r^{2}}{(r-2)(r-4)} v^{4} .
    \end{aligned}
$$

Inverting and using the fact that $\mu _ {4} \geq 3 \mu _ {2}$ (for the student t distribution) we can find that

$$
    \begin{aligned}
    \theta & =\mu \cr
    v^{2} & =\frac{\mu _ {4} \mu _ {2}}{2 \mu _ {4}-3 \mu _ {2}^{2}} \cr
    r & =\frac{4 \mu _ {4}-6 \mu _ {2}^{2}}{\mu _ {4}-3 \mu _ {2}^{2}} .
    \end{aligned}
$$

To estimate the parameters ( $\theta, v^{2}, r$ ) we can use the first, second and fourth moments. Let $\bar{X} _ {n}, \widehat{\sigma}^{2}$, and $\widehat{\mu} _ {4}$ be the sample mean, variance, and centered fourth moment. We have the moment equations

$$
    \begin{aligned}
    \widehat{\theta} & =\bar{X} _ {n} \cr
    \widehat{v}^{2} & =\frac{\widehat{\mu} _ {4} \widehat{\sigma}^{2}}{2 \widehat{\mu} _ {4}-3 \widehat{\sigma}^{4}} \cr
    \widehat{r} & =\frac{4 \widehat{\mu} _ {4}-6 \widehat{\sigma}^{4}}{\widehat{\mu} _ {4}-3 \widehat{\sigma}^{4}} .
    \end{aligned}
$$

Using the wage data we find $\widehat{\theta}=32, \widehat{v}^{2}=467$ and $\widehat{r}=4.55$. The point estimate for the degree of freedom parameter is only slightly above the threshold for a finite fourth moment.

**Note (printed slip).** The text prints “the first four central moments of X are” before listing μ = θ, μ₂, μ₃, and μ₄; the first entry μ = θ is the mean rather than a central moment, while μ₂, μ₃, and μ₄ are the second through fourth central moments.

**Note (printed slip).** Inverting the moments uses a condition printed as μ₄ ≥ 3μ₂; read μ₄ > 3μ₂² (or μ₄ ≥ 3μ₂²), matching the denominator μ₄ − 3μ₂² in the formula for r.

**Note (addendum).** Mathematical completion: Assumes scale $v \gt 0$ and $r \gt 4$ (`Definition (3.14 scaled Student t distribution)` and `Result (3.14 Student t moments)`). Writing the kurtosis $\kappa := \mu _ {4}/\mu _ {2}^{2} = \frac{3(r-2)}{r-4} = 3 + \frac{6}{r-4} \gt 3$ yields $r = 4 + \frac{6}{\kappa - 3} = \frac{4\mu _ {4} - 6\mu _ {2}^{2}}{\mu _ {4} - 3\mu _ {2}^{2}}$ and $v^{2} = \frac{r-2}{r}\mu _ {2} = \frac{\mu _ {4}\mu _ {2}}{2\mu _ {4} - 3\mu _ {2}^{2}}$. In finite samples, $\widehat{r} \gt 4$ and $\widehat{v}^{2} \gt 0$ require sample excess kurtosis $\widehat{\mu} _ {4} \gt 3\widehat{\sigma}^{4} \gt 0$ (which holds with probability tending to ${1}$ whenever $r \gt 4$). Crucially, while $r \gt 4$ ($𝔼[X^{4}] \lt \infty$) suffices for consistency $(\widehat{\theta}, \widehat{v}^{2}, \widehat{r}) \xrightarrow{p} (\theta, v^{2}, r)$ by Theorem 7.4 and Theorem 7.7, standard $\sqrt{n}$-asymptotic normality of $(\widehat{v}^{2}, \widehat{r})$ via `Result (11.7 parametric moment estimator limit)` requires $\mathop{\mathrm{var}}\nolimits[X^{4}] \lt \infty$, i.e. $𝔼[X^{8}] \lt \infty \iff r \gt 8$ (so at a true value near $\widehat{r} = 4.55 \in (4, 8]$, $\widehat{\mu} _ {4}$ and $\widehat{r}$ fail $\sqrt{n}$-normality and converge at the slower heavy-tailed rate $n^{1 - 4/r}$ to a non-Gaussian stable law).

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
    𝔼\left[\begin{array}{c}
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
    𝔼\left[m\left(X, \mu, \sigma^{2}\right)\right]=0 .
$$

The sample estimator of $𝔼\left[m\left(X, \mu, \sigma^{2}\right)\right]$ is

$$
    0=\bar{m} _ {n}\left(\mu, \sigma^{2}\right)=\binom{\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}-\sigma^{2}}{\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)} .
$$

The estimators $\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)$ solve

$$
    0=\bar{m} _ {n}\left(\widehat{\mu}, \widehat{\sigma}^{2}\right) .
$$

These are identical to the sample mean and variance.

**Note (printed slip).** The definition of the sample moment vector prints “0 = m̄ₙ(μ, σ²) = …”; omit the leading “0 =”, since m̄ₙ vanishes at the estimators (μ̂, σ̂²) in the next display rather than at the population parameters (μ, σ²).

**Note (addendum).** Mathematical completion: Well-posedness of $𝔼[m(X, \mu, \sigma^{2})]$ requires $𝔼[X^{2}] \lt \infty$, while Theorem 11.4 requires $𝔼\Vert m(X, \mu, \sigma^{2})\Vert^{2} \lt \infty \iff 𝔼[X^{4}] \lt \infty$ and $\sigma^{2} \gt 0$ for interiority in $ℝ \times (0, \infty)$. The sample equations form a sequential two-step system that solves uniquely for every sample: $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \widehat{\mu}) = 0$ gives $\widehat{\mu} = \bar{X} _ {n}$, and substituting $\widehat{\mu}$ into the first coordinate gives $\widehat{\sigma}^{2} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$. Moreover, evaluating the transposed Jacobian $𝑸 = 𝔼[\frac{\partial}{\partial(\mu, \sigma^{2})}m(X, \mu, \sigma^{2})^{\prime}]$ at the truth gives anti-diagonal $𝑸 = \bigl(\substack{0\cr -1}\mkern4mu \substack{-1\cr 0}\bigr)$ because the cross-derivative $𝔼[\frac{\partial}{\partial \mu}((X - \mu)^{2} - \sigma^{2})] = -2𝔼[X - \mu] = 0$ vanishes; by Newey and McFadden (1994, Theorem 6.1), first-step estimation of $\widehat{\mu}$ has zero first-order asymptotic effect on $\widehat{\sigma}^{2}$, recovering $𝑸^{-1\prime}\Omega 𝑸^{-1} = \bigl(\substack{\sigma^{2}\cr \mu _ {3}}\mkern4mu \substack{\mu _ {3}\cr \mu _ {4} - \sigma^{4}}\bigr)$ and matching `Example (11.4 variance)`.

**Note.** Section 11.9 Moment Equations. Source passage: Ch_11/Ch_11.md, lines 687-720; manuscript p. 237-238.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Example (Section 11.11 Euler Equation)

**Depends on:** Definition (11.9 moment equation estimator), Theorem 11.4, Definition (11.10 plug-in moment covariance estimator)

**Statement.**
The following is a simplified version of a classic economic model which leads to a nonlinear moment equation.

Take a consumer who consumes $C _ {t}$ in period $t$ and $C _ {t+1}$ in period $t+1$. Their utility is

$$
    U\left(C _ {t}, C _ {t+1}\right)=u\left(C _ {t}\right)+\frac{1}{\beta} u\left(C _ {t+1}\right)
$$

for some utility function $u(c)$ and some discount factor $\beta$. The consumer has the budget constraint

$$
    C _ {t}+\frac{C _ {t+1}}{R _ {t+1}} \leq W _ {t}
$$

where $W _ {t}$ is their endowment and $R _ {t+1}=1+r _ {t+1}$ is the uncertain return on investment.

The expected utility from consumption of $C _ {t}$ in period $t$ is

$$
    U^{\ast}\left(C _ {t}\right)=𝔼\left[u\left(C _ {t}\right)+\frac{1}{\beta} u\left(\left(W _ {t}-C _ {t}\right)\left(R _ {t+1}\right)\right)\right]
$$

where we have substituted the budget constraint for the second period. The first order condition for selection of $C _ {t}$ is

$$
    0=u^{\prime}\left(C _ {t}\right)-𝔼\left[\frac{R _ {t+1}}{\beta} u^{\prime}\left(C _ {t+1}\right)\right] .
$$

Suppose that the consumer's utility function is constant relative risk aversion $u(c)=c^{1-\alpha} /(1-\alpha)$. Then $u^{\prime}(c)=c^{-\alpha}$ and the above equation is

$$
    0=C _ {t}^{-\alpha}-𝔼\left[\frac{R _ {t+1}}{\beta} C _ {t+1}^{-\alpha}\right]
$$

which can be rearranged as

$$
    𝔼\left[R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha}-\beta\right]=0
$$

since $C _ {t}$ is treated as known (as it is selected by the consumer at time $t$ ).

For simplicity suppose that $\beta$ is known. Then the equation is the expectation of a nonlinear equation of consumption growth $C _ {t+1} / C _ {t}$, the return on investment $R _ {t+1}$, and the risk aversion parameter $\alpha$.

We can put this in the method of moments framework by defining

$$
    m\left(R _ {t+1}, C _ {t+1}, C _ {t}, \alpha\right)=R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha}-\beta .
$$

The population parameter satisfies

$$
    𝔼\left[m\left(R _ {t+1}, C _ {t+1}, C _ {t}, \alpha\right)\right]=0 .
$$

The sample estimator of $𝔼[m(X, \alpha)]$ is

$$
    \bar{m} _ {n}(\alpha)=\frac{1}{n} \sum _ {t=1}^{n} R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha}-\beta .
$$

The estimator $\widehat{\alpha}$ solves

$$
    \bar{m} _ {n}(\widehat{\alpha})=0 .
$$

The solution is found numerically. The function $\bar{m} _ {n}(\alpha)$ tends to be monotonic in $\alpha$ so there is a unique solution $\widehat{\alpha}$.

The asymptotic distribution of the method of moments estimator is

$$
    \sqrt{n}(\widehat{\alpha}-\alpha) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, V)
$$

$$
    V=\frac{\mathop{\mathrm{var}}\nolimits\left[R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha}-\beta\right]}{\left(𝔼\left[R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha} \log \left(\frac{C _ {t+1}}{C _ {t}}\right)\right]\right)^{2}} .
$$

The asymptotic variance can be estimated by

$$
    \widehat{V}=\frac{\frac{1}{n} \sum _ {t=1}^{n}\left(R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\widehat{\alpha}}-\frac{1}{n} \sum _ {t=1}^{n} R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\widehat{\alpha}}\right)^{2}}{\left(\frac{1}{n} \sum _ {t=1}^{n} R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\widehat{\alpha}} \log \left(\frac{C _ {t+1}}{C _ {t}}\right)\right)^{2}} .
$$

**Note (addendum).** Mathematical completion: Requires $C _ {t} \gt 0$, $C _ {t+1} \gt 0$, $R _ {t+1} \gt 0$ a.s., and ${\beta \gt 0}$ (at $\alpha = 1$, CRRA utility is interpreted by its limit $u(c) = \log c$, preserving $u^{\prime}(c) = c^{-1} = c^{-\alpha}$ so $m(X, \alpha)$ is $C^{\infty}$ in $\alpha \in ℝ$; cf. Hansen and Singleton (1982) and `hansen_2022_econometrics :: Definition (13.27 conditional moment equation model)`). Deriving the Euler equation assumes an interior optimum $C _ {t} \in (0, W _ {t})$ with integrable dominance (Newey and McFadden (1994, Lemma 3.6)) to differentiate under the $\text{period-}t$ conditional expectation $𝔼 _ {t}[\cdot]$, after which the Law of Iterated Expectations (Theorem 4.13) yields the unconditional moment $𝔼[R _ {t+1}(C _ {t+1}/C _ {t})^{-\alpha} - \beta] = 0$. Regarding global monotonicity of $\bar{m} _ {n}(\alpha)$: $\bar{m} _ {n}^{\prime}(\alpha) = -\frac{1}{n}\sum _ {t=1}^{n}R _ {t+1}(C _ {t+1}/C _ {t})^{-\alpha}\log(C _ {t+1}/C _ {t})$ and $\bar{m} _ {n}^{\prime\prime}(\alpha) = \frac{1}{n}\sum _ {t=1}^{n}R _ {t+1}(C _ {t+1}/C _ {t})^{-\alpha}[\log(C _ {t+1}/C _ {t})]^{2} \ge 0$, so $\bar{m} _ {n}$ is globally strictly decreasing (with unique root on $ℝ$) if $C _ {t+1}/C _ {t} \gt 1$ for all $t$, whereas if $C _ {t+1}/C _ {t}$ takes values both ${\gt 1}$ and ${\lt 1}$ then $\lim _ {\alpha \to \pm\infty}\bar{m} _ {n}(\alpha) = +\infty$ so $\bar{m} _ {n}$ is U-shaped strictly convex rather than globally monotonic, requiring restriction to a compact interval $B$ on which $\alpha _ {0}$ is uniquely identified and $Q = -𝔼[R _ {t+1}(C _ {t+1}/C _ {t})^{-\alpha _ {0}}\log(C _ {t+1}/C _ {t})] \ne 0$ (Newey and McFadden (1994, Theorem 3.4)). Finally, Theorem 11.4 assumes i.i.d. draws $(R _ {t+1}, C _ {t+1}/C _ {t})$ (in time series, rational-expectations Euler errors form a martingale difference sequence $𝔼 _ {t}[m _ {t+1}(\alpha _ {0})] = 0$ with zero autocorrelation, so Hall and Heyde (1980, Theorem 3.2) delivers the identical asymptotic variance $V = \Omega / Q^{2}$ under stationary ergodicity), and when $\bar{m} _ {n}(\widehat{\alpha}) = 0$ the sample mean subtracted in the numerator of $\widehat{V}$ equals $\beta$, matching $\widehat{\Omega}$.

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
To illustrate, consider estimation of the median wage from the dataset reported in Table 6.1. In this example, $n=20$ and $\alpha=0.5$. Thus $n \alpha=10$ is an integer. The $10^{t h}$ order statistic for the wage (the $10^{t h}$ smallest observed wage) is $\mathit{wage} _ {(10)}=23.08$. This is the empirical median $\widehat{q}(0.5)=23.08$. To estimate the 0.66 quantile of this distribution, $n \alpha=13.2$, so we round up to 14 . The $14^{t h}$ order statistic (and empirical 0.66 quantile) is $\widehat{q}(0.66)=31.73$.

Figure 11.3(b) displays the empirical quantile function of the 20-observation sample from Figure 11.3(a). It is a step function with steps at 1/20, 2/20, etc. The height of the function at each step is the associated order statistic.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 934-936; manuscript p. 242.

---

### Example (11.13 median log wage)

**Depends on:** Example (11.13 empirical wage quantiles), Result (11.13 quantile equivariance)

**Statement.**
To illustrate with our empirical example, the log of the median wage is $\log (\widehat{q}(0.5))=\log (23.08)=3.14$. This equals the $10^{t h}$ order statistic of the log(wage) observations. The two are identical because of the equivariance property.

**Note (addendum).** Mathematical completion: Requires positive observations $X _ {i} \gt 0$ and relies specifically on the Type 1 order-statistic median $\widehat{q}^{1}(0.5) = X _ {(10)}$ (Theorem 11.6); for the interpolated Type 2/5/7 median $\frac{1}{2}(X _ {(10)} + X _ {(11)})$ of `Example (11.13 wage quantile interpolation)`, strict concavity of $\log$ (Theorem 2.9) gives $\log(\frac{1}{2}(X _ {(10)} + X _ {(11)})) \gt \frac{1}{2}(\log X _ {(10)} + \log X _ {(11)})$ whenever $X _ {(10)} \ne X _ {(11)}$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 940-940; manuscript p. 242.

---

### Example (11.13 wage quantile interpolation)

**Depends on:** Definition (11.13 quantile estimator types), Example (11.13 empirical wage quantiles)

**Statement.**
To illustrate, consider again estimation of the median wage from Table 6.1. The $10^{t h}$ and $11^{t h}$ order statistics are 23.08 and 24.04, respectively, and $n \alpha=10$ is an integer, so the empirical quantile interval for the median is [23.08,24.04]. The point estimates are $\widehat{q}^{1}(0.5)=23.08$ and $\widehat{q}^{2}(0.5)=\widehat{q}^{5}(0.5)=\widehat{q}^{7}(0.5)=23.56$.

Consider the 0.66 quantile. The point estimates are $\widehat{q}^{1}(0.66)=\widehat{q}^{2}(0.66)=31.73, \widehat{q}^{5}(0.66)=31.15$, and $\hat{q}^{7}(0.66)=30.85$. Note that the latter two are smaller than the empirical quantile 31.73.

The differences can be greatest at the extreme quantiles. Consider the 0.95 quantile. The empirical quantile is the $19^{t h}$ order statistic $\widehat{q}^{1}(0.95)=43.08$. $\widehat{q}^{2}(0.95)=\widehat{q}^{5}(0.95)=48.85$ is average of the $19^{t h}$ and $20^{t h}$ order statistics, and $\widehat{q}^{7}(0.95)=43.65$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 966-970; manuscript p. 243.

---

[Previous part](part_01.md) · End of [`examples_ch11`](../examples_ch11.md)
