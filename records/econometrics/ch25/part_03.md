[Econometrics: records](../README.md) / [`ch25`](../ch25.md) / part 3 of 3

### Definition (25.8 logit and probit covariance matrix estimators)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 population Hessian matrices), Definition (25.7 score variance matrices)

**Statement.**
For the logit model define $\widehat{\Lambda} _ {i}=\Lambda\left(X _ {i}^{\prime} \widehat{\beta}^{\text {logit }}\right)$ and

$$
    \begin{aligned}
    & \widehat{𝑸} _ {\text {logit }}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\Lambda} _ {i}\left(1-\widehat{\Lambda} _ {i}\right) \cr
    & \widehat{\Omega} _ {\text {logit }}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(Y _ {i}-\widehat{\Lambda} _ {i}\right)^{2} .
    \end{aligned}
$$

The sandwich covariance matrix estimator for $𝑽 _ {\text {logit }}$ is $\widehat{𝑽} _ {\text {logit }}=\widehat{𝑸} _ {\text {logit }}^{-1} \widehat{\Omega} _ {\text {logit }} \widehat{𝑸} _ {\text {logit }}^{-1}$. Under the assumption of correct specification we may alternatively use $\widehat{𝑽} _ {\text {logit }}^{0}=\widehat{𝑸} _ {\text {logit }}^{-1}$.

For the probit model define $\widehat{\mu} _ {i}=Z _ {i}^{\prime} \widehat{\beta}^{\text {probit }}, \widehat{\lambda} _ {i}=\lambda\left(\widehat{\mu} _ {i}\right)$, and

$$
    \begin{aligned}
    & \widehat{𝑸} _ {\text {probit }}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\lambda} _ {i}\left(\widehat{\mu} _ {i}+\widehat{\lambda} _ {i}\right) \cr
    & \widehat{\Omega} _ {\text {probit }}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\lambda} _ {i}^{2} .
    \end{aligned}
$$

The sandwich covariance matrix estimator for $𝑽 _ {\text {probit }}$ is $\widehat{𝑽} _ {\text {probit }}=\widehat{𝑸} _ {\text {probit }}^{-1} \widehat{\Omega} _ {\text {probit }} \widehat{𝑸} _ {\text {probit }}^{-1}$. Under the assumption of correct specification we may alternatively use

$$
    \widehat{𝑸} _ {\text {probit }}^{0}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \lambda\left(X^{\prime} \widehat{\beta}^{\text {probit }}\right) \lambda\left(-X^{\prime} \widehat{\beta}^{\text {probit }}\right)
$$

and $\widehat{𝑽} _ {\text {probit }}^{0}=\left(\widehat{𝑸}^{0}\right)^{-1}$.

**Note (printed slip).** In the display defining $\widehat{𝑸} _ {\text{probit}}^{0}$, the summand prints $\lambda(X'\widehat{\beta}^{\text{probit}})\lambda(-X'\widehat{\beta}^{\text{probit}})$ without the observation subscript $i$ on $X$; read $\lambda(X _ i'\widehat{\beta}^{\text{probit}})\lambda(-X _ i'\widehat{\beta}^{\text{probit}})$, and in $\widehat{𝑽} _ {\text{probit}}^{0} = (\widehat{𝑸}^{0})^{-1}$ read $(\widehat{𝑸} _ {\text{probit}}^{0})^{-1}$.

**Note (addendum).** Mathematical completion: For any finite $\widehat{\beta} \in ℝ^{k}$, strict positivity of $\widehat{\Lambda} _ {i}(1 - \widehat{\Lambda} _ {i})$, $\widehat{\lambda} _ {i}(\widehat{\mu} _ {i} + \widehat{\lambda} _ {i}) = H _ {\mathrm{probit}}(\widehat{\mu} _ {i})$, and $\lambda(X _ {i}^{\prime}\widehat{\beta}^{\mathrm{probit}})\lambda(-X _ {i}^{\prime}\widehat{\beta}^{\mathrm{probit}})$ implies that $\widehat{𝑸} _ {\mathrm{logit}}$, $\widehat{𝑸} _ {\mathrm{probit}}$, and $\widehat{𝑸} _ {\mathrm{probit}}^{0}$ are symmetric positive definite (hence invertible) if and only if $\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$), while $\widehat{\Omega} _ {\mathrm{logit}}, \widehat{\Omega} _ {\mathrm{probit}} \ge 0$ ensure $\widehat{𝑽} _ {\mathrm{logit}}, \widehat{𝑽} _ {\mathrm{probit}} \ge 0$ and $\widehat{𝑽} _ {\mathrm{logit}}^{0}, \widehat{𝑽} _ {\mathrm{probit}}^{0} \gt 0$. Under `Theorem 25.3` (resp. `Theorem 25.4`), on any compact ball $\overline{B}(\beta _ {0}, r)$ the summands of $\widehat{𝑸}$ and $\widehat{\Omega}$ are a.s. continuous in $\beta$ with $L^{1}$ envelopes $\frac{1}{4}\Vert X _ {i}\Vert^{2}$ and $\Vert X _ {i}\Vert^{2}$ for logit (resp. $\Vert X _ {i}\Vert^{2}$ and $2\Vert X _ {i}\Vert^{2} + 2(\Vert\beta _ {0}\Vert + r)^{2}\Vert X _ {i}\Vert^{4}$ for probit), so `Theorem 22.2` (ULLN) and `Theorem 6.6` yield $\widehat{𝑽} _ {\mathrm{logit}} \xrightarrow{p} 𝑽 _ {\mathrm{logit}}$ and $\widehat{𝑽} _ {\mathrm{probit}} \xrightarrow{p} 𝑽 _ {\mathrm{probit}}$ under arbitrary misspecification. By contrast, under misspecification $\widehat{𝑽} _ {\mathrm{logit}}^{0} \xrightarrow{p} 𝑸 _ {\mathrm{logit}}^{-1} \ne 𝑽 _ {\mathrm{logit}}$, and $\widehat{𝑸} _ {\mathrm{probit}}^{0}$ does not even converge to $𝑸 _ {\mathrm{probit}}$ because $𝔼[H _ {\mathrm{probit}}(Z^{\prime}\beta^{\mathrm{probit}}) \mid X] \ne \lambda(X^{\prime}\beta^{\mathrm{probit}})\lambda(-X^{\prime}\beta^{\mathrm{probit}})$ when $P(X) \ne \Phi(X^{\prime}\beta^{\mathrm{probit}})$.

**Note.** Section 25.8 Covariance Matrix Estimation. Source passage: Ch_25/Ch_25.md, lines 398-424; manuscript p. 820.

---

### Definition (25.9 average marginal effect and estimators)

**Depends on:** Definition (25.2 marginal effect), Definition (25.3 binary choice index model), Definition (25.5 binary choice log-likelihood and MLE)

**Statement.**
Take the index model $ℙ[Y=1 \mid X=x]=G\left(x^{\prime} \beta\right)$ when $x$ does not include nonlinear transformations. In this case the marginal effects are

$$
    \delta(x)=\frac{\partial}{\partial x} P(x)=\beta g\left(x^{\prime} \beta\right) .
$$

This varies with $x$. For example, in Figure 25.1 we see that the marginal effect of age on marriage probability is about 0.06 per year for ages between 20 and 30, but is close to zero for ages above 40.

For reporting it is typical to calculate an "average" value. There are more than one way to do so. The most common is the **average marginal effect**

$$
    \mathrm{AME}=𝔼[\delta(X)]=\beta 𝔼\left[g\left(X^{\prime} \beta\right)\right] .
$$

An estimator of $\delta(x)$ is $\widehat{\delta}(x)=\widehat{\beta} g\left(x^{\prime} \widehat{\beta}\right)$. An estimator of the AME is

$$
    \widehat{\mathrm{AME}}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{\delta}\left(X _ {i}\right)=\widehat{\beta} \frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}^{\prime} \widehat{\beta}\right) .
$$

When the vector $X$ includes nonlinear transformations the marginal effects need to be carefully defined. For example, in the model $ℙ[Y=1 \mid X=x]=G\left(\beta _ {0}+\beta _ {1} x+\cdots+\beta _ {p} x^{p}\right)$ the marginal effect is

$$
    \delta(x)=\left(\beta _ {1}+\cdots+p \beta _ {p} x^{p-1}\right) g\left(\beta _ {0}+\beta _ {1} x+\cdots+\beta _ {p} x^{p}\right) .
$$

An estimator of $\delta(x)$ is

$$
    \widehat{\delta}(x)=\left(\widehat{\beta} _ {1}+\cdots+p \widehat{\beta} _ {p} x^{p-1}\right) g\left(\widehat{\beta} _ {0}+\widehat{\beta} _ {1} x+\cdots+\widehat{\beta} _ {p} x^{p}\right) .
$$

An estimator of the AME is $\widehat{\mathrm{AME}}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{\delta}\left(X _ {i}\right)$.

**Note (addendum).** Mathematical completion: Assume $G \in C^{2}(ℝ)$ with bounded derivatives $\Vert g\Vert _ {\infty} + \Vert g^{\prime}\Vert _ {\infty} \lt \infty$ (for logit, $g \le 1/4$ and $\vert g^{\prime}\vert \le 1/(6\sqrt{3})$; for probit, $\phi \le (2\pi)^{-1/2}$ and $\vert u\phi(u)\vert \le (2\pi e)^{-1/2}$) and the conditions of `Theorem 25.3` or `Theorem 25.4` with $\sqrt{n}(\widehat{\beta} - \beta _ {0}) = n^{-1/2}\sum _ {i=1}^{n}\psi _ {\beta, i} + o _ {p}(1)$, where $\psi _ {\beta, i} := 𝑸^{-1}Z _ {i}h(Z _ {i}^{\prime}\beta _ {0})$. At a fixed covariate point $x \in ℝ^{k}$, $\delta(x, \beta) = \beta g(x^{\prime}\beta)$ has $k \times k$ Jacobian $D _ {\beta}\delta(x, \beta) = g(x^{\prime}\beta)𝑰 _ {k} + g^{\prime}(x^{\prime}\beta)\beta x^{\prime}$, so `Theorem 6.8` (delta method) gives $\sqrt{n}(\widehat{\delta}(x) - \delta(x, \beta _ {0})) \xrightarrow{d} \mathrm{N}(0, D _ {\beta}\delta(x, \beta _ {0})𝑽D _ {\beta}\delta(x, \beta _ {0})^{\prime})$. By contrast, $\widehat{\mathrm{AME}} = n^{-1}\sum _ {i=1}^{n}\delta(X _ {i}, \widehat{\beta})$ is a two-step estimator whose asymptotic variance reflects both first-step $\widehat{\beta}$ estimation error and empirical-measure variation across $X _ {1}, \dots, X _ {n}$ (Newey and McFadden (1994, Theorem 6.1)): a row-wise mean-value expansion gives $\sqrt{n}(\widehat{\mathrm{AME}} - \mathrm{AME}) = n^{-1/2}\sum _ {i=1}^{n}(\delta(X _ {i}, \beta _ {0}) - \mathrm{AME}) + \bigl(n^{-1}\sum _ {i=1}^{n}D _ {\beta}\delta(X _ {i}, \widetilde{\beta} _ {n})\bigr)\sqrt{n}(\widehat{\beta} - \beta _ {0})$; since $\Vert D _ {\beta}\delta(X, \beta)\Vert \le \sqrt{k}\Vert g\Vert _ {\infty} + \Vert g^{\prime}\Vert _ {\infty}\Vert\beta\Vert\Vert X\Vert \in L^{1}$, `Theorem 22.2` gives $n^{-1}\sum _ {i=1}^{n}D _ {\beta}\delta(X _ {i}, \widetilde{\beta} _ {n}) \xrightarrow{p} 𝑱 := 𝔼[g(X^{\prime}\beta _ {0})]𝑰 _ {k} + \beta _ {0}𝔼[g^{\prime}(X^{\prime}\beta _ {0})X^{\prime}]$, whence $\sqrt{n}(\widehat{\mathrm{AME}} - \mathrm{AME}) = n^{-1/2}\sum _ {i=1}^{n}[(\delta(X _ {i}, \beta _ {0}) - \mathrm{AME}) + 𝑱\psi _ {\beta, i}] + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\mathrm{AME}})$ with $𝑽 _ {\mathrm{AME}} = \mathop{\mathrm{var}}\nolimits[\delta(X, \beta _ {0}) + 𝑱\psi _ {\beta}]$ (finite under $𝔼\Vert X\Vert^{2} \lt \infty$). Under correct specification $𝔼[Y \mid X] = G(X^{\prime}\beta _ {0})$, $𝔼[\psi _ {\beta} \mid X] = 0$ implies $\mathop{\mathrm{cov}}\nolimits(\delta(X, \beta _ {0}), 𝑱\psi _ {\beta}) = 0$ by `Theorem 2.3`, so $𝑽 _ {\mathrm{AME}} = \mathop{\mathrm{var}}\nolimits[\delta(X, \beta _ {0})] + 𝑱𝑽𝑱^{\prime} \ge 𝑱𝑽𝑱^{\prime}$, showing that naive $\text{conditional-on-}X$ delta-method standard errors $(𝑱\widehat{𝑽}𝑱^{\prime}/n)^{1/2}$ omit $\mathop{\mathrm{var}}\nolimits[\delta(X, \beta _ {0})]$ (and under misspecification also omit the nonzero cross-covariance).

**Note.** Section 25.9 Marginal Effects. Source passage: Ch_25/Ch_25.md, lines 432-464; manuscript p. 820-821.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Definition (25.11 semiparametric binary choice model)

**Depends on:** Definition (25.2 response probability), Definition (25.3 binary choice index model), Definition (25.4 latent variable binary choice model)

**Statement.**
The semiparametric binary choice model is

$$
    ℙ[Y=1 \mid X]=G\left(X^{\prime} \beta\right)
$$

where $G(x)$ is unknown. Interest typically focuses on the coefficients $\beta$.

In the latent variable framework $G(x)$ is the distribution function of a latent error $e$. As it is not credible that the distribution $G(x)$ is known, the semiparametric model treats $G(x)$ as unknown. The goal is to estimate the coefficient $\beta$ while agnostic about $G(x)$.

**Note (addendum).** Mathematical completion: Two distinct identification and asymptotic regimes govern the estimators surveyed in Section 25.11: (1) *Manski (1975) maximum score*: In $Y = \mathbb{1}\lbrace X^{\prime}\beta _ {0} + e \gt 0\rbrace$ under the conditional-median restriction $\mathop{\mathrm{med}}\nolimits[e \mid X] = 0$ (which permits conditional heteroskedasticity $e = \sigma(X)\varepsilon$ with $\sigma(X) \gt 0$, unlike Klein–Spady or probit/logit), point identification of $\beta _ {0}$ up to scale ($\Vert\beta _ {0}\Vert = 1$) additionally requires $X$ to contain at least one regressor $X _ {1}$ with $\beta _ {0,1} \ne 0$ whose conditional distribution given $X _ {-1}$ has everywhere positive Lebesgue density on $ℝ$ (Newey and McFadden (1994, Theorem 2.10)); with purely discrete regressors—e.g. $X = (1, D)^{\prime}$, $D \in \lbrace0, 1\rbrace$, $\beta _ {0} = (-1/2, 1)^{\prime}$—every $(b _ {0}, b _ {1})$ with $b _ {0} \lt 0 \lt b _ {0} + b _ {1}$ induces the identical sign $\mathop{\mathrm{sgn}}\nolimits(X^{\prime}b)$, leaving $\beta _ {0}/\Vert\beta _ {0}\Vert$ only set-identified. Moreover, because $\widehat{\beta} _ {\mathrm{MS}} \in \mathop{\mathrm{argmax}}\nolimits _ {\Vert\beta\Vert=1} n^{-1}\sum _ {i=1}^{n}(2Y _ {i} - 1)\mathbb{1}\lbrace X _ {i}^{\prime}\beta \gt 0\rbrace$ maximizes a step-function criterion with $L^{2}$ modulus $O(\Vert\beta - \beta _ {0}\Vert^{1/2})$, Kim and Pollard (1990, Theorem 1.1) prove cube-root convergence $n^{1/3}(\widehat{\beta} _ {\mathrm{MS}} - \beta _ {0}) \xrightarrow{d} \mathop{\mathrm{argmax}}\nolimits _ {h} Z(h)$ to the maximizer of a Gaussian process with quadratic drift rather than $\sqrt{n}$-normality. (2) *Klein and Spady (1993, Theorem 1)*: Assuming full index sufficiency $ℙ[Y = 1 \mid X] = G _ {0}(X^{\prime}\beta _ {0})$ (ruling out non-index heteroskedasticity), location-scale normalization (absorbing the intercept into $G _ {0}$ and setting $\beta _ {0,1} = 1$ on a continuous regressor), $C^{2}$ smoothness of $G _ {0}$, and boundary trimming of the nonparametric leave-one-out link estimator $\widehat{G} _ {-i}$, the profile quasi-MLE is $\sqrt{n}$-consistent, asymptotically normal, and attains the Cosslett (1987) semiparametric efficiency bound $\bigl(𝔼\bigl[\frac{g _ {0}(X^{\prime}\beta _ {0})^{2}}{G _ {0}(X^{\prime}\beta _ {0})(1 - G _ {0}(X^{\prime}\beta _ {0}))}(X _ {-1} - 𝔼[X _ {-1} \mid X^{\prime}\beta _ {0}])(X _ {-1} - 𝔼[X _ {-1} \mid X^{\prime}\beta _ {0}])^{\prime}\bigr]\bigr)^{-1}$.

**Note.** Section 25.11 surveys Manski's (1975) maximum score estimator under $\mathop{\mathrm{med}}\nolimits[e \mid X] = 0$ and Klein and Spady's (1993) semiparametric maximum likelihood estimator under $e$ independent of $X$. Section 25.11 Semiparametric Binary Choice. Source passage: Ch_25/Ch_25.md, lines 478-484, 509-509; manuscript p. 821-822.

**Note (references).** (1) Cosslett, Stephen R. (1987): “Efficiency bounds for distribution-free estimators of the binary choice and the censored regression models,” *Econometrica*, 55, 559-585. · [DOI 10.2307/1913600](https://doi.org/10.2307/1913600) (2) Kim, Jeankyung and David Pollard (1990): “Cube root asymptotics,” *The Annals of Statistics*, 18, 191-219. · [DOI 10.1214/aos/1176347498](https://doi.org/10.1214/aos/1176347498) (3) Klein, Roger W. and Richard H. Spady (1993): “An efficient semiparametric estimator for discrete choice,” *Econometrica*, 61, 387-421. · [DOI 10.2307/2951556](https://doi.org/10.2307/2951556) (4) Manski, Charles F. (1975): “The maximum score estimator of the stochastic utility model of choice,” *Journal of Econometrics*, 3, 205-228. · [DOI 10.1016/0304-4076(75)90032-9](https://doi.org/10.1016/0304-4076%2875%2990032-9) (5) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Definition (25.12 IV probit model and log-likelihood)

**Depends on:** Definition (25.3 probit model), Definition (25.4 latent variable binary choice model)

**Statement.**
A latent variable structural equation model is

$$
    \begin{aligned}
    Y _ {1}^{\ast} & =X^{\prime} \beta _ {1}+Y _ {2} \beta _ {2}+e _ {1} \cr
    Y _ {2} & =X^{\prime} \gamma _ {1}+Z^{\prime} \gamma _ {2}+e _ {2} \cr
    Y _ {1} & =\mathbb{1}\left\lbrace Y _ {1}^{\ast}\gt0\right\rbrace .
    \end{aligned}
$$

In this model, $Y _ {2}$ is scalar, endogenous, and continuously distributed, $X$ are included exogenous regressors, and $Z$ are excluded exogenous instruments.

The standard estimation method is maximum likelihood based on the assumption that the errors are jointly normal

$$
    \binom{e _ {1}}{e _ {2}} \left\lvert\thinspace(X, Z) \sim \mathrm{N}\left(\binom{0}{0},\left(\begin{array}{cc}
    1 & \sigma _ {12} \cr
    \sigma _ {21} & \sigma _ {2}^{2}
    \end{array}\right)\right) .\right.
$$

The parameter vector is $\theta=\left(\beta _ {1}, \beta _ {2}, \gamma _ {1}, \gamma _ {2}, \rho, \sigma _ {\varepsilon}^{2}, \sigma _ {2}^{2}\right)$.

The joint log-likelihood for a random sample $\left\lbrace Y _ {1 i}, Y _ {2 i}, X _ {i}, Z _ {i}\right\rbrace$ is

$$
    \begin{aligned}
    \ell _ {n}(\theta) & =\sum _ {i=1}^{n}\left[Y _ {1 i} \log \Phi\left(\frac{\mu _ {i}(\theta)}{\sigma _ {\varepsilon}}\right)+\left(1-Y _ {1 i}\right) \log \left(1-\Phi\left(\frac{\mu _ {i}(\theta)}{\sigma _ {\varepsilon}}\right)\right)\right] \cr
    & -\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \sigma _ {2}^{2}-\frac{1}{2 \sigma _ {2}^{2}} \sum _ {i=1}^{n}\left(Y _ {2 i}-X _ {i}^{\prime} \gamma _ {1}-Z _ {i}^{\prime} \gamma _ {2}\right)^{2} .
    \end{aligned}
$$

The maximum likelihood estimator $\widehat{\theta}$ is found by numerically maximizing $\ell _ {n}(\theta)$.

**Referenced equations:**

$$
    \begin{aligned}
    Y _ {1}^{\ast} & =\mu(\theta)+\varepsilon  \qquad (25.16)\cr
    \mu(\theta) & =X^{\prime} \beta _ {1}+Y _ {2} \beta _ {2}+\rho\left(Y _ {2}-X^{\prime} \gamma _ {1}-Z^{\prime} \gamma _ {2}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness and point identification of the IV probit log-likelihood $\ell _ {n}(\theta)$ require three structural restrictions not written explicitly in $\theta = (\beta _ {1}, \beta _ {2}, \gamma _ {1}, \gamma _ {2}, \rho, \sigma _ {\varepsilon}^{2}, \sigma _ {2}^{2})$: (1) *Deterministic variance constraint*: Because $\mathop{\mathrm{var}}\nolimits[e _ {1} \mid X, Z] = 1$ is normalized to unity, $\rho = \sigma _ {12}/\sigma _ {2}^{2}$, $\sigma _ {2}^{2} \gt 0$, and $\sigma _ {\varepsilon}^{2} = 1 - \sigma _ {12}^{2}/\sigma _ {2}^{2} = 1 - \rho^{2}\sigma _ {2}^{2}$ are not three free parameters! Indeed, $(\beta _ {1}, \beta _ {2}, \rho, \sigma _ {\varepsilon})$ enter $\ell _ {n}(\theta)$ solely through $(\beta _ {1}/\sigma _ {\varepsilon}, \beta _ {2}/\sigma _ {\varepsilon}, \rho/\sigma _ {\varepsilon})$, so maximizing $\ell _ {n}$ over unconstrained $(\rho, \sigma _ {\varepsilon}^{2}, \sigma _ {2}^{2})$ leaves $(\beta _ {1}, \beta _ {2}, \rho, \sigma _ {\varepsilon})$ completely scale-unidentified; one must enforce $\sigma _ {\varepsilon} = \sqrt{1 - \rho^{2}\sigma _ {2}^{2}}$ on the open domain $\lbrace\sigma _ {2}^{2} \gt 0,\thinspace \rho^{2}\sigma _ {2}^{2} \lt 1\rbrace$ (equivalently, estimate the unrestricted Rivers and Vuong (1988) reduced parameters $\beta _ {1}^{\ast} = \beta _ {1}/\sigma _ {\varepsilon}$, $\beta _ {2}^{\ast} = \beta _ {2}/\sigma _ {\varepsilon}$, $\rho^{\ast} = \rho/\sigma _ {\varepsilon}$ and recover $\sigma _ {\varepsilon} = (1 + (\rho^{\ast})^{2}\sigma _ {2}^{2})^{-1/2}$ and $(\beta _ {1}, \beta _ {2}, \rho) = \sigma _ {\varepsilon}(\beta _ {1}^{\ast}, \beta _ {2}^{\ast}, \rho^{\ast})$ by `hansen_2022_probabilitystatistics :: Theorem 10.3`). (2) *Positive definiteness*: $\Sigma \gt 0 \iff \sigma _ {2}^{2} \gt 0$ and $\vert\sigma _ {12}\vert \lt \sigma _ {2}$ ($\sigma _ {21} = \sigma _ {12}$), ensuring $\sigma _ {\varepsilon} \gt 0$. (3) *Instrument relevance and rank*: With $W := (X^{\prime}, Z^{\prime})^{\prime}$, point identification requires $𝔼[WW^{\prime}] \gt 0$ and $\gamma _ {2} \ne 0$ (if $\gamma _ {2} = 0$, $Y _ {2} - X^{\prime}\gamma _ {1}$ is collinear with $(X^{\prime}, Y _ {2})$, so $\beta _ {2}$ and $\rho$ cannot be separated). Note also that $\ell _ {n}$ is not globally concave in the structural parameterization, though two-step control-function probit (Rivers and Vuong (1988)) is concave in each step.

**Note.** Section 25.12 IV Probit. Source passage: Ch_25/Ch_25.md, lines 521-540, 568-579; manuscript p. 823.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Rivers, Douglas and Quang H. Vuong (1988): “Limited information estimators and exogeneity tests for simultaneous probit models,” *Journal of Econometrics*, 39, 347-366. · [DOI 10.1016/0304-4076(88)90063-2](https://doi.org/10.1016/0304-4076%2888%2990063-2)

---

### Result (25.12 IV probit joint density factorization)

**Depends on:** Definition (25.12 IV probit model and log-likelihood)

**Regime.** IV probit structural model with jointly normal errors (e_1, e_2) &#124; (X, Z) ~ N(0, Sigma) and var(e_1 &#124; X, Z) = 1

**Delivers.** control-function representation Y_1* = mu(theta) + varepsilon with varepsilon independent of (Y_2, X, Z) and closed-form joint density of (Y_1, Y_2) given (X, Z)

**Statement.**
Using these relationships we can write the structural equation as

$$
    \begin{aligned}
    Y _ {1}^{\ast} & =\mu(\theta)+\varepsilon  \qquad (25.16)\cr
    \mu(\theta) & =X^{\prime} \beta _ {1}+Y _ {2} \beta _ {2}+\rho\left(Y _ {2}-X^{\prime} \gamma _ {1}-Z^{\prime} \gamma _ {2}\right) .
    \end{aligned}
$$

The error $\varepsilon$ is independent of $e _ {2}$ and hence of $Y _ {2}$. Thus the conditional distribution of $Y _ {1}^{\ast}$ is $\mathrm{N}\left(\mu(\theta), \sigma _ {\varepsilon}^{2}\right)$. It follows that the joint density for $\left(Y _ {1}, Y _ {2}\right)$ is

$$
    \Phi\left(\frac{\mu(\theta)}{\sigma _ {\varepsilon}}\right)^{Y _ {1}}\left(1-\Phi\left(\frac{\mu(\theta)}{\sigma _ {\varepsilon}}\right)\right)^{1-Y _ {1}} \frac{1}{\sigma _ {2}} \phi\left(\frac{Y _ {2}-X^{\prime} \gamma _ {1}-Z^{\prime} \gamma _ {2}}{\sigma _ {2}}\right) .
$$

**Proof.**
The likelihood is derived as follows. The regression of $e _ {1}$ on $e _ {2}$ equals

$$
    \begin{aligned}
    e _ {1} & =\rho e _ {2}+\varepsilon \cr
    \rho & =\frac{\sigma _ {12}}{\sigma _ {2}^{2}} \cr
    \varepsilon & \sim \mathrm{\nobreakspace N}\left(0, \sigma _ {\varepsilon}^{2}\right) \cr
    \sigma _ {\varepsilon}^{2} & =1-\frac{\sigma _ {12}^{2}}{\sigma _ {2}^{2}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $\sigma _ {21} = \sigma _ {12}$, $\sigma _ {2}^{2} \gt 0$, and $\det\Sigma = \sigma _ {2}^{2} - \sigma _ {12}^{2} \gt 0$ so $\sigma _ {\varepsilon}^{2} = 1 - \sigma _ {12}^{2}/\sigma _ {2}^{2} \gt 0$. Applying the invertible linear map $(e _ {1}, e _ {2})^{\prime} \mapsto (\varepsilon, e _ {2})^{\prime} := (e _ {1} - \rho e _ {2}, e _ {2})^{\prime}$ with $\rho = \sigma _ {12}/\sigma _ {2}^{2}$ conditionally on $(X, Z)$ (`hansen_2022_probabilitystatistics :: Theorem 5.15` and `hansen_2022_probabilitystatistics :: Theorem 5.16`) shows that $(\varepsilon, e _ {2})^{\prime} \mid (X, Z) \sim \mathrm{N}(0, \mathop{\mathrm{diag}}\nolimits(\sigma _ {\varepsilon}^{2}, \sigma _ {2}^{2}))$ because $\mathop{\mathrm{cov}}\nolimits(\varepsilon, e _ {2} \mid X, Z) = \sigma _ {12} - \rho\sigma _ {2}^{2} = 0$. By `hansen_2022_probabilitystatistics :: Theorem 5.13`, zero covariance in a conditional bivariate normal law implies conditional independence $\varepsilon \perp e _ {2} \mid (X, Z)$; since the conditional law $\mathrm{N}(0, \mathop{\mathrm{diag}}\nolimits(\sigma _ {\varepsilon}^{2}, \sigma _ {2}^{2}))$ does not depend on $(X, Z)$, $\varepsilon \sim \mathrm{N}(0, \sigma _ {\varepsilon}^{2})$ is mutually independent of $(e _ {2}, X, Z)$ and hence of the measurable image $(Y _ {2}, X, Z)$ where $Y _ {2} = X^{\prime}\gamma _ {1} + Z^{\prime}\gamma _ {2} + e _ {2}$ (`hansen_2022_probabilitystatistics :: Theorem 4.7`). Substituting $e _ {2} = Y _ {2} - X^{\prime}\gamma _ {1} - Z^{\prime}\gamma _ {2}$ into $Y _ {1}^{\ast} = X^{\prime}\beta _ {1} + Y _ {2}\beta _ {2} + \rho e _ {2} + \varepsilon$ yields (25.16) and $Y _ {1}^{\ast} \mid (Y _ {2}, X, Z) \sim \mathrm{N}(\mu(\theta), \sigma _ {\varepsilon}^{2})$, so $ℙ[Y _ {1} = 1 \mid Y _ {2}, X, Z] = ℙ[\varepsilon/\sigma _ {\varepsilon} \gt -\mu(\theta)/\sigma _ {\varepsilon} \mid Y _ {2}, X, Z] = \Phi(\mu(\theta)/\sigma _ {\varepsilon})$. Multiplying the conditional Bernoulli mass function of $Y _ {1} \mid (Y _ {2}, X, Z)$ (with respect to counting measure $\nu _ {\lbrace0,1\rbrace}$) by the conditional Lebesgue density $\sigma _ {2}^{-1}\phi((y _ {2} - X^{\prime}\gamma _ {1} - Z^{\prime}\gamma _ {2})/\sigma _ {2})$ of $Y _ {2} \mid (X, Z)$ gives the conditional Radon–Nikodym density of $(Y _ {1}, Y _ {2}) \mid (X, Z)$ with respect to $\nu _ {\lbrace0,1\rbrace} \otimes \mathrm{Leb} _ {ℝ}$. Unlike linear 2SLS, if $(e _ {1}, e _ {2}) \mid (X, Z)$ is non-normal or heteroskedastic then IV probit MLE is generally inconsistent.

**Note.** The linear projection decomposition $e _ 1 = \rho e _ 2 + \varepsilon$ under joint normality precedes display (25.16). Verification of (25.16), independence of $\varepsilon$ from $(e _ 2, Y _ 2)$, and conditional normality of $Y _ 1^\ast$ is posed in Exercise 25.13 (marked UNVERIFIED). Section 25.12 IV Probit. Source passage: Ch_25/Ch_25.md, lines 553-566; proof lines 542-551; manuscript p. 823.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1890-L2000)

---

### Definition (25.13 binary choice panel model)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.4 latent variable binary choice model)

**Statement.**
A binary choice panel model is typically written as

$$
    \begin{aligned}
    & Y _ {i t}^{\ast}=X _ {i t}^{\prime} \beta+u _ {i}+e _ {i t} \cr
    & Y _ {i t}=\mathbb{1}\left\lbrace Y _ {i t}^{\ast}\gt0\right\rbrace .
    \end{aligned}
$$

Here, the observations are $\left(Y _ {i t}, X _ {i t}\right)$ for $i=1, \ldots, n$ and $t=1, \ldots, T$ with $Y _ {i t}$ binary. For example, $Y _ {i t}$ could denote the decision of individual $i$ to make a purchase in period $t$. The individual effect $u _ {i}$ is intended to capture the feature that some individuals $i$ make purchases more (or less) frequently than can be explained by the regressors.

As in linear models there is a distinction between treating the individual effect $u _ {i}$ as **random** (meaning that it is independent of the regressors) or **fixed** (meaning that it is correlated with the regressors).

Under the random effects assumption the model can be estimated by maximum likelihood. This is called **random effects probit** or **random effects logit** depending on the error distribution.

**Note (addendum).** Mathematical completion: Random effects maximum likelihood requires i.i.d. sampling across units $i = 1, \dots, n$, strict exogeneity and conditional serial independence of $(e _ {i1}, \dots, e _ {iT})$ given $(X _ {i1}, \dots, X _ {iT}, u _ {i})$ with $e _ {it} \mid (X _ {i}, u _ {i}) \stackrel{\mathrm{i.i.d.}}{\sim} G$ ($G = \Phi$ or $\Lambda$), and a parametric specification $F _ {u}$ for $u _ {i} \mid X _ {i}$ (classically $u _ {i} \perp X _ {i}$ with $u _ {i} \sim \mathrm{N}(0, \sigma _ {u}^{2})$, or Mundlak (1978) / Chamberlain (1980) correlated random effects $u _ {i} = \bar{X} _ {i}^{\prime}\xi + a _ {i}$ with $a _ {i} \mid X _ {i} \sim \mathrm{N}(0, \sigma _ {a}^{2}){}$), producing the marginal unit likelihood $L _ {i}(\beta, \sigma _ {u}^{2}) = \int _ {ℝ}\prod _ {t=1}^{T}G((2Y _ {it} - 1)(X _ {it}^{\prime}\beta + u))\thinspace dF _ {u}(u)$ (note that pooled probit ignoring $u _ {i} \sim \mathrm{N}(0, \sigma _ {u}^{2})$ estimates the attenuated vector $\beta/\sqrt{1 + \sigma _ {u}^{2}}$). In the fixed effects regime where $u _ {i}$ is unrestricted and potentially correlated with $X _ {i}$, joint unconditional MLE of $(\beta, u _ {1}, \dots, u _ {n})$ as $n \to \infty$ with fixed $T$ is inconsistent due to the Neyman and Scott (1948) incidental parameters problem: for $T = 2$ binary logit with $X _ {i1} = 0, X _ {i2} = 1$, unconditional joint MLE converges to $\widehat{\beta} _ {\mathrm{FE}} \xrightarrow{p} 2\beta _ {0} \ne \beta _ {0}$ (Andersen (1970)).

**Note.** Section 25.13 Binary Panel Data. Source passage: Ch_25/Ch_25.md, lines 587-600; manuscript p. 824.

**Note (references).** (1) Andersen, Erling B. (1970): “Asymptotic properties of conditional maximum-likelihood estimators,” *Journal of the Royal Statistical Society, Series B*, 32, 283-301. · [DOI 10.1111/j.2517-6161.1970.tb00842.x](https://doi.org/10.1111/j.2517-6161.1970.tb00842.x) (2) Chamberlain, Gary (1980): “Analysis of covariance with qualitative data,” *Review of Economic Studies*, 47, 225-238. · [DOI 10.2307/2297110](https://doi.org/10.2307/2297110) (3) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646) (4) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)

---

### Result (25.13 conditional logit likelihood for T=2)

**Depends on:** Definition (25.3 logit model), Definition (25.13 binary choice panel model)

**Regime.** two-period (T = 2) binary logit panel model Y\_{it}* = X\_{it}'beta + u_i + e\_{it}, Y\_{it} = 1{Y\_{it}* > 0}, with logistic errors conditionally independent across t given (X\_{i1}, X\_{i2}, u_i)

**Delivers.** elimination of the individual effect u_i by conditioning on N_i = Y\_{i1} + Y\_{i2} = 1, conditional choice probabilities 1 - Lambda(Delta X_i'beta) and Lambda(Delta X_i'beta), and conditional log-likelihood free of u_i

**Statement.**
Consequently there is no fixed effects estimator for the probit model. However, for the logit model Chamberlain $(1980,1984)$ developed a fixed effects estimator based on a conditional likelihood. He showed that a feature of the logistic distribution is that the individual effect can be eliminated via odds ratios, allowing the calculation of the likelihood conditional on the sum of the dependent variable.

We illustrate the construction of the likelihood for the case $T=2$. Let $Y _ {i 1}, Y _ {i 2}$ denote the outcomes and $N _ {i}=Y _ {i 1}+Y _ {i 2}$ denote their sum. We calculate the conditional distribution of $\left(Y _ {i 1}, Y _ {i 2}\right)$ given $N _ {i}$. This is the distribution of the choices given the total number of choices.

Similarly $ℙ\left[Y _ {i 1}=0 \mid N _ {i}=1\right]=\Lambda\left(\Delta X _ {i}^{\prime} \beta\right)$. Together the log-likelihood function is

$$
    \ell _ {n}(\beta)=\sum _ {i=1}^{n} \mathbb{1}\left\lbrace N _ {i}=1\right\rbrace\left[\left(1-Y _ {i 1}\right) Y _ {2 i} \log \Lambda\left(\Delta X _ {i}^{\prime} \beta\right)+Y _ {i 1}\left(1-Y _ {i 2}\right) \log \left(1-\Lambda\left(\Delta X _ {i t}^{\prime} \beta\right)\right)\right] .
$$

**Proof.**
When $N _ {i}=0$ or $N _ {i}=2$ the likelihood is trivial. That is,

$$
    \begin{aligned}
    & ℙ\left[Y _ {i t}=0 \mid N _ {i}=0\right]=0 \cr
    & ℙ\left[Y _ {i t}=1 \mid N _ {i}=2\right]=1 .
    \end{aligned}
$$

This does not depend on $\beta$, so does not affect estimation. Thus we focus exclusively on the case $N _ {i}=1$.

The choice probabilities are

$$
    \begin{aligned}
    & ℙ\left[Y _ {i t}=0\right]=\frac{\exp \left(-X _ {i t}^{\prime} \beta-u _ {i}\right)}{1+\exp \left(-X _ {i t}^{\prime} \beta-u _ {i}\right)} \cr
    & ℙ\left[Y _ {i t}=1\right]=\frac{1}{1+\exp \left(-X _ {i t}^{\prime} \beta-u _ {i}\right)} .
    \end{aligned}
$$

Their ratio is

$$
    \frac{ℙ\left[Y _ {i t}=0\right]}{ℙ\left[Y _ {i t}=1\right]}=\exp \left(-X _ {i t}^{\prime} \beta-u _ {i}\right) .
$$

Taking a further ratio for $t=1$ and $t=2$ we obtain

$$
    \frac{ℙ\left[Y _ {i 1}=0\right]}{ℙ\left[Y _ {i 1}=1\right]} \frac{ℙ\left[Y _ {i 2}=1\right]}{ℙ\left[Y _ {i 2}=0\right]}=\frac{\exp \left(-X _ {1 t}^{\prime} \beta-u _ {i}\right)}{\exp \left(-X _ {2 t}^{\prime} \beta-u _ {i}\right)}=\exp \left(\left(X _ {2 t}-X _ {1 t}\right)^{\prime} \beta\right) .
$$

This does not depend on the fixed effect $u _ {i}$. It is a function only of the change in the regressors $\Delta X _ {i}=$ $X _ {i 2}-X _ {i 1}$.

This is effectively a nonlinear within transformation. This odds ratio eliminates dependence on the individual effect due to the exponential structure of the logistic distribution. This is special to the logit model and allows construction of a conditional likelihood function which is free of $u _ {i}$.

Consider the choice probability for period 1 given $N _ {i}=1$. It is

$$
    \begin{aligned}
    ℙ\left[Y _ {i 1}=1 \mid N _ {i}=1\right] & =\frac{ℙ\left[Y _ {i 1}=1, Y _ {i 2}=0\right]}{ℙ\left[Y _ {i 1}=1, Y _ {i 2}=0\right]+ℙ\left[Y _ {i 1}=0, Y _ {i 2}=1\right]} \cr
    & =\frac{ℙ\left[Y _ {i 1}=1\right] ℙ\left[Y _ {i 2}=0\right]}{ℙ\left[Y _ {i 1}=1\right] ℙ\left[Y _ {i 2}=0\right]+ℙ\left[Y _ {i 1}=0\right] ℙ\left[Y _ {i 2}=1\right]} \cr
    & =\frac{1}{1+\frac{ℙ\left[Y _ {i 1}=0\right]}{ℙ\left[Y _ {i 1}=1\right]} \frac{ℙ\left[Y _ {i 2}=1\right]}{ℙ\left[Y _ {i 2}=0\right]}} \cr
    & =\frac{1}{1+\exp \left(\Delta X _ {i}^{\prime} \beta\right)} \cr
    & =1-\Lambda\left(\Delta X _ {i}^{\prime} \beta\right) .
    \end{aligned}
$$

**Note (printed slip).** In the conditional log-likelihood display, the first term prints $Y _ {2i}$ and the second term prints $\Delta X _ {it}'\beta$; read $Y _ {i2}$ and $\Delta X _ i'\beta$ (where $\Delta X _ i = X _ {i2} - X _ {i1}$).

**Note (printed slip).** In the trivial-cases display of the derivation, the first row prints $ℙ[Y _ {it} = 0 \mid N _ i = 0] = 0$; read $ℙ[Y _ {it} = 0 \mid N _ i = 0] = 1$ (or $ℙ[Y _ {it} = 1 \mid N _ i = 0] = 0$).

**Note (printed slip).** In the double-ratio display of the derivation, the regressor subscripts print $X _ {1t}'$, $X _ {2t}'$, and $(X _ {2t} - X _ {1t})'\beta$; read $X _ {i1}'$, $X _ {i2}'$, and $(X _ {i2} - X _ {i1})'\beta$.

**Note (addendum).** Mathematical completion: Every probability in the derivation implicitly conditions on the full vector $(X _ {i1}, X _ {i2}, u _ {i})$ and requires two key assumptions: (1) *Strict exogeneity and conditional serial independence*: $(e _ {i1}, e _ {i2}) \mid (X _ {i1}, X _ {i2}, u _ {i}) \stackrel{\mathrm{i.i.d.}}{\sim} \Lambda$, so $(Y _ {i1}, Y _ {i2})$ are conditionally independent given $(X _ {i1}, X _ {i2}, u _ {i})$ with $ℙ[Y _ {it} = 1 \mid X _ {i1}, X _ {i2}, u _ {i}] = \Lambda(X _ {it}^{\prime}\beta + u _ {i}) \in (0, 1)$. Strict exogeneity is essential: if $X _ {i2}$ contains the lagged outcome $Y _ {i1}$, $ℙ[Y _ {i1} = 1, Y _ {i2} = 0 \mid X _ {i1}, X _ {i2}, u _ {i}]$ fails to factor as $\Lambda(X _ {i1}^{\prime}\beta + u _ {i})(1 - \Lambda(X _ {i2}^{\prime}\beta + u _ {i}))$ and the second equality of the conditional choice probability display fails. (2) *Positivity and switcher partition*: Because $0 \lt \Lambda(v) \lt 1$ for all finite $(X _ {i1}, X _ {i2}, u _ {i})$, $ℙ[N _ {i} = 1 \mid X _ {i1}, X _ {i2}, u _ {i}] = \Lambda(X _ {i1}^{\prime}\beta + u _ {i})(1 - \Lambda(X _ {i2}^{\prime}\beta + u _ {i})) + (1 - \Lambda(X _ {i1}^{\prime}\beta + u _ {i}))\Lambda(X _ {i2}^{\prime}\beta + u _ {i}) \gt 0$, justifying division by $ℙ[N _ {i} = 1 \mid X _ {i1}, X _ {i2}, u _ {i}]$ and by $ℙ[Y _ {i1} = 1 \mid X _ {i}, u _ {i}]ℙ[Y _ {i2} = 0 \mid X _ {i}, u _ {i}] \gt 0$. Since $\lbrace N _ {i} = 1\rbrace = \lbrace(Y _ {i1}, Y _ {i2}) = (0, 1)\rbrace \sqcup \lbrace(Y _ {i1}, Y _ {i2}) = (1, 0)\rbrace$ is partitioned by $(1 - Y _ {i1})Y _ {i2} = 1$ and $Y _ {i1}(1 - Y _ {i2}) = 1$, conditioning on $N _ {i} = 1$ yields $Y _ {i2} \mid (X _ {i1}, X _ {i2}, u _ {i}, N _ {i} = 1) \sim \mathop{\mathrm{Bernoulli}}\nolimits(\Lambda(\Delta X _ {i}^{\prime}\beta))$. Structurally, this elimination works because $\log(\Lambda(v)/(1 - \Lambda(v))) = v$ makes $Y _ {it} \mid (X _ {i}, u _ {i})$ a canonical exponential family in $u _ {i}$ with sufficient statistic $N _ {i} = \sum _ {t=1}^{T}Y _ {it}$ (Chamberlain (1980)), whereas for probit or non-logistic links with fixed $T$ and bounded $X _ {i t}$ support, Chamberlain (2010, Theorem 1) proves $\beta$ is not even point-identified (nor $\sqrt{n}$-estimable).

**Note.** The $T = 2$ derivation eliminating $u _ i$ via logistic odds ratios and establishing $ℙ[Y _ {i1} = 1 \mid N _ i = 1] = 1 - \Lambda(\Delta X _ i'\beta)$ for $\Delta X _ i = X _ {i2} - X _ {i1}$ sits between the setup paragraph and the conditional log-likelihood display. Section 25.13 Binary Panel Data. Source passage: Ch_25/Ch_25.md, lines 610-612, 662-666; proof lines 614-660; manuscript p. 824-825.

**Note (references).** (1) Chamberlain, Gary (1980): “Analysis of covariance with qualitative data,” *Review of Economic Studies*, 47, 225-238. · [DOI 10.2307/2297110](https://doi.org/10.2307/2297110) (2) Chamberlain, Gary (2010): “Binary response models for panel data: Identification and information,” *Econometrica*, 78, 159-168. · [DOI 10.3982/ecta8419](https://doi.org/10.3982/ecta8419)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L2017-L2045)

---

### Definition (25.13 conditional likelihood estimator and switchers)

**Depends on:** Definition (25.3 logit model), Definition (25.13 binary choice panel model)

**Statement.**
This conditional likelihood is free of the individual effect. Since the conditional likelhood can be computed it can be maximized to obtain the **conditional likelihood estimator**.

In order for the likelihood to be a non-degenerate function of $\beta$ it is necessary for there to be individuals who are **switchers** (select $Y=0$ in one period and $Y=1$ in the other period) and that switchers have time-varying regressors. Coefficients for time-invariant regressors are not identified.

**Note (addendum).** Mathematical completion: Writing $D _ {i} := 2Y _ {i2} - 1 \in \lbrace-1, +1\rbrace$ on the switcher event $\lbrace N _ {i} = 1\rbrace$ (where $Y _ {i1} = 1 - Y _ {i2}$), the $T = 2$ conditional log-likelihood simplifies to $\ell _ {n}(\beta) = \sum _ {i : N _ {i} = 1}\log\Lambda(D _ {i}\Delta X _ {i}^{\prime}\beta)$, which is algebraically identical to a cross-sectional no-intercept binary logit log-likelihood on $\lbrace i : N _ {i} = 1\rbrace$ with regressor $\Delta X _ {i} = X _ {i2} - X _ {i1}$. Consequently: (1) $\ell _ {n}(\beta)$ is globally concave on $ℝ^{k}$ (`Result (25.5 global concavity of probit and logit log-likelihoods)`), and a unique finite maximizer $\widehat{\beta}^{\mathrm{CL}} \in ℝ^{k}$ exists if and only if $\lbrace\Delta X _ {i} : N _ {i} = 1\rbrace$ has full column rank $k$ and has no separating vector $\gamma^{\ast} \in ℝ^{k} \setminus \lbrace0\rbrace$ with $D _ {i}\Delta X _ {i}^{\prime}\gamma^{\ast} \ge 0$ for all $N _ {i} = 1$ (Correia, Guimarães, and Zylkin (2026, Proposition 1)); (2) under i.i.d. units with $ℙ[N _ {i} = 1] \gt 0$ and $𝔼[\Vert\Delta X _ {i}\Vert^{4}\mathbb{1}\lbrace N _ {i} = 1\rbrace] \lt \infty$, `Theorem 25.1` and `Theorem 25.3` yield consistency and $\sqrt{n}$-asymptotic normality provided $𝔼[\Delta X _ {i}\Delta X _ {i}^{\prime} \mid N _ {i} = 1] \gt 0$ (which fails for any time-invariant coordinate $\Delta X _ {i,j} \equiv 0$, while a time dummy $\Delta X _ {i,j} \equiv 1$ acts as an identified intercept); and (3) because $u _ {i}$ is conditioned out rather than estimated, conditional logit identifies $\beta$ and odds ratios $\exp(\Delta x^{\prime}\beta)$ but does not point-identify structural level probabilities $\Lambda(x^{\prime}\beta + u _ {i})$ or average marginal effects $𝔼[\beta\Lambda^{\prime}(X _ {it}^{\prime}\beta + u _ {i})]$.

**Note.** Maximizes the conditional log-likelihood derived for $T = 2$ in Result (25.13 conditional logit likelihood for T=2). In the concluding Stata paragraph of Section 25.13, the manuscript prints 'xtoprobit', 'xtologit', and 'Fixed effects probit can be implemented with xtologit,fe or clogit'; in Stata the binary panel commands are xtprobit and xtlogit (whereas xtoprobit and xtologit are ordered panel commands), and fixed effects logit is implemented with xtlogit,fe or clogit. Section 25.13 Binary Panel Data. Source passage: Ch_25/Ch_25.md, lines 668-670; manuscript p. 825.

**Note (references).** (1) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989)

---

[Previous part](part_02.md) · End of [`ch25`](../ch25.md)
