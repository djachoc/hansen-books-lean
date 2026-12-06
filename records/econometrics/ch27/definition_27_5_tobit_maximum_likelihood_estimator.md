[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.5 Tobit maximum likelihood estimator)

**Depends on:** Definition (27.2 Tobit regression model)

**Statement.**
The censored variable $Y$ has a conditional distribution function which is a mixture of continuous and discrete components:

$$
    F(y \mid x)=\left\lbrace\begin{array}{cc}
    0, & y\lt0 \cr
    \Phi\left(\frac{y-x^{\prime} \beta}{\sigma}\right), & y \geq 0 .
    \end{array}\right.
$$

The associated density ${ }^{3}$ function is

$$
    f(y \mid x)=\Phi\left(-\frac{x^{\prime} \beta}{\sigma}\right)^{\mathbb{1}\lbrace y=0\rbrace}\left[\sigma^{-1} \phi\left(\frac{y-x^{\prime} \beta}{\sigma}\right)\right]^{\mathbb{1}\lbrace y\gt0\rbrace} .
$$

The first component is the probability of censoring and the second component is the normal regression density.

The log-likelihood is the sum of the log density functions evaluated at the observations:

$$
    \begin{aligned}
    \ell _ {n}\left(\beta, \sigma^{2}\right) & =\sum _ {i=1}^{n} \log f\left(Y _ {i} \mid X _ {i}\right) \cr
    & =\sum _ {i=1}^{n}\left(\mathbb{1}\left\lbrace Y _ {i}=0\right\rbrace \log f\left(Y _ {i} \mid X _ {i}\right)+\mathbb{1}\left\lbrace Y _ {i}\gt0\right\rbrace \log \left[\sigma^{-1} \phi\left(\frac{Y _ {i}-X _ {i}^{\prime} \beta}{\sigma}\right)\right]\right) \cr
    & =\sum _ {Y _ {i}=0} \log \Phi\left(-\frac{X _ {i}^{\prime} \beta}{\sigma}\right)-\frac{1}{2} \sum _ {Y _ {i}\gt0}\left(\log \left(2 \pi \sigma^{2}\right)+\frac{1}{\sigma^{2}}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}\right) .
    \end{aligned}
$$

The first component is the same as in a probit model, and the second component is the same as for the normal regression model.

The MLE $\left(\widehat{\beta}, \widehat{\sigma}^{2}\right)$ are the values which maximize the log-likelihood $\ell _ {n}\left(\beta, \sigma^{2}\right)$. This estimator was nicknamed "Tobit" by Goldberger because of its connection with the probit estimator.

**Referenced equations:**

$$
    \begin{aligned}
    & Y^{\ast}=X^{\prime} \beta+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    & Y=\max \left(Y^{\ast}, 0\right) . \qquad (27.1)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Formally, on $([0, \infty), ℬ([0, \infty)))$ equipped with the $\sigma$-finite dominating measure $\mu := \delta _ {0} + \lambda\vert _ {(0, \infty)}$ (Dirac point mass at ${0}$ plus Lebesgue measure on $(0, \infty)$, taking $0^{0} := 1$), $f(y \mid x)$ is the exact Radon–Nikodym density $\frac{dP _ {Y \mid X = x}}{d\mu}(y)$ for $(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$, integrating to $\Phi(-x'\beta/\sigma) + \int _ {0}^{\infty}\sigma^{-1}\phi((y - x'\beta)/\sigma)\thinspace dy = 1$ (in the second line of the $\ell _ {n}$ display, $\mathbb{1}\lbrace Y _ {i} = 0\rbrace\log f(Y _ {i} \mid X _ {i}) = \mathbb{1}\lbrace Y _ {i} = 0\rbrace\log\Phi(-X _ {i}'\beta/\sigma){}$). Existence of a finite maximizer $(\widehat{\beta}, \widehat{\sigma}^{2}) \in ℝ^{k} \times (0, \infty)$ requires $n _ {1} := \sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} \gt 0\rbrace \ge 1$ and rules out zero-residual fit on uncensored data ($Y _ {i} = X _ {i}'\beta$ for $Y _ {i} \gt 0$ with $X _ {i}'\beta \le 0$ for $Y _ {i} = 0$, along which $\sigma^{2} \downarrow 0$ drives $\ell _ {n} \to +\infty$) and probit separation (Olsen (1978); Pratt (1981)). Under i.i.d. sampling from (27.1) with $\sigma _ {0}^{2} \gt 0$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝔼[XX'] \gt 0$, $(\widehat{\beta}, \widehat{\sigma}^{2})$ is consistent and $\sqrt{n}$-asymptotically normal (Amemiya (1973); consistency from Newey and McFadden (1994, Theorem 2.7) applied to Olsen's concave reparameterization in `Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)` and mapped back by continuity, since the Tobit parameter space is not compact; asymptotic normality from Newey and McFadden (1994, Theorem 3.3), with that consistency in place of its compact-parameter-space hypotheses). Crucially, unlike uncensored Gaussian QMLE (OLS), the Tobit $\beta$-score $s _ {\beta}(Y, X; \beta, \sigma^{2}) = -\sigma^{-1}\mathbb{1}\lbrace Y = 0\rbrace\lambda(-X'\beta/\sigma)X + \sigma^{-2}\mathbb{1}\lbrace Y \gt 0\rbrace(Y - X'\beta)X$ fails to have mean zero at $\beta _ {0}$ under either conditional heteroskedasticity or non-normality: if $e \mid X \sim \mathrm{N}(0, \sigma^{2}(X))$ with nonconstant $\sigma^{2}(X)$, then $𝔼[s _ {\beta}(Y, X; \beta _ {0}, \sigma^{2}) \mid X] = \sigma^{-1}X\bigl\lbrace-\Phi(-X'\beta _ {0}/\sigma(X))\lambda(-X'\beta _ {0}/\sigma) + \frac{\sigma(X)}{\sigma}\phi(X'\beta _ {0}/\sigma(X))\bigr\rbrace \ne 0$ for every constant ${\sigma \gt 0}$ (Hurd (1979); Arabmazar and Schmidt (1981)), and if $e \perp X$ is homoskedastic ($𝔼[e] = 0$, $\mathop{\mathrm{var}}\nolimits(e) = \sigma _ {0}^{2}$) with non-normal CDF $F _ {e}$, then $𝔼[s _ {\beta}(Y, X; \beta _ {0}, \sigma _ {0}^{2}) \mid X] = \sigma _ {0}^{-1}X\bigl\lbrace-F _ {e}(-X'\beta _ {0})\lambda(-X'\beta _ {0}/\sigma _ {0}) + \sigma _ {0}^{-1}𝔼[e\mathbb{1}\lbrace e \gt -X'\beta _ {0}\rbrace]\bigr\rbrace \ne 0$ in general (Arabmazar and Schmidt (1982); Goldberger (1983)), making Tobit MLE inconsistent.

**Note.** Footnote 3 notes that since the distribution function is discontinuous at $y = 0$, the density is technically the derivative with respect to a mixed continuous/discrete measure. Amemiya (1973) established the asymptotic normality of the Tobit MLE. Section 27.5 Tobit Estimator. Source passage: Ch_27/Ch_27.md, lines 152-181; manuscript p. 857-858.

**Note (references).** (1) Amemiya, Takeshi (1973): “Regression analysis when the dependent variable is truncated normal,” *Econometrica*, 41, 997-1016. · [DOI 10.2307/1914031](https://doi.org/10.2307/1914031) (2) Arabmazar, Abbas and Peter Schmidt (1981): “Further evidence on the robustness of the Tobit estimator to heteroskedasticity,” *Journal of Econometrics*, 17, 253-258. · [DOI 10.1016/0304-4076(81)90029-4](https://doi.org/10.1016/0304-4076%2881%2990029-4) (3) Arabmazar, Abbas and Peter Schmidt (1982): “An investigation of the robustness of the Tobit estimator to non-normality,” *Econometrica*, 50, 1055-1063. · [DOI 10.2307/1912776](https://doi.org/10.2307/1912776) (4) Goldberger, Arthur S. (1983): “Abnormal selection bias,” in Samuel Karlin, Takeshi Amemiya, and Leo A. Goodman (editors) *Studies in Econometrics, Time Series, and Multivariate Statistics*, 67-84, Academic Press. · [DOI 10.1016/b978-0-12-398750-1.50009-7](https://doi.org/10.1016/b978-0-12-398750-1.50009-7) (5) Hurd, Michael (1979): “Estimation in truncated samples when there is heteroscedasticity,” *Journal of Econometrics*, 11, 247-258. · [DOI 10.1016/0304-4076(79)90039-3](https://doi.org/10.1016/0304-4076%2879%2990039-3) (6) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (7) Olsen, Randall J. (1978): “Note on the uniqueness of the maximum likelihood estimator for the Tobit model,” *Econometrica*, 46, 1211-1215. · [DOI 10.2307/1911445](https://doi.org/10.2307/1911445) (8) Pratt, John W. (1981): “Concavity of the log likelihood,” *Journal of the American Statistical Association*, 76, 103-106. · [DOI 10.1080/01621459.1981.10477613](https://doi.org/10.1080/01621459.1981.10477613)
