[Econometrics: records](../README.md) / [`ch25`](README.md)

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
