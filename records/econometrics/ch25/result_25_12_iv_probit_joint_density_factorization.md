[Econometrics: records](../README.md) / [`ch25`](README.md)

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
