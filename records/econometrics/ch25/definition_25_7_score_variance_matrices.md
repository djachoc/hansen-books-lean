[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.7 score variance matrices)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.5 binary choice score and Hessian), Definition (25.6 expected log-likelihood and pseudo-true value)

**Statement.**
The variance of the score is $\Omega=𝔼\left[X X^{\prime} h\left(Z^{\prime} \beta\right)^{2}\right]$. In the logit model we have the simplification

$$
    \Omega _ {\text {logit }}=𝔼\left[X X^{\prime}\left(Y-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)^{2}\right] \qquad (25.12)
$$

(explained below). We do not have a similar simplification for the probit model (except under correct specification, discussed below) and thus define

$$
    \Omega _ {\text {probit }}=𝔼\left[X X^{\prime} \lambda\left(Z^{\prime} \beta^{\text {probit }}\right)^{2}\right] . \qquad (25.13)
$$

**Note (addendum).** Mathematical completion: For a single observation, the score vector is $s(Y, X, \beta) = Z h(Z^{\prime}\beta)$, whose outer product satisfies $s(Y, X, \beta)s(Y, X, \beta)^{\prime} = ZZ^{\prime}h(Z^{\prime}\beta)^{2} = XX^{\prime}h(Z^{\prime}\beta)^{2}$ since $Z = (2Y - 1)X$ and $(2Y - 1)^{2} = 1$ for $Y \in \lbrace0, 1\rbrace$. Interpreting $\Omega = 𝔼[XX^{\prime}h(Z^{\prime}\beta _ {0})^{2}]$ as the covariance matrix $\mathop{\mathrm{var}}\nolimits[s(Y, X, \beta _ {0})]$ requires $𝔼[s(Y, X, \beta _ {0})] = 0$, which holds when $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$ maximizes $\ell(\beta)$ and local integrable domination justifies $\nabla _ {\beta}\ell(\beta _ {0}) = 𝔼[Zh(Z^{\prime}\beta _ {0})] = 0$. Entrywise finiteness (and symmetry/positive semidefiniteness ${\Omega \ge 0}$) holds under $𝔼\Vert X\Vert^{2} \lt \infty$ for $\Omega _ {\mathrm{logit}}$ (since $\vert Y - \Lambda(X^{\prime}\beta^{\mathrm{logit}})\vert \le 1$) and under $𝔼\Vert X\Vert^{4} \lt \infty$ for $\Omega _ {\mathrm{probit}}$ under general misspecification (since $\lambda(Z^{\prime}\beta)^{2} \le 2 + 2\Vert\beta\Vert^{2}\Vert X\Vert^{2}$; under correct specification, (25.15) is bounded by $𝔼[XX^{\prime}]$ since $\lambda(u)\lambda(-u) \lt 1$, so $𝔼\Vert X\Vert^{2} \lt \infty$ suffices).

**Note.** Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 338-348; manuscript p. 818-819.
