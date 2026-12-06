[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.6 population Hessian matrices)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value)

**Statement.**
We now describe the full rank condition (25.9) for the logit and probit models. For the probit model $H _ {\text {logit }}(-x)=H _ {\text {logit }}(x)$ is symmetric about zero, so $H _ {\text {logit }}\left(Z^{\prime} \beta\right)=H _ {\text {logit }}\left(X^{\prime} \beta\right)=\Lambda\left(X^{\prime} \beta\right)\left(1-\Lambda\left(X^{\prime} \beta\right)\right)$. We deduce that (25.9) is the same as

$$
    𝑸 _ {\text {logit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} \Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\left(1-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)\right]\gt0 . \qquad (25.10)
$$

For the probit model the condition (25.9) is

$$
    𝑸 _ {\text {probit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} H _ {\text {probit }}\left(Z^{\prime} \beta^{\text {probit }}\right)\right]\gt0 . \qquad (25.11)
$$

**Referenced equations:**

$$
    𝔼\left[X X^{\prime} H\left(X^{\prime} \beta _ {0}\right)\right]\gt0 . \qquad (25.9)
$$

**Note (printed slip).** The second sentence prints 'For the probit model $H _ {\text{logit}}(-x) = H _ {\text{logit}}(x)$ is symmetric about zero'; read 'For the logit model $H _ {\text{logit}}(-x) = H _ {\text{logit}}(x)$ is symmetric about zero'.

**Note (printed slip).** Referenced equation (25.9) prints $𝔼[X X' H(X'\beta _ 0)] \gt 0$; for a general link without symmetry of $H$, read $𝔼[X X' H(Z'\beta _ 0)] \gt 0$ as in (25.11).

**Note (addendum).** Mathematical completion: Under $𝔼\Vert X\Vert^{2} \lt \infty$, both $𝑸 _ {\mathrm{logit}}$ and $𝑸 _ {\mathrm{probit}}$ are finite symmetric $k \times k$ matrices (since $0 \lt \Lambda(u)(1 - \Lambda(u)) \le 1/4$ and $0 \lt H _ {\mathrm{probit}}(u) \lt 1$), and because both scalar weights are strictly positive everywhere on $ℝ$, for any $c \in ℝ^{k} \setminus \lbrace0\rbrace$ we have $𝔼[(X^{\prime}c)^{2}H(Z^{\prime}\beta _ {0})] \gt 0 \iff ℙ[X^{\prime}c \ne 0] \gt 0 \iff c^{\prime}𝔼[XX^{\prime}]c \gt 0$; thus under $𝔼\Vert X\Vert^{2} \lt \infty$, both (25.10) and (25.11) are equivalent to the model-free regressor full-rank condition $𝔼[XX^{\prime}] \gt 0$. Note also a crucial structural contrast under misspecification: $𝑸 _ {\mathrm{logit}}$ depends only on the marginal distribution of $X$ and $\beta^{\mathrm{logit}}$, whereas conditioning (25.11) on $X$ gives $𝑸 _ {\mathrm{probit}} = 𝔼[XX^{\prime}(P(X)H _ {\mathrm{probit}}(X^{\prime}\beta^{\mathrm{probit}}) + (1 - P(X))H _ {\mathrm{probit}}(-X^{\prime}\beta^{\mathrm{probit}}))]$, which depends explicitly on $P(X) = 𝔼[Y \mid X]$ because $H _ {\mathrm{probit}}(-u) \ne H _ {\mathrm{probit}}(u)$ for $u \ne 0$.

**Note.** In general Section 25.6 defines $𝑸(\beta) = -\frac{\partial^2}{\partial \beta \partial \beta'}\ell(\beta) = 𝔼[X X' H(Z'\beta)]$, written $𝑸 _ {\text{logit}}(\beta)$ and $𝑸 _ {\text{probit}}(\beta)$ for the logit and probit models in Section 25.14. Section 25.6 Pseudo-True Values. Source passage: Ch_25/Ch_25.md, lines 315-325; manuscript p. 818.
