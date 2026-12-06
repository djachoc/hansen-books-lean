[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.5 binary choice score and Hessian)

**Depends on:** Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio)

**Statement.**
The likelihood score and Hessian are

$$
    \begin{aligned}
    S _ {n}(\beta) & =\frac{\partial}{\partial \beta} \ell _ {n}(\beta)=\sum _ {i=1}^{n} Z _ {i} h\left(Z _ {i}^{\prime} \beta\right)  \qquad (25.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    ℋ _ {n}(\beta) & =-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}(\beta)=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} H\left(Z _ {i}^{\prime} \beta\right) . \qquad (25.7)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $G \in C^{2}(ℝ)$ with $G(u) \gt 0$ for all $u \in ℝ$, applying the chain rule to $\beta \mapsto \log G(Z _ {i}^{\prime}\beta)$ via $\frac{\partial}{\partial\beta}(Z _ {i}^{\prime}\beta) = Z _ {i}$ gives (25.6), and differentiating a second time via $\frac{\partial}{\partial\beta^{\prime}}[Z _ {i}h(Z _ {i}^{\prime}\beta)] = Z _ {i}h^{\prime}(Z _ {i}^{\prime}\beta)Z _ {i}^{\prime} = -Z _ {i}Z _ {i}^{\prime}H(Z _ {i}^{\prime}\beta)$ yields (25.7) because $Y _ {i} \in \lbrace0, 1\rbrace$ implies $(2Y _ {i} - 1)^{2} = 1$ and hence $Z _ {i}Z _ {i}^{\prime} = (2Y _ {i} - 1)^{2}X _ {i}X _ {i}^{\prime} = X _ {i}X _ {i}^{\prime}$. Note also the residual forms under $G(-u) = 1 - G(u)$ and $g(-u) = g(u)$: $Z _ {i}h(Z _ {i}^{\prime}\beta) = X _ {i}\frac{g(X _ {i}^{\prime}\beta)}{G(X _ {i}^{\prime}\beta)(1 - G(X _ {i}^{\prime}\beta))}(Y _ {i} - G(X _ {i}^{\prime}\beta))$, which in the canonical logit case $g = \Lambda(1 - \Lambda)$ simplifies to $S _ {n}^{\mathrm{logit}}(\beta) = \sum _ {i=1}^{n}X _ {i}(Y _ {i} - \Lambda(X _ {i}^{\prime}\beta))$ and $ℋ _ {n}^{\mathrm{logit}}(\beta) = \sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\Lambda(X _ {i}^{\prime}\beta)(1 - \Lambda(X _ {i}^{\prime}\beta))$ (independent of $Y _ {i}$).

**Note.** Section 25.5 Likelihood. Source passage: Ch_25/Ch_25.md, lines 230-242; manuscript p. 817.
