[Econometrics: records](../README.md) / [`ch25`](README.md)

### Result (25.7 score square identity and logit variance formula)

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.7 score variance matrices)

**Regime.** binary outcome Y in {0, 1} with symmetric differentiable link G(x) and logit specialization G = Lambda

**Delivers.** algebraic identity for h(Z'beta)^2 and simplified logit score variance Omega_logit = E[X X' (Y - Lambda(X'beta^logit))^2]

**Statement.**
To see (25.12), with some algebra you can show that

$$
    h\left(Z^{\prime} \beta\right)^{2}=\frac{g\left(X^{\prime} \beta\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}} Y+\frac{g\left(X^{\prime} \beta\right)^{2}}{\left(1-G\left(X^{\prime} \beta\right)\right)^{2}}(1-Y)=\frac{g\left(X^{\prime} \beta\right)^{2}\left(Y-G\left(X^{\prime} \beta\right)\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}\left(1-G\left(X^{\prime} \beta\right)\right)^{2}} . \qquad (25.14)
$$

In the logit model the right side simplifies to $\left(Y-\Lambda\left(X^{\prime} \beta\right)\right)^{2}$. This implies

$$
    \Omega _ {\text {logit }}=𝔼\left[X X^{\prime} h _ {\text {logit }}\left(Z^{\prime} \beta\right)^{2}\right]=𝔼\left[X X^{\prime}\left(Y-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)^{2}\right]
$$

as claimed.

**Referenced equations:**

$$
    \Omega _ {\text {logit }}=𝔼\left[X X^{\prime}\left(Y-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)^{2}\right] \qquad (25.12)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (25.14) and (25.12)): Assume $Y \in \lbrace0, 1\rbrace$, $Z = X\mathbb{1}\lbrace Y = 1\rbrace - X\mathbb{1}\lbrace Y = 0\rbrace$, and $G : ℝ \to (0, 1)$ is differentiable with $g = G^{\prime}$ and symmetric $G(-u) = 1 - G(u)$ (so differentiating gives $g(-u) = g(u){}$). Set $u := X^{\prime}\beta$ and $p := G(u) \in (0, 1)$, so $h(t) = g(t)/G(t)$ satisfies $h(u) = g(u)/p$ and $h(-u) = g(-u)/G(-u) = g(u)/(1 - p)$. Because $Y \in \lbrace0, 1\rbrace$ implies $\psi(Y) = \psi(1)Y + \psi(0)(1 - Y)$ for any real function $\psi$, evaluating $h(Z^{\prime}\beta)^{2}$ on $\lbrace Y = 1\rbrace$ ($Z^{\prime}\beta = u$) and $\lbrace Y = 0\rbrace$ ($Z^{\prime}\beta = -u$) yields the first equality in (25.14): $h(Z^{\prime}\beta)^{2} = \frac{g(u)^{2}}{p^{2}}Y + \frac{g(u)^{2}}{(1 - p)^{2}}(1 - Y)$. Next, using $Y^{2} = Y$, $(1 - Y)^{2} = 1 - Y$, and $Y(1 - Y) = 0$ on ${\lbrace0, 1\rbrace}$, expand $(Y - p)^{2} = ((1 - p)Y - p(1 - Y))^{2} = (1 - p)^{2}Y + p^{2}(1 - Y)$; dividing both sides by $p^{2}(1 - p)^{2} \gt 0$ and multiplying by $g(u)^{2}$ yields $\frac{g(u)^{2}}{p^{2}}Y + \frac{g(u)^{2}}{(1 - p)^{2}}(1 - Y) = \frac{g(u)^{2}(Y - p)^{2}}{p^{2}(1 - p)^{2}}$, proving the second equality in (25.14). Specializing to the logit model $G = \Lambda$, `Definition (25.5 log-link derivatives and inverse Mills ratio)` gives $g(u) = \Lambda^{\prime}(u) = \Lambda(u)(1 - \Lambda(u)) = p(1 - p)$, so $g(u)^{2}/(p^{2}(1 - p)^{2}) = 1$ identically and $h _ {\mathrm{logit}}(Z^{\prime}\beta)^{2} = (Y - \Lambda(X^{\prime}\beta))^{2}$; multiplying by $XX^{\prime}$ and taking expectations at $\beta = \beta^{\mathrm{logit}}$ (assuming $𝔼\Vert X\Vert^{2} \lt \infty$) yields (25.12).

**Note.** Verification of (25.14) and its specialization to the logit model is posed in Exercise 25.11 (marked UNVERIFIED). Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 350-362; manuscript p. 819.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L910-L932)
