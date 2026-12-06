[Econometrics: records](../README.md) / [`exercises_ch25`](README.md)

### Exercise 25.11

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.11** Show (25.14). In the logit model show that the right hand side of (25.14) simplies to $\left(Y-\Lambda\left(X^{\prime} \beta\right)\right)^{2}$.

**Referenced equations:**

$$
    h\left(Z^{\prime} \beta\right)^{2}=\frac{g\left(X^{\prime} \beta\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}} Y+\frac{g\left(X^{\prime} \beta\right)^{2}}{\left(1-G\left(X^{\prime} \beta\right)\right)^{2}}(1-Y)=\frac{g\left(X^{\prime} \beta\right)^{2}\left(Y-G\left(X^{\prime} \beta\right)\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}\left(1-G\left(X^{\prime} \beta\right)\right)^{2}} . \qquad (25.14)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y \in \lbrace0, 1\rbrace$, $Z = X\mathbb{1}\lbrace Y = 1\rbrace - X\mathbb{1}\lbrace Y = 0\rbrace$, and $G : ℝ \to (0, 1)$ is differentiable with $g = G^{\prime}$, $0 \lt G(u) \lt 1$ (so denominators in (25.14) are nonzero), and $G(-u) = 1 - G(u)$ for all $u \in ℝ$ (so $g(-u) = g(u){}$).

**Note.** Asks for a proof of Result (25.7 score square identity and logit variance formula). Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 782-782; manuscript p. 827.
