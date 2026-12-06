[Econometrics: records](../README.md) / [`exercises_ch25`](README.md)

### Exercise 25.13

**Depends on:** Definition (25.12 IV probit model and log-likelihood)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.13** Take the endogenous probit model of Section 25.12.

(a) Verify equation (25.16).
(b) Explain why $\varepsilon$ is independent of $e _ {2}$ and $Y _ {2}$.
(c) Verify that the conditional distribution of $Y _ {1}^{\ast}$ is $\mathrm{N}\left(\mu(\theta), \sigma _ {\varepsilon}^{2}\right)$.

**Referenced equations:**

$$
    \begin{aligned}
    Y _ {1}^{\ast} & =\mu(\theta)+\varepsilon  \qquad (25.16)\cr
    \mu(\theta) & =X^{\prime} \beta _ {1}+Y _ {2} \beta _ {2}+\rho\left(Y _ {2}-X^{\prime} \gamma _ {1}-Z^{\prime} \gamma _ {2}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to joint conditional normality $(e _ {1}, e _ {2})^{\prime} \mid (X, Z) \sim \mathrm{N}(0, \Sigma)$ from Section 25.12, parts (a)–(c) require $\sigma _ {21} = \sigma _ {12}$, $\sigma _ {2}^{2} \gt 0$ (so $\rho = \sigma _ {12}/\sigma _ {2}^{2}$ is well-defined), and $\vert\sigma _ {12}\vert \lt \sigma _ {2}$ (so $\sigma _ {\varepsilon}^{2} = 1 - \sigma _ {12}^{2}/\sigma _ {2}^{2} \gt 0$ defines a nondegenerate normal law); in parts (b) and (c), read independence and the conditional distribution of $Y _ {1}^{\ast}$ as conditional on $(X, Z)$ and $(Y _ {2}, X, Z)$, respectively.

**Note.** Asks to verify steps of Result (25.12 IV probit joint density factorization). Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 786-790; manuscript p. 827.
