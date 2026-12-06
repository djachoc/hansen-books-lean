[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.5 binary choice log-likelihood and MLE)

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 probit model), Definition (25.3 logit model)

**Statement.**
In the index model $ℙ[Y=1 \mid X]=G\left(X^{\prime} \beta\right), Y$ is conditionally Bernoulli, so its conditional probability mass function is

$$
    \pi(Y \mid X)=G\left(X^{\prime} \beta\right)^{Y}\left(1-G\left(X^{\prime} \beta\right)\right)^{1-Y}=G\left(X^{\prime} \beta\right)^{Y} G\left(-X^{\prime} \beta\right)^{1-Y}=G\left(Z^{\prime} \beta\right) \qquad (25.5)
$$

where

$$
    Z=\left\lbrace\begin{array}{cc}
    X & \text { if } Y=1 \cr
    -X & \text { if } Y=0 .
    \end{array}\right.
$$

Taking logs and summing across observations we obtain the log-likelihood function:

$$
    \ell _ {n}(\beta)=\sum _ {i=1}^{n} \log G\left(Z _ {i}^{\prime} \beta\right) .
$$

For the probit and logit models this is

$$
    \begin{aligned}
    \ell _ {n}^{\text {probit }}(\beta) & =\sum _ {i=1}^{n} \log \Phi\left(Z _ {i}^{\prime} \beta\right) \cr
    \ell _ {n}^{\mathop{\mathrm{logit}}\nolimits}(\beta) & =\sum _ {i=1}^{n} \log \Lambda\left(Z _ {i}^{\prime} \beta\right) .
    \end{aligned}
$$

The MLE is the value which maximizes $\ell _ {n}(\beta)$. We write this as

$$
    \begin{aligned}
    \widehat{\beta}^{\text {probit }} & =\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}^{\text {probit }}(\beta) \cr
    \widehat{\beta}^{\text {logit }} & =\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}^{\text {logit }}(\beta) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Writing $Z = (2Y - 1)X$, for $Y \in \lbrace0, 1\rbrace$ and ${1} - G(u) = G(-u)$ one checks (25.5) case-by-case: at $Y = 1$, $G(X^{\prime}\beta)^{1}(1 - G(X^{\prime}\beta))^{0} = G(X^{\prime}\beta) = G(Z^{\prime}\beta)$, and at $Y = 0$, $G(X^{\prime}\beta)^{0}G(-X^{\prime}\beta)^{1} = G(-X^{\prime}\beta) = G(Z^{\prime}\beta)$. Forming $\ell _ {n}(\beta) = \sum _ {i=1}^{n}\log G(Z _ {i}^{\prime}\beta) \in (-\infty, 0)$ as the conditional log-likelihood given $(X _ {1}, \dots, X _ {n})$ requires conditional independence of $(Y _ {1}, \dots, Y _ {n})$ given $(X _ {1}, \dots, X _ {n})$ and strict positivity $0 \lt G(u) \lt 1$ on $ℝ$ (satisfied by $\Phi$ and $\Lambda$). Crucially, on the unrestricted space $\beta \in ℝ^{k}$, $\mathop{\mathrm{argmax}}\nolimits _ {\beta \in ℝ^{k}}\ell _ {n}(\beta)$ can be empty even when $𝑿 = [X _ {1}, \dots, X _ {n}]^{\prime}$ has full column rank $k$: by Albert and Anderson (1984, Theorem 1) and Correia, Guimarães, and Zylkin (2026, Proposition 1), a finite maximizer $\widehat{\beta} \in ℝ^{k}$ fails to exist if and only if the sample exhibits complete or quasi-complete separation, i.e., there exists $\gamma^{\ast} \in ℝ^{k} \setminus \lbrace0\rbrace$ such that $Z _ {i}^{\prime}\gamma^{\ast} \ge 0$ for all $i = 1, \dots, n$ (along $\beta + t\gamma^{\ast}$ as $t \to +\infty$, $\ell _ {n}(\beta + t\gamma^{\ast})$ increases strictly toward a boundary supremum at infinity); on a compact parameter set $B \subset ℝ^{k}$ (`Theorem 25.1`–`Theorem 25.2`), continuity of $\ell _ {n}$ guarantees a measurable maximizer on $B$ for every sample by Jennrich (1969, Lemma 2).

**Note.** Verification of the conditional probability mass function identity (25.5) is posed in Exercise 25.4 (marked UNVERIFIED). Section 25.5 Likelihood. Source passage: Ch_25/Ch_25.md, lines 178-206, 246-253; manuscript p. 816-817.

**Note (references).** (1) Albert, A. and J. A. Anderson (1984): “On the existence of maximum likelihood estimates in logistic regression models,” *Biometrika*, 71, 1-10. · [DOI 10.1093/biomet/71.1.1](https://doi.org/10.1093/biomet/71.1.1) (2) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989) (3) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)
