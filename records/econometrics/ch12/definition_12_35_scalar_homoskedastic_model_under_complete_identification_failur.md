[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.35 scalar homoskedastic model under complete identification failure)

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
Take the simplest case where $k _ {1}=0$ and $k _ {2}=\ell _ {2}=1$. Then the model may be written as

$$
    \begin{aligned}
    & Y=X \beta+e  \qquad (12.69)\cr
    & X=Z \gamma+u
    \end{aligned}
$$

and $\Gamma _ {22}=\gamma=𝔼[Z X] / 𝔼\left[Z^{2}\right]$. We see that $\beta$ is identified if and only if ${\gamma \neq 0}$, which occurs when $𝔼[X Z] \neq 0$. Thus identification hinges on the existence of correlation between the excluded exogenous variable and the included endogenous variable.

Suppose this condition fails. In this case $\gamma=0$ and $𝔼[X Z]=0$. We now analyze the distribution of the least squares and IV estimators of $\beta$. For simplicity we assume conditional homoskedasticity and normalize the variances of $e, u$, and $Z$ to unity. Thus

$$
    \mathop{\mathrm{var}}\nolimits\left[\left.\binom{e}{u} \right\rvert\thinspace Z\right]=\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right) . \qquad (12.70)
$$

The errors have non-zero correlation ${\rho \neq 0}$ when the variables are endogenous.

**Note (addendum).** Mathematical completion: In (12.69)–(12.70), maintaining $𝔼[Z e] = 0$, $𝔼[Z u] = 0$ (and $𝔼[e \mid Z] = 𝔼[u \mid Z] = 0$ so $\mathop{\mathrm{var}}\nolimits[(e, u)^{\prime} \mid Z] = 𝔼[(e, u)^{\prime}(e, u) \mid Z]$!), $𝔼[Z^{2}] = 1$, and $\gamma = 0$ ($X = u$), positive semidefiniteness of the conditional covariance matrix in (12.70) requires ${\vert\rho\vert \le 1}$ (since $\det\bigl(\substack{1\cr \rho}\mkern4mu \substack{\rho\cr 1}\bigr) = 1 - \rho^{2} \ge 0$), and non-degeneracy of the joint error distribution requires ${\vert\rho\vert \lt 1}$. By `Theorem 2.1` and `Theorem 2.3` (applied to the nonnegative products $Z^{2}e^{2}$, $Z^{2}u^{2}$ and to $Z^{2}e u$ through truncation and monotone convergence), (12.70) combined with $𝔼[Z^{2}] = 1$ automatically implies finite unconditional second moments $𝔼[e^{2}] = 𝔼[u^{2}] = 1$, $𝔼[eu] = \rho$, and $\mathop{\mathrm{Cov}}\nolimits\big((Ze, Zu)^{\prime}\big) = 𝔼\big[Z^{2}𝔼[(e, u)^{\prime}(e, u) \mid Z]\big] = \bigl(\substack{1\cr \rho}\mkern4mu \substack{\rho\cr 1}\bigr)$, without requiring fourth moments of $Z$!

**Note.** Specifies the zero-first-stage scalar IV model (12.69) with $\gamma = 0$ and unit-variance homoskedastic error covariance (12.70) with endogeneity correlation $\rho$. Section 12.35 Identification Failure. Source passage: Ch_12/Ch_12.md, lines 2550-2570; manuscript p. 385.
