[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 regression scoring estimator)

**Depends on:** Definition (11.13 factor model), Definition (11.13 communality and uniqueness), Definition (11.13 Gaussian maximum likelihood factor estimator)

**Statement.**
A second estimator for the factors can be constructed from the multivariate linear projection of $F$ on $X$. This is $F=𝑨 X+\xi$ where the coefficient matrix $𝑨$ is $r \times k$. The coefficient matrix equals

$$
    𝑨=𝔼\left[F X^{\prime}\right] 𝔼\left[X X^{\prime}\right]^{-1}=\Lambda^{\prime} \Sigma^{-1},
$$

the second equation using $𝔼\left[F X^{\prime}\right]=𝔼\left[F(\Lambda F+u)^{\prime}\right]=𝔼\left[F F^{\prime}\right] \Lambda^{\prime}+𝔼\left[F u^{\prime}\right]=\Lambda^{\prime}$. The predicted value of $F _ {i}$ is $F _ {i}^{\ast}=𝑨 X _ {i}=\Lambda^{\prime} \Sigma^{-1} X _ {i}$. This motivates the **regression scoring** estimator

$$
    \bar{F} _ {i}=\widehat{\Lambda}^{\prime} \widehat{\Sigma}^{-1} X _ {i} .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\Sigma = \Lambda\Lambda^{\prime} + \Psi \gt 0$ (guaranteed whenever ${\Psi \gt 0}$) for $F _ {i}^{\ast} = \Lambda^{\prime}\Sigma^{-1}X _ {i}$, and $\widehat{\Sigma} \gt 0$ (or model-implied $\widehat{\Lambda}\widehat{\Lambda}^{\prime} + \widehat{\Psi} \gt 0$, which equals $\widehat{\Sigma}$ on the score subspace at a Gaussian ML stationary point; Magnus and Neudecker (2019, Theorem 17.11)) for $\bar{F} _ {i}$. When ${\Psi \gt 0}$, applying the Sherman–Morrison–Woodbury identity (`Result (A.6 Woodbury matrix identity)`: $(\Psi + \Lambda\Lambda^{\prime})^{-1} = \Psi^{-1} - \Psi^{-1}\Lambda(𝑰 _ {r} + \Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}$) gives $\Lambda^{\prime}\Sigma^{-1} = (𝑰 _ {r} + \Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}$, showing that when $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$, $F _ {i}^{\ast} = (𝑰 _ {r} + (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1})^{-1}\widehat{F} _ {i}$ shrinks the idealized Bartlett estimator $\widehat{F} _ {i}$ toward ${0}$ (and under joint normality $(F _ {i}^{\prime}, u _ {i}^{\prime})^{\prime} \sim \mathrm{N}(0, \mathop{\mathrm{diag}}\nolimits(𝑰 _ {r}, \Psi))$, $F _ {i}^{\ast} = 𝔼[F _ {i} \mid X _ {i}]$ is the exact posterior/conditional mean).

**Note.** Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 905-915; manuscript p. 324.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
