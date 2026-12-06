[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 Bartlett scoring estimator)

**Depends on:** Definition (11.13 factor model), Definition (11.13 Gaussian maximum likelihood factor estimator)

**Statement.**
It is often of interest to estimate the factors $F _ {i}$. Given $\Lambda$ the equation $X _ {i}=\Lambda F _ {i}+u _ {i}$ can be viewed as a regression with coefficient $F _ {i}$. Its least squares estimator is $\widehat{F} _ {i}=\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}$. The GLS estimator (taking into account the covariance matrix of $u _ {i}$ ) is $\widehat{F} _ {i}=\left(\Lambda^{\prime} \Psi^{-1} \Lambda\right)^{-1} \Lambda^{\prime} \Psi^{-1} X _ {i}$. This motivates the **Bartlett scoring** estimator

$$
    \widetilde{F} _ {i}=\left(\widehat{\Lambda}^{\prime} \widehat{\Psi}^{-1} \widehat{\Lambda}\right)^{-1} \widehat{\Lambda}^{\prime} \widehat{\Psi}^{-1} X _ {i} .
$$

**Note (addendum).** Mathematical completion: Algebraic well-posedness requires $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$ for the idealized OLS score $(\Lambda^{\prime}\Lambda)^{-1}\Lambda^{\prime}X _ {i}$, both $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$ and ${\Psi \gt 0}$ ($\min _ {1 \le j \le k}\psi _ {j} \gt 0$) for the idealized GLS score $\widehat{F} _ {i} = (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}X _ {i}$, and both $\mathop{\mathrm{rank}}\nolimits(\widehat{\Lambda}) = r$ and $\min _ {1 \le j \le k}\widehat{\psi} _ {j} \gt 0$ (no Heywood zero-uniqueness boundary) for the feasible Bartlett score $\widetilde{F} _ {i}$. Note that $\widetilde{F} _ {i}$ is orthogonally equivariant: replacing $\widehat{\Lambda}$ by $\widehat{\Lambda}𝑮$ ($𝑮 \in O(r){}$) transforms $\widetilde{F} _ {i}$ to $𝑮^{\prime}\widetilde{F} _ {i}$.

**Note.** In Stata, Bartlett factor scores are computed after `factor` using `predict` with the `bartlett` option (printed as `barlett` at the end of Section 11.13). Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 891-895; manuscript p. 323.
