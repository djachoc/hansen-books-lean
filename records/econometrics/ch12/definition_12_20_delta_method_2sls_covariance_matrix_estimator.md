[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.20 delta-method 2SLS covariance matrix estimator)

**Depends on:** Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators), Definition (12.20 plug-in 2SLS estimator of nonlinear parameter)

**Statement.**
If $r(\beta)$ is differentiable then an estimator of the asymptotic covariance matrix for $\widehat{\theta} _ {2 \text { sls }}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\theta} & =\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹} \cr
    \widehat{𝑹} & =\frac{\partial}{\partial \beta} r\left(\widehat{\beta} _ {2 \mathrm{sls}}\right)^{\prime} .
    \end{aligned}
$$

We similarly define the homoskedastic variance estimator as $\widehat{𝑽} _ {\theta}^{0}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{0} \widehat{𝑹}$.

**Note (addendum).** Mathematical completion: Following `Definition (A.20 vector derivative)`, for $r : 𝒰 \to ℝ^{q}$ ($r(\beta) = (r _ {1}(\beta), \dots, r _ {q}(\beta))^{\prime}$) differentiable on an open set $𝒰 \subseteq ℝ^{k}$, the matrix $\widehat{𝑹} = \frac{\partial}{\partial\beta}r(\widehat{\beta} _ {2\mathrm{sls}})^{\prime} \in ℝ^{k \times q}$ has $(j, m)$ entry $\frac{\partial r _ {m}}{\partial\beta _ {j}}(\widehat{\beta} _ {2\mathrm{sls}})$ (the transpose of the standard $q \times k$ Fréchet Jacobian $Dr(\widehat{\beta} _ {2\mathrm{sls}}){}$), so $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} = Dr(\widehat{\beta} _ {2\mathrm{sls}})\widehat{𝑽} _ {\beta}Dr(\widehat{\beta} _ {2\mathrm{sls}})^{\prime} \in ℝ^{q \times q}$ is conformable and symmetric positive semidefinite whenever $\widehat{𝑽} _ {\beta} \ge 0$, and strictly positive definite if and only if $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$ and $\mathop{\mathrm{col}}\nolimits(\widehat{𝑹}) \cap \ker(\widehat{𝑽} _ {\beta}) = \lbrace0\rbrace$ (implied by $\widehat{𝑽} _ {\beta} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$, `Theorem A.4`).

**Note.** Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1292-1301; manuscript p. 358.
