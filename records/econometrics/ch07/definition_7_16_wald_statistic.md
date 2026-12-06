[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.16 Wald statistic)

**Depends on:** Definition (7.10 estimated variance of a transformation), Definition (7.12 t-statistic)

**Statement.**
Let $\theta=r(\beta): ℝ^{k} \rightarrow ℝ^{q}$ be any parameter vector of interest, $\widehat{\theta}$ its estimator, and $\widehat{𝑽} _ {\widehat{\theta}}$ its covariance matrix estimator. Consider the quadratic form

$$
    W(\theta)=(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta}-\theta)=n(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta}-\theta) . \qquad (7.37)
$$

where $\widehat{𝑽} _ {\theta}=n \widehat{𝑽} _ {\widehat{\theta}}$. When $q=1$, then $W(\theta)=T(\theta)^{2}$ is the square of the t-ratio. When $q\gt1, W(\theta)$ is typically called a **Wald statistic** as it was proposed by Wald (1943). We are interested in its sampling distribution.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $W(\theta)$ in (7.37) requires $1 \le q \le k$ and nonsingularity of the $q \times q$ symmetric matrix $\widehat{𝑽} _ {\theta} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}\widehat{𝑹}$ (which holds w.p.a. 1 under `Assumptions 7.2`, `7.3`, and `7.4`, with `Matrix.inv` $= 0$ off $\lbrace\det\widehat{𝑽} _ {\theta} \gt 0\rbrace$ ensuring global Borel measurability and $W(\theta) \ge 0$). Note that $W(\theta)$ is algebraically invariant under invertible affine reparameterizations $\widetilde{r}(\beta) = 𝒂 + 𝑩r(\beta)$ ($𝑩 \in \mathrm{GL} _ {q}(ℝ){}$), whereas for nonlinear diffeomorphisms $g \circ r$ it is not finite-sample invariant (Gregory and Veall (1985)), though $W _ {g \circ r}(g(\theta)) - W _ {r}(\theta) = o _ {p}(1)$ at the true $\theta$.

**Note.** Section 7.16 Wald Statistic. Source passage: Ch_07/Ch_07.md, lines 1099-1105; manuscript p. 184.

**Note (references).** (1) Gregory, Allan W. and Michael R. Veall (1985): “On formulating Wald tests of nonlinear restrictions,” *Econometrica*, 53, 1465-1468. · [DOI 10.2307/1913221](https://doi.org/10.2307/1913221) (2) Wald, Abraham. (1943): “Tests of statistical hypotheses concerning several parameters when the number of observations is large,” *Transactions of the American Mathematical Society*, 54, 426-482. · [DOI 10.1090/s0002-9947-1943-0012401-3](https://doi.org/10.1090/s0002-9947-1943-0012401-3)
