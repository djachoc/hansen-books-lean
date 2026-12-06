[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.24 restricted parametric bootstrap)

**Depends on:** Procedure (10.24 parametric bootstrap), Definition (10.23 criterion-based statistic)

**Statement.**
Third, consider tests of the hypothesis $r(\beta)=\theta _ {0}$. In this context we can also construct a restricted estimator $\widetilde{\beta}$ (for example the restricted MLE) which satisfies the hypothesis $r(\widetilde{\beta})=\theta _ {0}$. Then we can generate bootstrap samples by simulating from the distribution $Y _ {i}^{\ast} \sim F(y \mid \widetilde{\beta})$, or in the conditional context from $Y _ {i}^{\ast} \sim F\left(y \mid X _ {i}, \widetilde{\beta}\right)$. When this is done the true value of $\beta$ in the bootstrap is $\widetilde{\beta}$ which satisfies the hypothesis. So in this context the correct values of the bootstrap statistics are

$$
    \begin{gathered}
    T^{\ast}=\frac{\widehat{\theta}^{\ast}-\theta _ {0}}{s\left(\widehat{\theta}^{\ast}\right)} \cr
    W^{\ast}=\left(\widehat{\theta}^{\ast}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{\ast-1}\left(\widehat{\theta}^{\ast}-\theta _ {0}\right) \cr
    J^{\ast}=\min _ {r(\beta)=\theta _ {0}} J^{\ast}(\beta)-\min _ {\beta} J^{\ast}(\beta) \cr
    \mathrm{LR}^{\ast}=2\left(\max _ {\beta} \ell _ {n}^{\ast}(\beta)-\max _ {r(\beta)=\theta _ {0}} \ell _ {n}^{\ast}(\beta)\right)
    \end{gathered}
$$

and

$$
    \mathrm{F}^{\ast}=\frac{\left(\widetilde{\sigma}^{\ast 2}-\widehat{\sigma}^{\ast 2}\right) / q}{\widehat{\sigma}^{\ast 2} /(n-k)}
$$

where $\widehat{\sigma}^{\ast 2}$ is the unrestricted estimator on the bootstrap sample and $\widetilde{\sigma}^{\ast 2}$ is the restricted estimator which imposes the restriction $𝑹^{\prime} \beta=\theta _ {0}$.

**Note (addendum).** Mathematical completion: Under $ℍ _ 0 : r(\beta _ 0) = \theta _ 0$ in a correctly specified quadratic-mean differentiable model with $\sqrt{n}(\widetilde{\beta} _ n - \beta _ 0) = O _ p(1)$ and $r(\widetilde{\beta} _ n) = \theta _ 0$, simulating $Y _ i^\ast \sim F(\cdot \mid \widetilde{\beta} _ n)$ places the bootstrap data-generating process *inside* the null hypothesis, so centering $T^\ast, W^\ast, J^\ast, \mathrm{LR}^\ast, \mathrm{F}^\ast$ at $\theta _ 0$ is exact; moreover, whenever the test statistic is **exact finite-sample pivotal** across $\lbrace\beta : r(\beta) = \theta _ 0\rbrace$ (as holds for $\vert T\vert$ and $\mathrm{F}$ in the normal linear regression model with fixed $𝑿$, where $T^\ast \mid 𝑿 \sim t _ {n-k}$ and $\mathrm{F}^\ast \mid 𝑿 \sim F _ {q, n-k}$ do not depend on $(\widetilde{\beta}, \widetilde{\sigma}^2)$ at all!), the $(B+1)$-adjusted restricted parametric bootstrap test is an exact finite-sample Monte Carlo test (Dufour (2006, Proposition 2.2)) with $ℙ(\widetilde{p} _ B^\ast \le \alpha \mid ℍ _ 0) = \alpha$ whenever $(B+1)\alpha \in ℕ$!

**Note.** Section 10.24 Parametric Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1358-1375; manuscript p. 291.

**Note (references).** (1) Dufour, Jean-Marie (2006): “Monte Carlo tests with nuisance parameters: A general approach to finite-sample inference and nonstandard asymptotics,” *Journal of Econometrics*, 133, 443-477. · [DOI 10.1016/j.jeconom.2005.06.007](https://doi.org/10.1016/j.jeconom.2005.06.007)
