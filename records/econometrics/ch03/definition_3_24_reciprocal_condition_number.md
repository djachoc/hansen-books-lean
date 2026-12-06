[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.24 reciprocal condition number)

**Depends on:** Definition (3.10 stacked regression model)

**Statement.**
How can we numerically check if a matrix $𝑨$ is singular? A standard diagnostic is the **reciprocal condition number**

$$
    C=\frac{\lambda _ {\min }(𝑨)}{\lambda _ {\max }(𝑨)} .
$$

If $C=0$ then $𝑨$ is singular. If $C=1$ then $𝑨$ is perfectly balanced. If $C$ is extremely small we say that $𝑨$ is **ill-conditioned**. The reciprocal condition number can be calculated in MATLAB or R by the `rcond` command. Unfortunately, there is no accepted tolerance for how small $C$ should be before regarding $𝑨$ as numerically singular, in part since `rcond(A)` can return a positive (but small) result even if $𝑨$ is algebraically singular. However, in double precision (which is typically used for computation) numerical accuracy is bounded by $2^{-52} \simeq \text{2e-16}$, suggesting the minimum bound $C \geq \text{2e-16}$.

Checking for numerical singularity is complicated by the fact that low values of $C$ can also be caused by unbalanced or highly correlated regressors.

**Note (addendum).** Mathematical completion: For $𝑨 = 𝑿^{\prime}𝑿 \in ℝ^{k \times k}$ ($𝑨 \ge 0$, so all eigenvalues are real and nonnegative by item 4 of `Theorem A.4`), $C = \lambda _ {\min}(𝑨)/\lambda _ {\max}(𝑨) \in [0, 1]$ is well-defined whenever $𝑿 \ne 𝟎 _ {n \times k}$ (which ensures $\lambda _ {\max}(𝑨) \gt 0$; at $𝑿 = 𝟎$, ${0}/0$ is undefined), with $C = 0 \iff \lambda _ {\min}(𝑨) = 0 \iff \det 𝑨 = 0$ (`Theorem A.2` item 3) and $C = 1 \iff \lambda _ {\min}(𝑨) = \lambda _ {\max}(𝑨) = c \gt 0 \iff 𝑨 = c𝑰 _ {k}$ (`Theorem A.3`). When $𝑨 \gt 0$, $C = \kappa _ {2}(𝑨)^{-1}$ is the reciprocal of the spectral condition number $\kappa _ {2}(𝑨) := \Vert 𝑨\Vert _ {2}\Vert 𝑨^{-1}\Vert _ {2} = \lambda _ {\max}(𝑨)/\lambda _ {\min}(𝑨) \ge 1$ (`Definition (A.23 spectral norm)`, Horn and Johnson (2012, Section 5.8)), which bounds relative solution perturbations in $𝑨\widehat{\beta} = 𝒄$. Note that MATLAB's and R's `rcond(A)` actually estimate the $\ell _ {1}$-norm reciprocal condition number $(\Vert 𝑨\Vert _ {1}\Vert 𝑨^{-1}\Vert _ {1})^{-1}$ rather than the eigenvalue ratio $\lambda _ {\min}(𝑨)/\lambda _ {\max}(𝑨)$, though on $ℝ^{k \times k}$ the two agree within $k^{-1} \le \kappa _ {1}(𝑨)/\kappa _ {2}(𝑨) \le k$ (Horn and Johnson (2012, Problem 5.6.P23)).

**Note.** Section 3.24 Collinearity Errors. Source passage: Ch_03/Ch_03.md, lines 1278-1286; manuscript p. 89.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
