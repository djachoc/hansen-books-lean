[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.14 estimated covariance under nonlinear constraints)

**Depends on:** Definition (8.14 nonlinearly constrained estimators), Definition (8.8 efficient minimum distance estimator), Assumption 8.3

**Statement.**
The asymptotic covariance matrix for the efficient minimum distance estimator can be estimated by

$$
    \widehat{𝑽} _ {\beta}^{\ast}=\widehat{𝑽} _ {\beta}-\widehat{𝑽} _ {\beta} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}
$$

where

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r\left(\widetilde{\beta} _ {\mathrm{md}}\right)^{\prime} . \qquad (8.48)
$$

Standard errors for the elements of $\widetilde{\beta} _ {\mathrm{md}}$ are the square roots of the diagonal elements of $\widehat{𝑽} _ {\widetilde{\beta}}^{\ast}=n^{-1} \widehat{𝑽} _ {\beta}^{\ast}$.

**Note (addendum).** Mathematical completion: Here $\widetilde{\beta} _ {\mathrm{md}}$ denotes the efficient minimum distance estimator computed with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1}$. Well-posedness requires $\widehat{𝑽} _ {\beta} \ge 0$ and $\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \gt 0$ (which holds w.p.a. 1 under `Assumption 7.2`, `Assumption 8.3`, ${\Omega \gt 0}$, and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$). Writing $\widehat{𝑷} := 𝑰 _ {k} - \widehat{𝑽} _ {\beta}\widehat{𝑹}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})^{-1}\widehat{𝑹}^{\prime}$ gives $\widehat{𝑽} _ {\beta}^{\ast} = \widehat{𝑷}\widehat{𝑽} _ {\beta}\widehat{𝑷}^{\prime} \ge 0$, ensuring real nonnegative standard errors $\sqrt{[\widehat{𝑽} _ {\widetilde{\beta}}^{\ast}] _ {jj}}$. Since $\widetilde{\beta} _ {\mathrm{md}} \xrightarrow{p} \beta$ (`Theorem 8.10`) and $b \mapsto \frac{\partial}{\partial b}r(b)^{\prime}$ is continuous at $\beta$ (`Assumption 8.3`), `Theorem 6.6` implies $\widehat{𝑹} \xrightarrow{p} 𝑹$ and $\widehat{𝑽} _ {\beta}^{\ast} \xrightarrow{p} 𝑽 _ {\beta}^{\ast}$.

**Note.** The covariance estimator uses the unrestricted covariance estimate and evaluates the gradient of the restriction at the constrained estimate. Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 984-996; manuscript p. 216.
