[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.34 covariance matrix estimators for AR(p))

**Depends on:** Definition (14.30 least squares estimator of AR(p) model)

**Statement.**
Under the assumption of correct specification covariance matrix estimation is identical to the cross-section case. The asymptotic covariance matrix estimator under homoskedasticity is

$$
    \begin{aligned}
    \widehat{𝑽}^{0} & =\widehat{\sigma}^{2} \widehat{𝑸}^{-1} \cr
    \widehat{𝑸} & =\frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}
    \end{aligned}
$$

The estimator $s^{2}$ may be used instead of $\widehat{\sigma}^{2}$.

The heteroskedasticity-robust asymptotic covariance matrix estimator is

$$
    \widehat{𝑽}=\widehat{𝑸}^{-1} \widehat{\Sigma} \widehat{𝑸}^{-1} \qquad (14.48)
$$

where

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime} \widehat{e} _ {t}^{2} .
$$

Degree-of-freedom adjustments may be made as in the cross-section case though a theoretical justification has not been developed.

Standard errors $s\left(\widehat{\alpha} _ {j}\right)$ for individual coefficient estimates can be formed by taking the scaled diagonal elements of $\widehat{𝑽}$.

**Note (addendum).** Mathematical completion: On the event $\lbrace\widehat{𝑸} \gt 0\rbrace$ (which holds w.p.a. 1 under `Theorem 14.29`), $\widehat{𝑽}^0 = \widehat{𝑸}^{-1}\widehat{\sigma}^2 \ge 0$ is symmetric positive semidefinite (strictly positive definite iff $\widehat{\sigma}^2 \gt 0$, i.e. $Y _ t$ is not an exact fit on $t = p, \dots, n$), and $\widehat{\Sigma} = \frac{1}{n}\sum _ {t=p}^n X _ t X _ t'\widehat{e} _ t^2 \ge 0$ is symmetric positive semidefinite ($c'\widehat{\Sigma}c = \frac{1}{n}\sum _ {t=p}^n (c'X _ t)^2 \widehat{e} _ t^2 \ge 0$), so $\widehat{𝑽} = \widehat{𝑸}^{-1}\widehat{\Sigma}\widehat{𝑸}^{-1} \ge 0$ is positive semidefinite (and strictly positive definite iff $\lbrace X _ t \widehat{e} _ t : p \le t \le n\rbrace$ spans $ℝ^{p+1}$). Under projection misspecification (`Theorem 14.32`) where $e _ t$ is serially correlated ($\sum _ {\ell \ne 0} 𝔼[X _ t e _ t e _ {t-\ell} X _ {t-\ell}'] \ne 𝟎$), $\widehat{\Sigma} \xrightarrow{p} 𝔼[X _ t X _ t' e _ t^2] \ne \Omega$, so BOTH $\widehat{𝑽}^0$ and $\widehat{𝑽}$ are inconsistent for $𝑽 = 𝑸^{-1}\Omega 𝑸^{-1}$, necessitating a HAC estimator (`Definition (14.35 HAC and Newey-West covariance matrix estimators)`).

**Note.** Section 14.34 Covariance Matrix Estimation. Source passage: Ch_14/Ch_14.md, lines 1491-1516; manuscript p. 483.
