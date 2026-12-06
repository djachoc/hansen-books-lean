[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.15 asymptotic standard errors)

**Depends on:** Definition (10.15 expected Hessian estimator), Definition (10.15 sample Hessian estimator), Definition (10.15 outer product estimator)

**Statement.**
Asymptotic standard errors are constructed by taking the squares roots of the diagonal elements of $n^{-1} \widehat{𝑽}$. When $\theta$ is scalar this is $s(\widehat{\theta})=\sqrt{n^{-1} \widehat{V}}$.

**Note (addendum).** Mathematical completion: Real-valued standard errors $\sqrt{n^{-1}[\widehat{𝑽}] _ {jj}}$ ($j = 1, \dots, m$) require $n \ge 1$ and $[\widehat{𝑽}] _ {jj} \ge 0$, which holds whenever $\widehat{𝑽}$ is positive semidefinite (automatic for $\widehat{𝑽} _ {2} = \widehat{ℐ} _ {\theta}^{-1}$ whenever $\widehat{ℐ} _ {\theta}$ is invertible, and holding w.p.a. ${1}$ for $\widehat{𝑽} _ {0}$ and $\widehat{𝑽} _ {1}$ since $ℋ _ {\theta}^{-1} \gt 0$).

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 937-937; manuscript p. 213.
