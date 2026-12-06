[Econometrics: records](../README.md) / [`ch22`](README.md)

### Definition (22.8 sandwich covariance matrix estimator)

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix)

**Statement.**
The standard estimator for $𝑽$ takes the sandwich form. We estimate $\Omega$ by

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{\psi} _ {i} \widehat{\psi} _ {i}^{\prime}
$$

where $\widehat{\psi} _ {i}=\frac{\partial}{\partial \theta} \rho _ {i}(\widehat{\theta})$. When $\rho _ {i}(\theta)$ is twice differentiable an estimator of $𝑸$ is

$$
    \widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \rho _ {i}(\widehat{\theta}) .
$$

When $\rho _ {i}(\theta)$ is not second differentiable then estimators of $𝑸$ are constructed on a case-by-case basis.

Given $\widehat{\Omega}$ and $\widehat{𝑸}$ an estimator for $𝑽$ is

$$
    \widehat{𝑽}=\widehat{𝑸}^{-1} \widehat{\Omega} \widehat{𝑸}^{-1} . \qquad (22.5)
$$

It is possible to adjust $\widehat{𝑽}$ by multiplying by a degree-of-freedom scaling such as $n /(n-k)$ where $k=$ $\mathop{\mathrm{dim}}\nolimits(\theta)$. There is no formal guidance.

Standard errors for the parameter estimates are formed by taking the square roots of the diagonal elements of $n^{-1} \widehat{𝑽}$.

**Note (addendum).** Mathematical completion: Algebraic well-posedness of (22.5) requires $\widehat{𝑸}$ to be nonsingular (which holds w.p.a. 1 whenever $\widehat{𝑸} \xrightarrow{p} 𝑸 \gt 0$); since $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}\widehat{\psi} _ {i}\widehat{\psi} _ {i}^{\prime} \ge 0$ is an average of outer products and $\widehat{𝑸}$ is symmetric when $\rho _ {i} \in C^{2}$, $\widehat{𝑽} = \widehat{𝑸}^{-1}\widehat{\Omega}\widehat{𝑸}^{-1} \ge 0$ guarantees real nonnegative standard errors $(n^{-1}\widehat{𝑽} _ {jj})^{1/2}$ whenever $\det(\widehat{𝑸}) \ne 0$. Under i.i.d. sampling and $\widehat{\theta} \xrightarrow{p} \theta _ {0}$, if on a compact ball $\overline{B}(\theta _ {0}, r _ {0}) \subset 𝒩$ both $\theta \mapsto \psi(Y, X, \theta)$ and $\theta \mapsto \nabla _ {\theta}^{2}\rho(Y, X, \theta)$ are a.s. continuous with $𝔼[\sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\Vert\psi(Y, X, \theta)\Vert^{2}] \lt \infty$ and $𝔼[\sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\Vert\nabla _ {\theta}^{2}\rho(Y, X, \theta)\Vert] \lt \infty$, `Theorem 22.2` (ULLN) and continuous evaluation at $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ give $\widehat{\Omega} \xrightarrow{p} \Omega$ and $\widehat{𝑸} \xrightarrow{p} 𝑸$, so `Theorem 6.6` yields $\widehat{𝑽} \xrightarrow{p} 𝑽$ (and multiplying by $n/(n - k)$ for $n \gt k$ preserves consistency since $n/(n - k) \to 1$).

**Note.** For maximum likelihood estimators, the conventional choice $\widehat{𝑽} = \widehat{𝑸}^{-1}$ is not robust to misspecification; the text recommends the sandwich estimator (22.5) (for example via the `,r` option in Stata). Section 22.8 Covariance Matrix Estimation. Source passage: Ch_22/Ch_22.md, lines 259-279, 295-295; manuscript p. 768.
