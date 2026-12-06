[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.4

**Depends on:** Theorem 13.3, Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.4** In the linear model estimated by GMM with general weight matrix $𝑾$ the asymptotic variance of $\widehat{\beta} _ {\text {gmm }}$ is

$$
    𝑽=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
$$

(a) Let $𝑽 _ {0}$ be this matrix when $𝑾=\Omega^{-1}$. Show that $𝑽 _ {0}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}$.
(b) We want to show that for any $𝑾, 𝑽-𝑽 _ {0}$ is positive semi-definite (for then $𝑽 _ {0}$ is the smaller possible covariance matrix and $𝑾=\Omega^{-1}$ is the efficient weight matrix). To do this start by finding matrices $𝑨$ and $𝑩$ such that $𝑽=𝑨^{\prime} \Omega 𝑨$ and $𝑽 _ {0}=𝑩^{\prime} \Omega 𝑩$.
(c) Show that $𝑩^{\prime} \Omega 𝑨=𝑩^{\prime} \Omega 𝑩$ and therefore that $𝑩^{\prime} \Omega(𝑨-𝑩)=0$.
(d) Use the expressions $𝑽=𝑨^{\prime} \boldsymbol{\Omega} 𝑨, 𝑨=𝑩+(𝑨-𝑩)$, and $𝑩^{\prime} \boldsymbol{\Omega}(𝑨-𝑩)=0$ to show that $𝑽 \geq 𝑽 _ {0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Omega \in ℝ^{\ell \times \ell}$ is symmetric positive definite (${\Omega \gt 0}$), $𝑸 \in ℝ^{\ell \times k}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑸) = k \le \ell$ (so $𝑸^{\prime}\Omega^{-1}𝑸 \gt 0$ is invertible), and $𝑾 \in ℝ^{\ell \times \ell}$ is symmetric with $𝑸^{\prime}𝑾𝑸$ nonsingular (for example, any symmetric $𝑾 \gt 0$).

**Note.** Asks for a proof of Theorem 13.5 (and part (a) verifies the variance formula in Theorem 13.4). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1036-1045; manuscript p. 437.
