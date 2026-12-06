[Econometrics: records](../README.md) / [`ch22`](README.md)

### Definition (22.6 score covariance matrix)

**Depends on:** Definition (22.6 score functions)

**Statement.**
Applying a CLT this sum converges in distribution to $\mathrm{N}(0, \Omega)$ where $\Omega=𝔼\left[\psi _ {i} \psi _ {i}^{\prime}\right]$.

**Referenced equations:**

$$
    \sqrt{n} \bar{\psi} _ {n}\left(\theta _ {0}\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} \psi _ {i} . \qquad (22.2)
$$

$$
    0=\psi\left(\theta _ {0}\right)=𝔼\left[\psi\left(Y, X, \theta _ {0}\right)\right] . \qquad (22.3)
$$

**Note (addendum).** Mathematical completion: Requires i.i.d. observations $(Y _ {i}, X _ {i})$, interiority $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ so the unconstrained population first-order condition $\psi(\theta _ {0}) = \frac{\partial}{\partial\theta}S(\theta _ {0}) = 0$ holds at the minimizer $\theta _ {0}$, the dominated-differentiation identity $\psi(\theta _ {0}) = 𝔼[\psi _ {i}]$ so $𝔼[\psi _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[\psi _ {i}] = 𝔼[\psi _ {i}\psi _ {i}^{\prime}] = \Omega$ ($k \times k$ symmetric positive semidefinite), and finite second score moment $𝔼\Vert\psi _ {i}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Omega) \lt \infty$ so `Theorem 6.3` yields $n^{-1/2}\sum _ {i=1}^{n}\psi _ {i} \xrightarrow{d} \mathrm{N}(0, \Omega)$ (allowing singular ${\Omega \ge 0}$ via `Result (6.4 singular covariance in the CLT)`).

**Note.** Section 22.6 Asymptotic Distribution. Source passage: Ch_22/Ch_22.md, lines 190-190; manuscript p. 766.
