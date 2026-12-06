[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.4 linearized regressor and asymptotic variance matrices)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 expected squared error)

**Statement.**
Set $m _ {\theta}(x, \theta)=\frac{\partial}{\partial \theta} m(x, \theta), m _ {\theta \theta}(x, \theta)=\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} m(x, \theta)$, and $m _ {\theta i}=m _ {\theta}\left(X _ {i}, \theta _ {0}\right)$. Define $𝑸=𝔼\left[m _ {\theta i} m _ {\theta i}^{\prime}\right]$ and $\Omega=𝔼\left[m _ {\theta i} m _ {\theta i}^{\prime} \mkern0mu e _ {i}^{2}\right]$.

**Note (addendum).** Mathematical completion: For $\theta \in ℝ^{k}$ and scalar $m(x, \theta) \in ℝ$ differentiable twice on an open neighborhood $𝒩$ of $\theta _ {0}$, $m _ {\theta}(x, \theta) \in ℝ^{k}$ is a $k \times 1$ column vector, $m _ {\theta\theta}(x, \theta) \in ℝ^{k \times k}$ is a $k \times k$ Hessian matrix (symmetric when $m(x, \cdot) \in C^{2}(𝒩){}$), and $𝑸, \Omega \in ℝ^{k \times k}$ are symmetric positive semidefinite whenever $𝔼\Vert m _ {\theta i}\Vert^{2} \lt \infty$ and $𝔼[\Vert m _ {\theta i}\Vert^{2}e _ {i}^{2}] \lt \infty$. Note the criterion-scaling convention between Section 23.3 and the proof of `Theorem 23.2`: the unscaled NLLS loss $\rho _ {i}(\theta) = (Y _ {i} - m(X _ {i}, \theta))^{2}$ has score $-2m _ {\theta i}e _ {i}$, expected Hessian ${2}𝑸$ (under $𝔼[e _ {i} \mid X _ {i}] = 0$), and score variance ${4\Omega}$, whereas rescaling to $\frac{1}{2}(Y _ {i} - m(X _ {i}, \theta))^{2}$ gives score $\psi _ {i} = -m _ {\theta i}e _ {i}$, expected Hessian $𝑸$, and score variance $\Omega$; both yield the identical sandwich covariance $𝑽 = (2𝑸)^{-1}(4\Omega)(2𝑸)^{-1} = 𝑸^{-1}\Omega 𝑸^{-1}$.

**Note.** Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 171-171; manuscript p. 777.
