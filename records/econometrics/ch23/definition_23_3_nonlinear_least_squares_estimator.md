[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.3 nonlinear least squares estimator)

**Depends on:** Definition (23.2 expected squared error)

**Statement.**
The analog estimator of the expected squared error $S(\theta)$ is the sample average of squared errors

$$
    S _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-m\left(X _ {i}, \theta\right)\right)^{2} .
$$

Since $\theta _ {0}$ minimizes $S(\theta)$ its analog estimator minimizes $S _ {n}(\theta)$

$$
    \widehat{\theta} _ {\text {nlls }}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} S _ {n}(\theta) .
$$

This is called the **Nonlinear Least Squares (NLLS)** estimator. It includes OLS as the special case when $m\left(X _ {i}, \theta\right)$ is linear in $\theta$. It is an m-estimator with $\rho _ {i}(\theta)=\left(Y _ {i}-m\left(X _ {i}, \theta\right)\right)^{2}$.

As $S _ {n}(\theta)$ is a nonlinear function of $\theta$ in general there is no explicit algebraic expression for the solution $\widehat{\theta} _ {\text {nlls }}$. Instead it is found by numerical minimization. Chapter 12 of *Probability and Statistics for Economists* provides an overview. The NLLS residuals are $\widehat{e} _ {i}=Y _ {i}-m\left(X _ {i}, \widehat{\theta} _ {\text {nlls }}\right)$.

**Note (addendum).** Mathematical completion: When $\Theta \subset ℝ^{k}$ is nonempty compact and $(x, \theta) \mapsto m(x, \theta)$ is Borel measurable in $x$ and continuous in $\theta$ on $\Theta$ a.s., $\theta \mapsto S _ {n}(\theta)$ is continuous on $\Theta$ and the Measurable Maximum Theorem (Jennrich (1969, Lemma 2)) guarantees a Borel-measurable selector $\widehat{\theta} _ {\text{nlls}} \in \mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta} S _ {n}(\theta)$ (whereas on non-compact $\Theta = ℝ$, $\mathop{\mathrm{argmin}}\nolimits$ can be empty, e.g. $Y _ {i} \equiv 0$ and $m(x, \theta) = e^{\theta} \gt 0$, where $\inf _ {\theta \in ℝ} S _ {n}(\theta) = 0$ is never attained). For twice-differentiable $m(X _ {i}, \theta)$ with $e _ {i}(\theta) := Y _ {i} - m(X _ {i}, \theta)$, $\frac{1}{2}S _ {n}(\theta)$ has gradient $g _ {n}(\theta) = -n^{-1}\sum _ {i=1}^{n}m _ {\theta}(X _ {i}, \theta)e _ {i}(\theta)$ and exact Newton Hessian $𝑯 _ {n}(\theta) = \widehat{𝑸} _ {n}(\theta) - n^{-1}\sum _ {i=1}^{n}m _ {\theta\theta}(X _ {i}, \theta)e _ {i}(\theta)$, where $\widehat{𝑸} _ {n}(\theta) := n^{-1}\sum _ {i=1}^{n}m _ {\theta}(X _ {i}, \theta)m _ {\theta}(X _ {i}, \theta)^{\prime} \ge 0$. Because the residual-curvature term $-n^{-1}\sum _ {i=1}^{n}m _ {\theta\theta}(X _ {i}, \theta)e _ {i}(\theta)$ can render $𝑯 _ {n}(\theta)$ indefinite away from $\theta _ {0}$ (`hansen_2022_probabilitystatistics :: Procedure (12.6 multivariate Newton minimization)`), the **Gauss–Newton** algorithm omits it—matching its zero population limit under $𝔼[e \mid X] = 0$—and iterates $\theta^{(s+1)} = \theta^{(s)} + \alpha _ {s}[\widehat{𝑸} _ {n}(\theta^{(s)})]^{-1}\bigl(n^{-1}\sum _ {i=1}^{n}m _ {\theta}(X _ {i}, \theta^{(s)})e _ {i}(\theta^{(s)})\bigr)$ (or Levenberg–Marquardt damping $[\widehat{𝑸} _ {n}(\theta^{(s)}) + \lambda _ {s}𝑰 _ {k}]^{-1}$ with $\lambda _ {s} \gt 0$), which guarantees a strict descent direction $g _ {n}(\theta^{(s)})^{\prime}d^{(s)} \lt 0$ whenever $g _ {n}(\theta^{(s)}) \ne 0$ and $[m _ {\theta}(X _ {1}, \theta^{(s)}), \dots, m _ {\theta}(X _ {n}, \theta^{(s)})]$ has full row rank $k$.

**Note.** Section 23.3 Estimation. Source passage: Ch_23/Ch_23.md, lines 98-112; manuscript p. 774.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)
