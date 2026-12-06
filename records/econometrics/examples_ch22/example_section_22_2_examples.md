[Econometrics: records](../README.md) / [`examples_ch22`](README.md)

### Example (Section 22.2 Examples)

**Depends on:** Definition (22.1 m-estimator and criterion function)

**Statement.**
There are many m-estimators in common econometric usage. Some examples include the following.

1. Ordinary Least Squares: $\rho _ {i}(\theta)=\left(Y _ {i}-X _ {i}^{\prime} \theta\right)^{2}$.
2. Nonlinear Least Squares: $\rho _ {i}(\theta)=\left(Y _ {i}-m\left(X _ {i}, \theta\right)\right)^{2}$ (Chapter 23).
3. Least Absolute Deviations: $\rho _ {i}(\theta)=\left\vert Y _ {i}-X _ {i}^{\prime} \theta\right\vert$ (Chapter 24).
4. Quantile Regression: $\rho _ {i}(\theta)=\left(Y _ {i}-X _ {i}^{\prime} \theta\right)\left(\tau-\mathbb{1}\left\lbrace\left(Y _ {i}-X _ {i}^{\prime} \theta\right)\lt0\right\rbrace\right)$ (Chapter 24).
5. Maximum Likelihood: $\rho _ {i}(\theta)=-\log f\left(Y _ {i} \mid X _ {i}, \theta\right)$.

The final category - Maximum Likelihood Estimation - includes many estimators as special cases. This includes many standard estimators of limited-dependent-variable models (Chapters 25-27). To illustrate, the **probit model** for a binary dependent variable is

$$
    ℙ[Y=1 \mid X]=\Phi\left(X^{\prime} \theta\right)
$$

where $\Phi(u)$ is the normal cumulative distribution function. We will study probit estimation in detail in Chapter 25. The negative log-density function is

$$
    \rho _ {i}(\theta)=-Y _ {i} \log \left(\Phi\left(X _ {i}^{\prime} \theta\right)\right)-\left(1-Y _ {i}\right) \log \left(1-\Phi\left(X _ {i}^{\prime} \theta\right)\right) .
$$

Not all nonlinear estimators are m-estimators. Examples include method of moments, GMM, and minimum distance.

**Note (addendum).** Mathematical completion: In the binary probit criterion $\rho _ {i}(\theta) = -Y _ {i}\log\Phi(X _ {i}^{\prime}\theta) - (1 - Y _ {i})\log(1 - \Phi(X _ {i}^{\prime}\theta))$, finiteness on $ℝ^{k}$ relies on $Y _ {i} \in \lbrace0, 1\rbrace$ and $0 \lt \Phi(u) \lt 1$ for all $u \in ℝ$; moreover, because $\frac{d^{2}}{du^{2}}\log\Phi(u) = -\frac{\phi(u)}{\Phi(u)}\bigl(u + \frac{\phi(u)}{\Phi(u)}\bigr) \lt 0$ for all $u \in ℝ$ (by the Mills-ratio bound $\phi(u) + u\Phi(u) \gt 0$) and $1 - \Phi(u) = \Phi(-u)$, $\theta \mapsto \rho _ {i}(\theta)$ is globally convex on $ℝ^{k}$ for every realisation and $S(\theta)$ is strictly convex whenever $𝔼[XX^{\prime}] \gt 0$. By contrast, overidentified GMM minimizes $(\frac{1}{n}\sum _ {i=1}^{n}g _ {i}(\theta))^{\prime}\widehat{𝑾}(\frac{1}{n}\sum _ {i=1}^{n}g _ {i}(\theta))$, a quadratic form in sample averages rather than a single sample average $n^{-1}\sum _ {i=1}^{n}\rho(Y _ {i}, X _ {i}, \theta)$.

**Note.** Surveys five leading m-estimators (OLS, nonlinear least squares, least absolute deviations, quantile regression, and maximum likelihood) and writes out the binary probit model and its negative log-density criterion, whose full treatment is given in Chapter 25. Section 22.2 Examples. Source passage: Ch_22/Ch_22.md, lines 26-46; manuscript p. 761-762.
