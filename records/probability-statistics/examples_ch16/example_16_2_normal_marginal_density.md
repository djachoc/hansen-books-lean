[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.2 normal marginal density)

**Depends on:** Definition (16.2 marginal density), Theorem 5.17

**Statement.**
As an example, suppose a model is $X \sim \mathrm{\nobreakspace N}(\theta, 1)$ with prior $\theta \sim \mathrm{N}(0,1)$. From Theorem 5.17 we can calculate that the joint distribution of $(X, \theta)$ is bivariate normal with mean vector $(0,0)^{\prime}$ and covariance matrix

$$
    \left[\begin{array}{ll}2 & 1 \cr 1 & 1\end{array}\right] .
$$

The marginal density of $X$ is $X \sim \mathrm{\nobreakspace N}(0,2)$.

**Note (addendum).** Mathematical completion: Here $X \sim \mathrm{N}(\theta, 1)$ denotes the conditional distribution $X \mid \theta \sim \mathrm{N}(\theta, 1)$. Applying `Theorem 5.17` with $(Y, X _ {\mathrm{Thm\thinspace5.17}}) = (X, \theta)$, prior mean $\mu = 0$, prior variance $\Sigma _ {XX} = 1$, and conditional variance $\Sigma _ {YY} = 1$ gives joint mean $(0, 0)^{\prime}$ and joint covariance

$$
    \begin{bmatrix} \Sigma _ {YY} + \Sigma _ {XX} & \Sigma _ {XX} \cr \Sigma _ {XX} & \Sigma _ {XX} \end{bmatrix} = \begin{bmatrix} 2 & 1 \cr 1 & 1 \end{bmatrix} \gt 0 ,
$$

whose first coordinate has marginal distribution $X \sim \mathrm{N}(0, 2)$; equivalently, completing the square $(x - \theta)^{2} + \theta^{2} = 2(\theta - x/2)^{2} + x^{2}/2$ in `Definition (16.2 marginal density)` yields $m(x) = \int _ {-\infty}^{\infty} \frac{1}{2\pi}e^{-(\theta - x/2)^{2}}e^{-x^{2}/4}\thinspace d\theta = \frac{1}{\sqrt{4\pi}}e^{-x^{2}/4}$ via `Theorem A.27`.

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 40-40; manuscript p. 317.
