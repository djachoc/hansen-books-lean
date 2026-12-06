[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.2 normal likelihood derivatives)

**Depends on:** Definition (12.2 gradient), Definition (12.2 Hessian)

**Statement.**
Take, for example, the normal negative log-likelihood

$$
    f\left(\mu, \sigma^{2}\right)=\frac{n}{2} \log (2 \pi)+\frac{n}{2} \log \sigma^{2}+\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}}{2 \sigma^{2}} .
$$

We can calculate that the gradient is

$$
    g\left(\mu, \sigma^{2}\right)=\binom{\frac{\partial}{\partial \mu} f\left(\mu, \sigma^{2}\right)}{\frac{\partial}{\partial \sigma^{2}} f\left(\mu, \sigma^{2}\right)}=\binom{-\frac{1}{\sigma^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)}{\frac{n}{2 \sigma^{2}}-\frac{1}{2 \sigma^{4}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}}
$$

and the Hessian is

$$
    \begin{aligned}
    𝑯\left(\mu, \sigma^{2}\right) & =\left(\begin{array}{cc}
    \frac{\partial^{2}}{\partial \mu^{2}} f\left(\mu, \sigma^{2}\right) & \frac{\partial^{2}}{\partial \mu \partial \sigma^{2}} f\left(\mu, \sigma^{2}\right) \cr
    \frac{\partial^{2}}{\partial \sigma^{2} \partial \mu} f\left(\mu, \sigma^{2}\right) & \frac{\partial}{\partial\left(\sigma^{2}\right)^{2}} f\left(\mu, \sigma^{2}\right)
    \end{array}\right) \cr
    & =\left(\begin{array}{cc}
    {\frac{n}{\sigma^{2}}}^{2} & \frac{1}{\sigma 4} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right) \cr
    \frac{1}{\sigma^{4}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right) & -\frac{n}{2 \sigma^{4}}+\frac{1}{\sigma^{6}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}
    \end{array}\right) .
    \end{aligned}
$$

These can be directly calculated.

**Note (printed slip).** The lower-right operator prints a single ∂ in the numerator where the Hessian requires ∂².

**Note (printed slip).** The upper-left entry squares the entire fraction n/σ², although differentiating the printed gradient gives n/σ².

**Note (printed slip).** The upper-right denominator prints σ followed by a baseline 4 where the symmetric entry uses σ to the fourth power.

**Note (addendum).** Mathematical completion: The normal negative log-likelihood $f(\mu, \sigma^{2})$ (cf. `Definition (3.12 normal distribution)` and `Procedure (10.6 maximum likelihood estimation)`) is defined and $C^{\infty}$ on the open half-plane $\Theta = ℝ \times (0, \infty)$ ($\sigma^{2} \gt 0$). Even after correcting the three printed slips in $𝑯(\mu, \sigma^{2})$, $f(\mu, \sigma^{2})$ is not globally convex on $\Theta$: whenever $\sigma^{2} \gt \frac{2}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2}$, the $(2, 2)$ entry $H _ {22}(\mu, \sigma^{2}) = -\frac{n}{2\sigma^{4}} + \frac{1}{\sigma^{6}}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2}$ is strictly negative, so $𝑯(\mu, \sigma^{2})$ is indefinite. However, provided the sample is not constant ($\widehat{\sigma}^{2} := \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \gt 0$), $g(\mu, \sigma^{2}) = 0$ has the unique stationary point $(\widehat{\mu}, \widehat{\sigma}^{2}) = (\bar{X} _ {n}, \widehat{\sigma}^{2}) \in \Theta$, at which the corrected Hessian $𝑯(\widehat{\mu}, \widehat{\sigma}^{2}) = \mathop{\mathrm{diag}}\nolimits(n/\widehat{\sigma}^{2},\thinspace n/(2\widehat{\sigma}^{4})) \gt 0$ is symmetric positive definite (Magnus and Neudecker (2019, Theorem 7.4)), and profiling over $\mu$ and $\sigma^{2}$ (`Result (12.8 principle of nested minimization)`) — or reparameterizing into natural exponential-family parameters $(\eta _ {1}, \eta _ {2}) = (\mu/\sigma^{2}, -1/(2\sigma^{2})) \in ℝ \times (-\infty, 0)$, under which the negative log-likelihood is globally strictly convex — confirms that $(\widehat{\mu}, \widehat{\sigma}^{2})$ is the unique global minimizer on $\Theta$.

**Note.** The observations are X₁ through Xₙ. Section 3.12 introduces the normal model with mean μ and variance σ². Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 42-69; manuscript p. 250.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
