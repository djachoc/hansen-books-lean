[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.9 log variance and logit)

**Depends on:** none

**Statement.**
A possible alternative to constrained minimization is reparameterization. For example, if $\sigma^{2}\gt0$ we can reparameterize as $\theta=\log \sigma^{2}$. If $p \in[0,1]$ we can reparameterize as $\theta=\log (p /(1-p))$. This is generally not recommended. The reason is that the transformed criterion may be highly non-convex and more difficult to optimize. It is generally better to use as convex a criterion as possible and impose constraints using the interior point algorithm using standard constrained optimization software.

**Note (printed slip).** The passage writes p ∈ [0, 1] before applying the logit reparameterization θ = log(p/(1 − p)), which is defined and finite only on the open interval 0 < p < 1.

**Note (addendum).** Mathematical completion: Under a $C^{2}$ diffeomorphism $x = \psi(\theta)$ from $ℝ$ onto an open constraint interval (here $\sigma^{2} = e^{\theta} \in (0, \infty)$ or $p = (1 + e^{-\theta})^{-1} \in (0, 1){}$), $\tilde{f}(\theta) := f(\psi(\theta))$ preserves interior global and local minimizers, whereas boundary minimizers (such as $p = 0$ or $p = 1$ in Binomial likelihoods with ${0}$ or $n$ successes) are sent to $\theta = \pm\infty$ where $\inf _ {\theta \in ℝ}\tilde{f}(\theta)$ is unattained. For second-order geometry, the Hessian chain rule $(\tilde{f})^{\prime\prime}(\theta) = f^{\prime\prime}(\psi(\theta))(\psi^{\prime}(\theta))^{2} + f^{\prime}(\psi(\theta))\psi^{\prime\prime}(\theta)$ (Magnus and Neudecker (2019, Theorem 6.8)) preserves strict positive curvature at stationary points ($f^{\prime}(\psi(\theta _ {0})) = 0$), but away from $\theta _ {0}$ the nonlinear curvature term $f^{\prime}(\psi(\theta))\psi^{\prime\prime}(\theta)$ can destroy convexity and flatten gradients in the tails — for instance, convex $f(\sigma^{2}) = (\sigma^{2} - 1)^{2}$ becomes $\tilde{f}(\theta) = (e^{\theta} - 1)^{2}$, which is strictly concave for all $\theta \lt -\log 2$ (note, however, that for a Binomial negative log-likelihood $-k\log p - (n - k)\log(1 - p)$ with $0 \lt k \lt n$, the canonical exponential-family logit parameter $\theta = \log(p/(1 - p))$ actually yields the globally strictly convex criterion $-k\theta + n\log(1 + e^{\theta}){}$).

**Note.** Section 12.9 Tips and Tricks. Source passage: Ch_12/Ch_12.md, lines 774-774; manuscript p. 269.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
