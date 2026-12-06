[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.6 one-step GMM estimator)

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function)

**Statement.**
While the estimator depends on $𝑾$ the dependence is only up to scale. This is because if $𝑾$ is replaced by $c 𝑾$ for some $c\gt0, \widehat{\beta} _ {\text {gmm }}$ does not change. When $𝑾$ is fixed by the user we call $\widehat{\beta} _ {\text {gmm }}$ a **one-step GMM** estimator.

**Note (addendum).** Mathematical completion: Positive scale invariance $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in B}(cJ(\beta)) = \mathop{\mathrm{argmin}}\nolimits _ {\beta \in B}J(\beta)$ for $c \gt 0$ holds in both linear and nonlinear GMM because $u \mapsto cu$ is strictly increasing on $[0, \infty)$ (in the unconstrained linear formula (13.6), any nonzero scalar $c \ne 0$ cancels algebraically via $(c𝑴)^{-1}(c𝒃) = 𝑴^{-1}𝒃$, whereas $c \lt 0$ flips $J(\beta)$ from convex minimization to concave maximization). In econometrics, "one-step GMM" also encompasses predetermined data-dependent weight matrices that do not require an initial estimate of $\beta$, such as $\widehat{𝑾} = (𝒁^{\prime}𝒁)^{-1}$ for 2SLS in `Theorem 13.2`.

**Note.** In the linear IV model, the one-step GMM estimator with fixed weight matrix $𝑾$ is computed from (13.6) in Theorem 13.1. Section 13.6 GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 171-171; manuscript p. 418.
