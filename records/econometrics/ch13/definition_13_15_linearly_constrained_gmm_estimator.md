[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.15 linearly constrained GMM estimator)

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function)

**Statement.**
It is often desirable to impose restrictions on the coefficients. In this section we consider estimation subject to the linear constraints $𝑹^{\prime} \beta=𝒄$. In the following section we consider nonlinear constraints.

The constrained GMM estimator minimizes the GMM criterion subject to the constraint. It is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
$$

This is the parameter vector which makes the estimating equations as close to zero as possible with respect to the weighted quadratic distance while imposing the restriction on the parameters.

**Note (addendum).** Mathematical completion: For $𝑹 \in ℝ^{k \times q}$ and $𝒄 \in ℝ^{q}$, the affine constraint set $B _ {𝑹, 𝒄} := \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$ is nonempty if and only if $𝒄 \in \mathop{\mathrm{col}}\nolimits(𝑹^{\prime})$ (guaranteed whenever $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, in which case $\dim B _ {𝑹, 𝒄} = k - q$; if $q = k$, $B _ {𝑹, 𝒄} = \lbrace(𝑹^{\prime})^{-1}𝒄\rbrace$ is a singleton). In the linear IV model with symmetric $𝑾 \gt 0$, a unique constrained minimizer $\widehat{\beta} _ {\mathrm{cgmm}}$ exists whenever $\ker(𝑹^{\prime}) \cap \ker(𝒁^{\prime}𝑿) = \lbrace0\rbrace$ (requiring only $\ell \ge k - q$), whereas writing $\widehat{\beta} _ {\mathrm{cgmm}}$ as an oblique projection of the unconstrained estimator $\widehat{\beta} _ {\mathrm{gmm}}$ in (13.16) additionally requires $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$.

**Note.** Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 393-401; manuscript p. 424.
