[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.5 penalized least squares criterion)

**Depends on:** Definition (29.4 vector p-norms and 0-norm)

**Statement.**
The second motivation is based on penalization. When $𝑿^{\prime} 𝑿$ is ill-conditioned its inverse is **ill-posed**. Techniques to deal with ill-posed estimators are called **regularization** and date back to Tikhonov (1943). A leading method is penalization. Consider the sum of squared errors penalized by the squared 2-norm of the coefficient vector

$$
    \mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda)=(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda \beta^{\prime} \beta=\Vert 𝒀-𝑿 \beta\Vert _ {2}^{2}+\lambda\Vert\beta\Vert _ {2}^{2} .
$$

The minimizer of $\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda)$ is a regularized least squares estimator.

**Note (addendum).** Mathematical completion: For any $𝑿 \in ℝ^{n \times p}$, $𝒀 \in ℝ^{n}$, and ${\lambda \gt 0}$, the Tikhonov objective $\beta \mapsto \mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda) = \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} + \lambda\Vert\beta\Vert _ {2}^{2}$ is $C^{\infty}$, coercive ($\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda) \ge \lambda\Vert\beta\Vert _ {2}^{2} \to \infty$ as $\Vert\beta\Vert _ {2} \to \infty$), and ${2\lambda}$-strongly convex on $ℝ^{p}$ regardless of whether $p \gt n$ or $𝑿$ is rank-deficient, ensuring existence, uniqueness, and continuous dependence on $(𝒀, 𝑿, \lambda)$ (hence Borel measurability) of its global minimizer on all of $ℝ^{p}$.

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 131-137; manuscript p. 925.

**Note (references).** (1) Tikhonov, Andrey Nikolayevich (1943): “On the stability of inverse problems,” *Doklady Akademii Nauk SSSR*, 39, 195-198.
