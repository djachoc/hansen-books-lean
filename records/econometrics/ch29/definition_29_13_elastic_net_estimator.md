[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.13 Elastic Net estimator)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Definition (29.5 ridge regression estimator), Definition (29.8 Lasso estimator)

**Statement.**
The difference between Lasso and ridge regression is that the Lasso uses the 1-norm penalty while ridge uses the 2-norm penalty. Since both procedures have advantages it seems reasonable that further improvements may be obtained by a compromise. Taking a weighted average of the penalties we obtain the **Elastic Net** criterion

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta, \lambda, \alpha)=(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda\left(\alpha\Vert\beta\Vert _ {2}^{2}+(1-\alpha)\Vert\beta\Vert _ {1}\right)
$$

with weight ${0 \leq \alpha \leq 1}$. This includes Lasso $(\alpha=0)$ and ridge regression $(\alpha=1)$ as special cases. For small but positive $\alpha$ the constraint sets are similar to "rounded" versions of the Lasso constraint sets.

Typically the parameters $(\alpha, \lambda)$ are selected by joint minimization of the K-fold cross-validation criterion. Since the elastic net penalty is linear-quadratic the solution is computationally similar to Lasso.

**Note (addendum).** Mathematical completion: For every ${\lambda \gt 0}$ and $\alpha \in (0, 1]$, the Elastic Net objective $\beta \mapsto \mathop{\mathrm{SSE}}\nolimits(\beta, \lambda, \alpha) = \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} + \lambda\alpha\Vert\beta\Vert _ {2}^{2} + \lambda(1 - \alpha)\Vert\beta\Vert _ {1}$ is ${2\lambda\alpha}$-strongly convex and coercive on $ℝ^{p}$ ($\mathop{\mathrm{SSE}}\nolimits(\beta _ {1}) + \mathop{\mathrm{SSE}}\nolimits(\beta _ {2}) - 2\mathop{\mathrm{SSE}}\nolimits((\beta _ {1} + \beta _ {2})/2) \ge \frac{1}{2}\lambda\alpha\Vert\beta _ {1} - \beta _ {2}\Vert _ {2}^{2}$), so—unlike pure Lasso ($\alpha = 0$)—it possesses a *unique* global minimizer $\widehat{\beta} _ {\mathrm{EN}}$ for every $(𝒀, 𝑿) \in ℝ^{n} \times ℝ^{n \times p}$ even when $p \gt n$ and columns of $𝑿$ are collinear, and can select more than $n$ active regressors by reformulating as a Lasso on the $(n + p) \times p$ augmented design $(𝑿^{\prime}, \sqrt{\lambda\alpha}\thinspace 𝑰 _ {p})^{\prime}$ (`Exercise 29.4`). Moreover, it enjoys the *grouping effect* (Zou and Hastie (2005, Theorem 1)): if $\Vert 𝑿 _ {j}\Vert _ {2} = \Vert 𝑿 _ {\ell}\Vert _ {2} = 1$ with sample correlation $\rho _ {j\ell} = 𝑿 _ {j}^{\prime}𝑿 _ {\ell}$, then whenever $\mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {\mathrm{EN},j}) = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {\mathrm{EN},\ell})$ (and unconditionally at $\rho _ {j\ell} = 1$), $\vert\widehat{\beta} _ {\mathrm{EN},j} - \widehat{\beta} _ {\mathrm{EN},\ell}\vert \le \frac{\Vert 𝒀\Vert _ {2}}{\lambda\alpha}\sqrt{2(1 - \rho _ {j\ell})}$, forcing identical coefficients $\widehat{\beta} _ {\mathrm{EN},j} = \widehat{\beta} _ {\mathrm{EN},\ell}$ for duplicate columns.

**Note.** Section 29.13 Elastic Net. Source passage: Ch_29/Ch_29.md, lines 527-535; manuscript p. 938.

**Note (references).** (1) Zou, Hui and Trevor Hastie (2005): “Regularization and variable selection via the elastic net,” *Journal of the Royal Statistical Society, Series B*, 67, 301-320. · [DOI 10.1111/j.1467-9868.2005.00503.x](https://doi.org/10.1111/j.1467-9868.2005.00503.x)
