[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.4 best linear quantile predictor)

**Depends on:** Definition (24.4 linear quantile regression model), Definition (24.4 check function)

**Statement.**
As for mean and median regression we should think of the linear model $X^{\prime} \beta$ as an approximation. In general we therefore define the coefficient $\beta$ as the **best linear quantile predictor**

$$
    \beta _ {\tau} \stackrel{\text { def }}{=} \underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} b\right)\right] . \qquad (24.16)
$$

This equals the true conditional quantile coefficient when true function is linear. The first order condition for minimization implies that

$$
    𝔼\left[X \psi _ {\tau}(e)\right]=0 .
$$

**Note (addendum).** Mathematical completion: For $\tau \in (0, 1)$, $M(b; \tau) := 𝔼[\rho _ {\tau}(Y - X^{\prime}b)]$ is finite for all $b \in ℝ^{k}$ under $𝔼\vert Y\vert \lt \infty$ and $𝔼\Vert X\Vert \lt \infty$, and attains its global minimum on $ℝ^{k}$ whenever $X$ is non-collinear ($\inf _ {\Vert u\Vert=1}𝔼\vert X^{\prime}u\vert =: c _ {0} \gt 0$), since $\rho _ {\tau}(v) \ge \min(\tau, 1 - \tau)\vert v\vert$ implies $M(b; \tau) \ge \min(\tau, 1 - \tau)c _ {0}\Vert b\Vert - 𝔼\vert Y\vert \to +\infty$ as $\Vert b\Vert \to \infty$ (uniqueness holds when $𝑸 _ {\tau} \gt 0$ as in `Theorem 24.3`). The exact first-order condition $𝔼[X\psi _ {\tau}(e)] = 0$ additionally requires $ℙ[Y = X^{\prime}\beta _ {\tau}] = 0$ (no mass on the kink hyperplane $e = 0$); if $ℙ[e = 0] \gt 0$, only $0 \in \lbrace-𝔼[X(\tau - \mathbb{1}\lbrace e \lt 0\rbrace - W\mathbb{1}\lbrace e = 0\rbrace)] : W \in [0, 1] \text{ measurable}\rbrace$ holds (for $X \equiv 1$ and $Y \equiv 0$, $\beta _ {\tau} = 0$ and $e \equiv 0$, yet $𝔼[X\psi _ {\tau}(e)] = \tau \ne 0$). Under smooth conditional densities, Angrist, Chernozhukov, and Fernández-Val (2006, Theorem 1) show $\beta _ {\tau}$ minimizes a conditional-density-weighted $L^{2}$ specification error $𝔼[w _ {\tau}(X, \beta _ {\tau})(q _ {\tau}(X) - X^{\prime}\beta _ {\tau})^{2}]$.

**Note.** Here $e = Y - X'\beta _ {\tau}$ denotes the error relative to the best linear quantile predictor. Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 248-258; manuscript p. 796.

**Note (references).** (1) Angrist, Joshua, Victor Chernozhukov, and Iván Fernández-Val (2006): “Quantile regression under misspecification, with an application to the U.S. wage structure,” *Econometrica*, 74, 539-563. · [DOI 10.1111/j.1468-0262.2006.00671.x](https://doi.org/10.1111/j.1468-0262.2006.00671.x)
