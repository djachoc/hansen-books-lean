[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.3 linear probability model)

**Depends on:** Definition (25.2 response probability), Definition (25.2 marginal effect)

**Statement.**
**Linear Probability Model**: $P(x)=x^{\prime} \beta$ where $\beta$ is a coefficient vector. In this model the response probability is a linear function of the regressors. The linear probability model has the advantage that it
is simple to interpret. The coefficients $\beta$ equal the marginal effects (when $X$ does not include nonlinear transformations). Since the response probability equals the conditional mean this model equals the linear regression model. Linearity means that estimation is simple as least squares can be used to estimate the coefficients. In more complicated settings (e.g. panel data with fixed effects or endogenous variables with instruments) standard estimators can be employed.

A disadvantage of the linear probability model is that it does not respect the [0,1] boundary. Fitted and predicted values from estimated linear probability models frequently violate these boundaries producing nonsense results.

**Note (addendum).** Mathematical completion: Because $P(X) = ℙ[Y = 1 \mid X] \in [0, 1]$ must hold $ℙ _ {X}$-a.s., the linear probability model $P(x) = x^{\prime}\beta$ is distributionally coherent as a true conditional probability law only if the support of $X$ satisfies $ℙ[0 \le X^{\prime}\beta \le 1] = 1$; in particular, if the slope subvector $\beta _ {-1} \ne 0$ and $X _ {-1}^{\prime}\beta _ {-1}$ has unbounded support (for example, any nondegenerate normal regressor), then $ℙ[X^{\prime}\beta \notin [0, 1]] \gt 0$ so exact global linearity is mathematically impossible. Under misspecification with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼[XX^{\prime}] \gt 0$, least squares estimates the best linear predictor $\beta _ {\mathrm{LP}} = (𝔼[XX^{\prime}])^{-1}𝔼[XY] = (𝔼[XX^{\prime}])^{-1}𝔼[XP(X)]$ (`Theorem 2.9`), and because $𝔼[(Y - X^{\prime}\beta _ {\mathrm{LP}})^{2} \mid X] = P(X)(1 - P(X)) + (P(X) - X^{\prime}\beta _ {\mathrm{LP}})^{2}$ varies with $X$, Eicker–Huber–White heteroskedasticity-robust standard errors (`Theorem 7.3`) are required for valid asymptotic inference.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 69-72; manuscript p. 812-813.
