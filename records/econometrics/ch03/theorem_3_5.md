[Econometrics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.5

**Depends on:** Definition (3.16 partitioned regression model), Theorem 3.4, Result (3.12 residuals as transformed errors), Result (3.12 annihilator properties and trace)

**Regime.** Deterministic partitioned regression with the least squares inverses used in Theorem 3.4.

**Delivers.** The regression of residualized outcomes on residualized regressors gives the second coefficient block and the full regression residuals.

**Statement.**
**Theorem 3.5 Frisch-Waugh-Lovell (FWL)**

In the model (3.31), the OLS estimator of $\beta _ {2}$ and the OLS residuals $\widehat{𝒆}$ may be computed by either the OLS regression (3.32) or via the following algorithm:

1. Regress $𝒀$ on $𝑿 _ {1}$, obtain residuals $\widetilde{𝒆} _ {1}$;
2. Regress $𝑿 _ {2}$ on $𝑿 _ {1}$, obtain residuals $\widetilde{𝑿} _ {2}$;
3. Regress $\widetilde{𝒆} _ {1}$ on $\widetilde{𝑿} _ {2}$, obtain OLS estimates $\widehat{\beta} _ {2}$ and residuals $\widehat{𝒆}$.

**Referenced equations:**

$$
    𝒀=𝑿 _ {1} \beta _ {1}+𝑿 _ {2} \beta _ {2}+𝒆 . \qquad (3.31)
$$

$$
    𝒀=𝑿 \widehat{\beta}+\widehat{𝒆}=𝑿 _ {1} \widehat{\boldsymbol{\beta}} _ {1}+𝑿 _ {2} \widehat{\boldsymbol{\beta}} _ {2}+\widehat{𝒆} . \qquad (3.32)
$$

$$
    \begin{aligned}
    & \widehat{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝒀\right)  \qquad (3.37)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \widehat{\beta} _ {2}=\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝒀\right) \qquad (3.38)
    \end{aligned}
$$

**Proof.**
As first recognized by Frisch and Waugh (1933) and extended by Lovell (1963), expressions (3.37) and (3.38) can be used to show that the least squares estimators $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ can be found by a two-step regression procedure.

Take (3.38). Since $𝑴 _ {1}$ is idempotent, $𝑴 _ {1}=𝑴 _ {1} 𝑴 _ {1}$ and thus

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝒀\right) \cr
    & =\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑴 _ {1} 𝒀\right) \cr
    & =\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝑿} _ {2}\right)^{-1}\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝒆} _ {1}\right)
    \end{aligned}
$$

where $\widetilde{𝑿} _ {2}=𝑴 _ {1} 𝑿 _ {2}$ and $\widetilde{𝒆} _ {1}=𝑴 _ {1} 𝒀$.

Thus the coefficient estimator $\widehat{\beta} _ {2}$ is algebraically equal to the least squares regression of $\widetilde{𝒆} _ {1}$ on $\widetilde{𝑿} _ {2}$. Notice that these two are $𝒀$ and $𝑿 _ {2}$, respectively, premultiplied by $𝑴 _ {1}$. But we know that pre-multiplication by $𝑴 _ {1}$ creates least squares residuals. Therefore $\widetilde{𝒆} _ {1}$ is simply the least squares residual from a regression of $𝒀$ on $𝑿 _ {1}$, and the columns of $\widetilde{𝑿} _ {2}$ are the least squares residuals from the regressions of the columns of $𝑿 _ {2}$ on $𝑿 _ {1}$.

We have proven the following theorem.

**Note (addendum).** Mathematical completion (rank equivalence, omitted proof of residual equality $\widehat{𝒆} = \widetilde{𝒆}$, and partial-residualization caveat): Provenance: Frisch and Waugh (1933) and Lovell (1963, Theorem 4.1). Assume $n \ge k _ {1} + k _ {2}$ ($k _ {1}, k _ {2} \ge 1$) and $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = k _ {1} + k _ {2}$, which by `Theorem 3.4` (Horn and Johnson (2012, Section 0.8.5)) holds **if and only if** $𝑿 _ {1}^{\prime}𝑿 _ {1} \gt 0$ (making Steps 1–2 and $𝑴 _ {1} = 𝑰 _ {n} - 𝑷 _ {1}$ well-defined, where $\widetilde{𝑿} _ {2} = 𝑴 _ {1}𝑿 _ {2} = 𝑿 _ {2} - 𝑿 _ {1}(𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}𝑿 _ {2}$ collects the columnwise OLS residuals of $𝑿 _ {2}$ on $𝑿 _ {1}$) **and** $\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2} = 𝑿 _ {2}^{\prime}𝑴 _ {1}^{\prime}𝑴 _ {1}𝑿 _ {2} = 𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2} \gt 0$ (making Step 3 uniquely well-defined, using both $𝑴 _ {1}^{\prime} = 𝑴 _ {1}$ and $𝑴 _ {1}^{2} = 𝑴 _ {1}$). *Omitted proof of residual identity*: Let $\widetilde{𝒆} := \widetilde{𝒆} _ {1} - \widetilde{𝑿} _ {2}\widehat{\beta} _ {2} = 𝑴 _ {1}𝒀 - 𝑴 _ {1}𝑿 _ {2}\widehat{\beta} _ {2} = 𝑴 _ {1}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2})$ be the OLS residual vector from Step 3, and let $\widehat{𝒆} := 𝒀 - 𝑿 _ {1}\widehat{\beta} _ {1} - 𝑿 _ {2}\widehat{\beta} _ {2}$ be the full-regression OLS residual vector from (3.32). The first block of full-regression normal equations $𝑿 _ {1}^{\prime}\widehat{𝒆} = 𝟎 _ {k _ {1}}$ (`Theorem 3.2`) gives $𝑿 _ {1}^{\prime}𝑿 _ {1}\widehat{\beta} _ {1} = 𝑿 _ {1}^{\prime}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2})$, so $\widehat{\beta} _ {1} = (𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2})$; substituting this into $\widehat{𝒆}$ yields $\widehat{𝒆} = (𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2}) - 𝑷 _ {1}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2}) = 𝑴 _ {1}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2}) = \widetilde{𝒆}$ identically (equivalently, since $𝑿 _ {1}^{\prime}\widetilde{𝑿} _ {2} = 𝑿 _ {1}^{\prime}𝑴 _ {1}𝑿 _ {2} = 𝟎$, $𝑷 _ {[𝑿 _ {1},𝑿 _ {2}]} = 𝑷 _ {1} + 𝑷 _ {\widetilde{𝑿} _ {2}}$ and $𝑴 = 𝑴 _ {1} - 𝑷 _ {\widetilde{𝑿} _ {2}} = (𝑰 _ {n} - 𝑷 _ {\widetilde{𝑿} _ {2}})𝑴 _ {1}$; cf. Magnus and Neudecker (2019, Theorem 2.8)). *Partial-residualization caveat*: If one regresses unresidualized $𝒀$ (rather than $\widetilde{𝒆} _ {1} = 𝑴 _ {1}𝒀$) on $\widetilde{𝑿} _ {2}$, the slope estimate is **still equal** to $\widehat{\beta} _ {2}$ because $\widetilde{𝑿} _ {2}^{\prime}𝒀 = 𝑿 _ {2}^{\prime}𝑴 _ {1}^{\prime}𝒀 = 𝑿 _ {2}^{\prime}𝑴 _ {1}^{2}𝒀 = \widetilde{𝑿} _ {2}^{\prime}\widetilde{𝒆} _ {1}$, **but the residuals differ**: $𝒀 - \widetilde{𝑿} _ {2}\widehat{\beta} _ {2} = (𝑷 _ {1}𝒀 + \widetilde{𝒆} _ {1}) - \widetilde{𝑿} _ {2}\widehat{\beta} _ {2} = \widehat{𝒆} + 𝑷 _ {1}𝒀 \ne \widehat{𝒆}$ whenever $𝑷 _ {1}𝒀 \ne 𝟎 _ {n}$ (inflating the residual sum of squares to $\Vert\widehat{𝒆}\Vert _ {2}^{2} + \Vert 𝑷 _ {1}𝒀\Vert _ {2}^{2}$ since $𝑷 _ {1}^{\prime}\widehat{𝒆} = 𝟎 _ {n}$), distorting standard errors unless $𝒀$ is also residualized and degrees of freedom are set to $n - k _ {1} - k _ {2}$ rather than $n - k _ {2}$.

**Note.** The argument immediately before the theorem rewrites the coefficient formula using the idempotent annihilator and identifies the two residualized variables. It establishes the coefficient claim; the statement that step 3 also returns the residuals of the full regression is not argued in the text. Section 3.18 Residual Regression. Source passage: Ch_03/Ch_03.md, lines 992-998; proof lines 974-990; manuscript p. 80.

**Note (references).** (1) Frisch, Ragnar and Frederick V. Waugh (1933): “Partial time regressions as compared with individual trends,” *Econometrica*, 1, 387-401. · [DOI 10.2307/1907330](https://doi.org/10.2307/1907330) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Lovell, Michael C. (1963): “Seasonal adjustment of economic time series,” *Journal of the American Statistical Association*, 58, 993-1010. · [DOI 10.1080/01621459.1963.10480682](https://doi.org/10.1080/01621459.1963.10480682) (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L939-L989)
