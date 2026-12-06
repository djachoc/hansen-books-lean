[Econometrics: records](../README.md) / [`ch29`](README.md)

### Procedure (29.10 modified LARS algorithm for Lasso path)

**Depends on:** Definition (29.8 Lasso estimator)

**Statement.**
For this a computationally appropriate method is the modified LARS algorithm. (LARS stands for **least angle regression**.)

The LARS algorithm produces a path of coefficients starting at the origin and ending at least squares. The sequence corresponds to the sequence of constraints $\tau$ which can be calculated by the absolute sum of the coefficients, but neither these values (nor $\lambda$ ) are used by the algorithm. The steps are as follows.

1. Start with all coefficients equal to zero.
2. Find $X _ {j}$ most correlated with $Y$.
3. Increase $\beta _ {j}$ in the direction of correlation.
    (a) Compute residuals along the way.
    (b) Stop when some other $X _ {\ell}$ has the same correlation with the residual as $X _ {j}$.
    (c) If a non-zero coefficient hits zero, drop from the active set of variables and recompute the joint least squares direction.
4. Increase ( $\beta _ {j}, \beta _ {\ell}$ ) in their joint least squares direction until some other $X _ {m}$ has the same correlation with the residual.
5. Repeat until all predictors are in model.

**Note (addendum).** Mathematical completion: Equivalence between the modified LARS path and the exact Lasso path $\lambda \mapsto \widehat{\beta} _ {\mathrm{Lasso}}(\lambda)$ (Efron, Hastie, Johnstone, and Tibshirani (2004, Theorem 1)) requires: (1) centered, equal-norm regressors ($𝟏 _ {n}^{\prime}𝑿 _ {j} = 0$, $\Vert 𝑿 _ {j}\Vert _ {2} = 1$, so "correlation" with the residual $\widehat{𝒆}(\lambda) = 𝒀 - 𝑿\widehat{\beta}(\lambda)$ means signed inner product $𝑿 _ {j}^{\prime}\widehat{𝒆}(\lambda){}$) and columns in general position so the active submatrix $𝑿 _ {𝒜}$ satisfies $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {𝒜}) = \vert 𝒜\vert$ and variables enter/leave one at a time; (2) on each open knot interval $(\lambda _ {m+1}, \lambda _ {m})$ where the signed active set $(𝒜, s _ {𝒜})$ ($s _ {𝒜} = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {𝒜}(\lambda)) \in \lbrace\pm 1\rbrace^{\vert 𝒜\vert}$) is constant, differentiating the active KKT identity $2𝑿 _ {𝒜}^{\prime}(𝒀 - 𝑿 _ {𝒜}\widehat{\beta} _ {𝒜}(\lambda)) = \lambda s _ {𝒜}$ gives the constant equiangular velocity $\frac{d\widehat{\beta} _ {𝒜}(\lambda)}{d(-\lambda)} = \frac{1}{2}(𝑿 _ {𝒜}^{\prime}𝑿 _ {𝒜})^{-1}s _ {𝒜}$, along which every $j \in 𝒜$ maintains $\vert 𝑿 _ {j}^{\prime}\widehat{𝒆}(\lambda)\vert = \lambda/2$ until the first hit time where either an inactive $X _ {\ell}$ ($\ell \notin 𝒜$) reaches $\vert 𝑿 _ {\ell}^{\prime}\widehat{𝒆}(\lambda)\vert = \lambda/2$ (Step 3(b)) or an active $\widehat{\beta} _ {j}(\lambda)$ ($j \in 𝒜$) hits ${0}$ (Step 3(c), the critical Lasso sign-consistency drop step without which pure LARS violates $s _ {j} = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {j}){}$); and (3) when $p \gt n$, Step 5 terminates once $\vert 𝒜\vert = \mathop{\mathrm{rank}}\nolimits(𝑿) \le n$ (at a $\text{minimum-}\ell _ {1}$ least-squares interpolant) rather than entering all $p$ predictors.

**Note.** The text notes that this modified LARS algorithm produces the Lasso path, omitting the algebraic demonstration. Section 29.10 Lasso Computation. Source passage: Ch_29/Ch_29.md, lines 405-416; manuscript p. 934.

**Note (references).** (1) Efron, Bradley, Trevor Hastie, Iain Johnstone, and Robert Tibshirani (2004): “Least angle regression,” *The Annals of Statistics*, 32, 407-499. · [DOI 10.1214/009053604000000067](https://doi.org/10.1214/009053604000000067)
