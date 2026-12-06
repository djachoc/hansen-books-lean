[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.23 coefficient decomposition)

**Depends on:** Result (2.22 regression coefficient sub-vectors), Result (2.20 linear predictor error variance), Theorem 2.9

**Regime.** Population linear projection with one scalar regressor singled out, inherited: Assumption 2.1.

**Delivers.** The partial slope equals the simple projection coefficient on the residualized regressor.

**Statement.**
What this means is that in the multivariate projection equation (2.44), the coefficient $\beta _ {1}$ equals the projection coefficient from a regression of $Y$ on $u _ {1}$, the error from a projection of $X _ {1}$ on the other regressors $X _ {2}$. The error $u _ {1}$ can be thought of as the component of $X _ {1}$ which is not linearly explained by the other regressors. Thus the coefficient $\beta _ {1}$ equals the linear effect of $X _ {1}$ on $Y$ after stripping out the effects of the other variables.

There was nothing special in the choice of the variable $X _ {1}$. This derivation applies symmetrically to all coefficients in a linear projection. Each coefficient equals the simple regression of $Y$ on the error from a projection of that regressor on all the other regressors. Each coefficient equals the linear effect of that variable on $Y$ after linearly controlling for all the other regressors.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e  \qquad (2.42)\cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (2.22)
$$

$$
    \begin{aligned}
    \sigma^{2} & =𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] \cr
    & =𝔼\left[Y^{2}\right]-2 𝔼\left[Y X^{\prime}\right] \beta+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta \cr
    & =Q _ {Y Y}-2 𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y}+𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y} \cr
    & =Q _ {Y Y}-𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y} \cr
    & \stackrel{\text { def }}{=} Q _ {Y Y \cdot X} . \qquad (2.36)
    \end{aligned}
$$

**Proof.**
Take equation (2.42) for the case $\mathop{\mathrm{dim}}\nolimits\left(X _ {1}\right)=1$ so that $\beta _ {1} \in ℝ$.

$$
    Y=X _ {1} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e . \qquad (2.44)
$$

Now consider the projection of $X _ {1}$ on $X _ {2}$ :

$$
    \begin{aligned}
    X _ {1} & =X _ {2}^{\prime} \gamma _ {2}+u _ {1} \cr
    𝔼\left[X _ {2} u _ {1}\right] & =0 .
    \end{aligned}
$$

From (2.22) and (2.36), $\gamma _ {2}=𝑸 _ {22}^{-1} 𝑸 _ {21}$ and $𝔼\left[u _ {1}^{2}\right]=𝑸 _ {11 \cdot 2}=𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}$. We can also calculate that

$$
    𝔼\left[u _ {1} Y\right]=𝔼\left[\left(X _ {1}-\gamma _ {2}^{\prime} X _ {2}\right) Y\right]=𝔼\left[X _ {1} Y\right]-\gamma _ {2}^{\prime} 𝔼\left[X _ {2} Y\right]=𝑸 _ {1 Y}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {2 Y}=𝑸 _ {1 Y \cdot 2} .
$$

We have found that

$$
    \beta _ {1}=𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {1 Y \cdot 2}=\frac{𝔼\left[u _ {1} Y\right]}{𝔼\left[u _ {1}^{2}\right]}
$$

the coefficient from the simple regression of $Y$ on $u _ {1}$.

**Note (addendum).** Mathematical completion (general multivariate population Frisch–Waugh–Lovell theorem and residual invariance): Under `Assumption 2.1`, extend the scalar derivation ($\mathop{\mathrm{dim}}\nolimits(X _ {1}) = 1$, where $𝔼[u _ {1}^{2}] = Q _ {11 \cdot 2} \gt 0$ guarantees a non-zero denominator in $\beta _ {1} = 𝔼[u _ {1}Y]/𝔼[u _ {1}^{2}]$) to arbitrary subvector dimensions $k _ {1} = \mathop{\mathrm{dim}}\nolimits(X _ {1}) \ge 1$ and $k _ {2} = \mathop{\mathrm{dim}}\nolimits(X _ {2}) \ge 1$, covering both single and double residualization (Frisch and Waugh (1933); Lovell (1963)). Define the matrix linear projection of $X _ {1}$ on $X _ {2}$ by $\boldsymbol{\Gamma} _ {21} := 𝑸 _ {22}^{-1}𝑸 _ {21} \in ℝ^{k _ {2} \times k _ {1}}$ with residual vector $U _ {1} := X _ {1} - \boldsymbol{\Gamma} _ {21}^{\prime}X _ {2} \in ℝ^{k _ {1}}$, and define the projection residual of $Y$ on $X _ {2}$ by $\tilde{Y} := Y - X _ {2}^{\prime}𝑸 _ {22}^{-1}𝑸 _ {2Y}$. Because $𝔼[X _ {2}U _ {1}^{\prime}] = 𝑸 _ {21} - 𝑸 _ {22}𝑸 _ {22}^{-1}𝑸 _ {21} = 𝟎$, we have $𝔼[U _ {1}U _ {1}^{\prime}] = 𝔼[U _ {1}X _ {1}^{\prime}] = 𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} = 𝑸 _ {11 \cdot 2} \gt 0$ (`Result (2.22 regression coefficient sub-vectors)`) and $𝔼[U _ {1}\tilde{Y}] = 𝔼[U _ {1}Y] - 𝔼[U _ {1}X _ {2}^{\prime}]𝑸 _ {22}^{-1}𝑸 _ {2Y} = 𝔼[U _ {1}Y] = 𝑸 _ {1Y} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {2Y} = 𝑸 _ {1Y \cdot 2}$. Therefore `Result (2.22 regression coefficient sub-vectors)` yields $\beta _ {1} = (𝔼[U _ {1}U _ {1}^{\prime}])^{-1}𝔼[U _ {1}Y] = (𝔼[U _ {1}U _ {1}^{\prime}])^{-1}𝔼[U _ {1}\tilde{Y}]$. Moreover, substituting $X _ {1} = \boldsymbol{\Gamma} _ {21}^{\prime}X _ {2} + U _ {1}$ into $Y = X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + e$ gives $Y = U _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}(\beta _ {2} + \boldsymbol{\Gamma} _ {21}\beta _ {1}) + e$; since $𝔼[X _ {2}U _ {1}^{\prime}] = 𝟎$ and $𝔼[X _ {2}e] = 0$, pre-multiplying by $𝑸 _ {22}^{-1}X _ {2}$ and taking expectations gives $𝑸 _ {22}^{-1}𝑸 _ {2Y} = \beta _ {2} + \boldsymbol{\Gamma} _ {21}\beta _ {1}$, whence $\tilde{Y} - U _ {1}^{\prime}\beta _ {1} = e$ $ℙ$-almost surely (double residualization recovers both $\beta _ {1}$ and the exact long-regression projection error $e$, whereas regressing unresidualized $Y$ on $U _ {1}$ recovers $\beta _ {1}$ with error $e + X _ {2}^{\prime}(\beta _ {2} + \boldsymbol{\Gamma} _ {21}\beta _ {1}){}$).

**Note.** Section 2.23 projects the scalar regressor on the others, then evaluates its residual variance and its cross-moment with the outcome. Section 2.23 Coefficient Decomposition. Source passage: Ch_02/Ch_02.md, lines 1417-1419; proof lines 1388-1415; manuscript p. 42.

**Note (references).** (1) Frisch, Ragnar and Frederick V. Waugh (1933): “Partial time regressions as compared with individual trends,” *Econometrica*, 1, 387-401. · [DOI 10.2307/1907330](https://doi.org/10.2307/1907330) (2) Lovell, Michael C. (1963): “Seasonal adjustment of economic time series,” *Journal of the American Statistical Association*, 58, 993-1010. · [DOI 10.1080/01621459.1963.10480682](https://doi.org/10.1080/01621459.1963.10480682)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L722-L859). Also: [`result_2_23_coefficient_decomposition_residual`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1112-L1181), [`result_2_23_coefficient_decomposition_double_residual`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1183-L1236)
