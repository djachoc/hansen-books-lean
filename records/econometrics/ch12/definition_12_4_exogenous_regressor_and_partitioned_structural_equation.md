[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.4 exogenous regressor and partitioned structural equation)

**Depends on:** Definition (12.2 structural equation and endogeneity)

**Statement.**
We have defined endogeneity as the context where a regressor is correlated with the equation error. The converse of endogeneity is exogeneity. That is, we say a regressor $X$ is **exogenous** for $\beta$ if $𝔼[X e]=$ 0. In general the distinction in an economic model is that a regressor $X$ is endogenous if it is jointly determined with $Y$, while a regressor $X$ is exogenous if it is determined separately from $Y$.

In most applications only a subset of the regressors are treated as endogenous. Partition $X=\left(X _ {1}, X _ {2}\right)$ with dimensions $\left(k _ {1}, k _ {2}\right)$ so that $X _ {1}$ contains the **exogenous** regressors and $X _ {2}$ contains the **endogenous** regressors. As the dependent variable $Y$ is also endogenous, we sometimes differentiate $X _ {2}$ by calling it the **endogenous right-hand-side variable**. Similarly partition $\beta=\left(\beta _ {1}, \beta _ {2}\right)$. With this notation the **structural equation** is

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e . \qquad (12.3)
$$

An alternative notation is as follows. Let $Y _ {2}=X _ {2}$ be the endogenous regressors and rename the dependent variable $Y$ as $Y _ {1}$. Then the structural equation is

$$
    Y _ {1}=X _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e . \qquad (12.4)
$$

This is especially useful so that the notation clarifies which variables are endogenous and which exogenous. We also write $\vec{Y}=\left(Y _ {1}, Y _ {2}\right)$ as the set of endogenous variables. We use the notation $\vec{Y}$ so that there is no confusion with $Y$ as defined in (12.3).

The assumptions regarding the regressors and regression error are

$$
    \begin{aligned}
    & 𝔼\left[X _ {1} e\right]=0 \cr
    & 𝔼\left[Y _ {2} e\right] \neq 0 .
    \end{aligned}
$$

The endogenous regressors $Y _ {2}$ are the critical variables discussed in the examples of the previous section - simultaneous variables, choice variables, mis-measured regressors - that are potentially correlated with the equation error $e$. In many applications $k _ {2}$ is small (1 or 2). The exogenous variables $X _ {1}$ are the remaining regressors (including the equation intercept) and can be low or high dimensional.

**Note (addendum).** Mathematical completion: In the partitioned structural model $Y _ {1} = X _ {1}^{\prime}\beta _ {1} + Y _ {2}^{\prime}\beta _ {2} + e$ with $𝔼[X _ {1}e] = 0$ and $𝔼[Y _ {2}e] \neq 0$, assuming $𝔼[Y _ {1}^{2}] \lt \infty$, $𝔼\Vert X _ {1}\Vert^{2} \lt \infty$, $𝔼\Vert Y _ {2}\Vert^{2} \lt \infty$, and positive-definite joint second-moment matrix $𝑸 _ {XX} \gt 0$ (so $𝑸 _ {11} := 𝔼[X _ {1}X _ {1}^{\prime}] \gt 0$ and the residualized covariance $𝑸 _ {22 \cdot 1} := 𝔼[\widetilde{Y} _ {2}\widetilde{Y} _ {2}^{\prime}] \gt 0$ for $\widetilde{Y} _ {2} := Y _ {2} - 𝑸 _ {21}𝑸 _ {11}^{-1}X _ {1}$ by `Result (A.6 partitioned matrix inverse)`), endogeneity of $Y _ {2}$ generally contaminates OLS estimation of the *exogenous* subvector $\beta _ {1}$ as well! Specifically, by the population FWL decomposition (`Theorem 3.2`), $𝔼[\widetilde{Y} _ {2}e] = 𝔼[Y _ {2}e] - 𝑸 _ {21}𝑸 _ {11}^{-1}𝔼[X _ {1}e] = 𝔼[Y _ {2}e] \neq 0$, so the linear projection slopes $(\beta _ {1}^{\ast}, \beta _ {2}^{\ast})$ satisfy $\beta _ {2}^{\ast} - \beta _ {2} = 𝑸 _ {22 \cdot 1}^{-1}𝔼[Y _ {2}e] \neq 0$ and $\beta _ {1}^{\ast} - \beta _ {1} = -𝑸 _ {11}^{-1}𝑸 _ {12}(\beta _ {2}^{\ast} - \beta _ {2}) = -𝑸 _ {11}^{-1}𝑸 _ {12}𝑸 _ {22 \cdot 1}^{-1}𝔼[Y _ {2}e]$. Consequently, OLS of $Y _ {1}$ on $(X _ {1}, Y _ {2})$ is consistent for $\beta _ {1}$ if and only if $𝑸 _ {12}𝑸 _ {22 \cdot 1}^{-1}𝔼[Y _ {2}e] = 0$ (for example, when $X _ {1}$ and $Y _ {2}$ are orthogonal, $𝑸 _ {12} := 𝔼[X _ {1}Y _ {2}^{\prime}] = 0$).

**Note.** Defines regressor exogeneity $𝔼[X e] = 0$ and partitions $X = (X _ 1, X _ 2)$ into $k _ 1$ exogenous and $k _ 2$ endogenous right-hand-side variables $Y _ 2 = X _ 2$, with $\vec{Y} = (Y _ 1, Y _ 2)$. Section 12.4 Endogenous Regressors. Source passage: Ch_12/Ch_12.md, lines 170-195; manuscript p. 335-336.
