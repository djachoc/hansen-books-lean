[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.2 inconsistency and endogeneity bias of OLS)

**Depends on:** Definition (12.2 structural equation and endogeneity)

**Regime.** i.i.d. sample; linear structural model with E[Xe] != 0 and invertible E[XX']

**Delivers.** discrepancy between linear projection and structural parameter and inconsistency of OLS (endogeneity bias)

**Statement.**
Endogeneity implies that the least squares estimator is inconsistent for the structural parameter. Indeed, under i.i.d. sampling, least squares is consistent for the projection coefficient.

$$
    \widehat{\beta} \xrightarrow[p]{ }\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]=\beta^{\ast} \neq \beta .
$$

The inconsistency of least squares is typically referred to as **endogeneity bias** or **estimation bias** due to endogeneity. This is an imperfect label as the actual issue is inconsistency, not bias.

**Referenced equations:**

$$
    𝔼[X e] \neq 0 . \qquad (12.2)
$$

**Proof.**
Endogeneity cannot happen if the coefficient is defined by linear projection. Indeed, we can define the linear projection coefficient $\beta^{\ast}=𝔼\left[X X^{\prime}\right]^{-1} 𝔼[X Y]$ and linear projection equation

$$
    \begin{aligned}
    Y & =X^{\prime} \beta^{\ast}+e^{\ast} \cr
    𝔼\left[X e^{\ast}\right] & =0 .
    \end{aligned}
$$

However, under endogeneity (12.2) the projection coefficient $\beta^{\ast}$ does not equal the structural parameter $\beta$. Indeed,

$$
    \begin{aligned}
    \beta^{\ast} & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \cr
    & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼\left[X\left(X^{\prime} \beta+e\right)\right] \cr
    & =\beta+\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X e] \neq \beta
    \end{aligned}
$$

the final relation because $𝔼[X e] \neq 0$.

Thus endogeneity requires that the coefficient be defined differently than projection. We describe such definitions as **structural**. We will present three examples in the following section.

**Note (addendum).** Mathematical completion: Exact `Mathlib` hypotheses for the probability limit are that $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. Borel-measurable draws from $(Y, X)$ satisfying $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and strict positive definiteness $𝑸 _ {XX} := 𝔼[XX^{\prime}] \gt 0$ (`Theorem 2.9`), together with the structural decomposition $Y _ {i} = X _ {i}^{\prime}\beta + e _ {i}$ where $𝔼[Xe] \neq 0$. Complete step-by-step derivation: (1) By `Result (Minkowski's Inequality B.34)`, $(𝔼[e^{2}])^{1/2} \le (𝔼[Y^{2}])^{1/2} + \Vert\beta\Vert(𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, and by `Result (Cauchy-Schwarz Inequality B.32)`, $𝔼\Vert X _ {i}X _ {i}^{\prime}\Vert _ {F} = 𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼\Vert X _ {i}Y _ {i}\Vert \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[Y^{2}])^{1/2} \lt \infty$, and $𝔼\Vert X _ {i}e _ {i}\Vert \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$. (2) By Khinchin's WLLN (`Theorem 6.1`), $\widehat{𝑸} _ {XX} := n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \xrightarrow{p} 𝑸 _ {XX}$ and $\widehat{𝑸} _ {XY} := n^{-1}\sum _ {i=1}^{n}X _ {i}Y _ {i} \xrightarrow{p} 𝔼[XY]$. Since $\mathrm{GL} _ {k}(ℝ)$ is open and $𝑸 _ {XX} \gt 0$, $ℙ(\det\widehat{𝑸} _ {XX} \neq 0) \to 1$ and matrix inversion is continuous at $𝑸 _ {X X}$, so the Continuous Mapping Theorem (`Theorem 6.6`) yields $\widehat{\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY} \xrightarrow{p} 𝑸 _ {XX}^{-1}𝔼[X(X^{\prime}\beta + e)] = \beta + 𝑸 _ {XX}^{-1}𝔼[Xe] =: \beta^{\ast}$. (3) Since $𝑸 _ {X X}^{-1}$ is nonsingular, $𝑸 _ {XX}^{-1}𝔼[Xe] = 0 \iff 𝔼[Xe] = 0$; hence $𝔼[Xe] \neq 0$ implies $\beta^{\ast} \neq \beta$, so $\widehat{\beta}$ fails to converge in probability to $\beta$ (by uniqueness of probability limits on Hausdorff spaces). In particular, under omitted variables where $Y = X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + u$ with $𝔼[X _ {1}u] = 0$, regressing $Y$ on $X _ {1}$ alone sets $e = X _ {2}^{\prime}\beta _ {2} + u$ and converges to $\beta _ {1}^{\ast} = \beta _ {1} + 𝑸 _ {X _ {1}X _ {1}}^{-1}𝔼[X _ {1}X _ {2}^{\prime}]\beta _ {2} \neq \beta _ {1}$ whenever $𝔼[X _ {1}X _ {2}^{\prime}]\beta _ {2} \neq 0$. Dropping $𝔼[Y^{2}] \lt \infty$ (or at least $𝔼\Vert XY\Vert \lt \infty$) falsifies convergence to $\beta^{\ast}$: if $X _ {i} \equiv 1$ and $e _ {i}$ are i.i.d. $\mathrm{Cauchy}(0, 1)$, $\widehat{\beta} - \beta = \bar{e} _ {n} \sim \mathrm{Cauchy}(0, 1)$ has no probability limit.

**Note.** The derivation comparing the linear projection coefficient $\beta^\ast$ to the structural parameter $\beta$ immediately precedes the inconsistency statement. Section 12.2 Overview. Source passage: Ch_12/Ch_12.md, lines 50-56; proof lines 27-48; manuscript p. 333.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L274-L347). Also: [`result_12_2_inconsistency_endogeneity_bias_ols_population`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L349-L412)
