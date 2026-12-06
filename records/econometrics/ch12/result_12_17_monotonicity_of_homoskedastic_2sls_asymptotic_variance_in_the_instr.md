[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.17 monotonicity of homoskedastic 2SLS asymptotic variance in the instrument set)

**Depends on:** Definition (12.12 two-stage least squares estimator), Assumption 12.2, Theorem 12.2

**Regime.** i.i.d. with conditional homoskedasticity E[e^2 &#124; Z] = sigma^2 and partitioned valid instruments Z = (Z_a, Z_b) with dim(Z_a) >= k; inherited: Assumption 12.2

**Delivers.** matrix-order inequality avar[beta_hat] <= avar[beta_hat_a], strict when E[XZ_b'] != 0 after orthogonalizing Z_b to Z_a

**Statement.**
What we have shown is that the asymptotic variance of the 2SLS estimator is decreasing as the number of instruments increases. From the viewpoint of asymptotic efficiency this means that it is better to use more instruments (when they are available and are all known to be valid instruments).

**Proof.**
It is instructive to examine the asymptotic variance of the 2SLS estimator to understand the factors which determine the precision (or lack thereof) of the estimator. As in the least squares case it is more transparent to examine the variance under the assumption of homoskedasticity. In this case the asymptotic variance takes the form

$$
    \begin{aligned}
    𝑽 _ {\beta}^{0} & =\left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} \sigma^{2} \cr
    & =\left(𝔼\left[X Z^{\prime}\right]\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1} 𝔼\left[Z X^{\prime}\right]\right)^{-1} 𝔼\left[e^{2}\right] .
    \end{aligned}
$$

As in the least squares case we can see that the variance of $\widehat{\beta} _ {2 \text { sls }}$ is increasing in the variance of the error $e$ and decreasing in the variance of $X$. What is different is that the variance is decreasing in the (matrixvalued) correlation between $X$ and $Z$.

It is also useful to observe that the variance expression is not affected by the variance structure of $Z$. Indeed, $𝑽 _ {\beta}^{0}$ is invariant to rotations of $Z$ (if you replace $Z$ with $𝑪 Z$ for invertible $𝑪$ the expression does not change). This means that the variance expression is not affected by the scaling of $Z$ and is not directly affected by correlation among the $Z$.

We can also use this expression to examine the impact of increasing the instrument set. Suppose we partition $Z=\left(Z _ {a}, Z _ {b}\right)$ where $\mathop{\mathrm{dim}}\nolimits\left(Z _ {a}\right) \geq k$ so we can construct a 2SLS estimator using $Z _ {a}$ alone. Let $\widehat{\beta} _ {a}$ and $\widehat{\beta}$ denote the 2SLS estimators constructed using the instrument sets $Z _ {a}$ and $\left(Z _ {a}, Z _ {b}\right)$, respectively. Without loss of generality we can assume that $Z _ {a}$ and $Z _ {b}$ are uncorrelated (if not, replace $Z _ {b}$ with the projection error after projecting onto $Z _ {a}$ ). In this case both $𝔼\left[Z Z^{\prime}\right]$ and $\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1}$ are block diagonal so

$$
    \begin{aligned}
    \mathop{\mathrm{avar}}\nolimits[\widehat{\beta}] & =\left(𝔼\left[X Z^{\prime}\right]\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1} 𝔼\left[Z X^{\prime}\right]\right)^{-1} \sigma^{2} \cr
    & =\left(𝔼\left[X Z _ {a}^{\prime}\right]\left(𝔼\left[Z _ {a} Z _ {a}^{\prime}\right]\right)^{-1} 𝔼\left[Z _ {a} X^{\prime}\right]+𝔼\left[X Z _ {b}^{\prime}\right]\left(𝔼\left[Z _ {b} Z _ {b}^{\prime}\right]\right)^{-1} 𝔼\left[Z _ {b} X^{\prime}\right]\right)^{-1} \sigma^{2} \cr
    & \leq\left(𝔼\left[X Z _ {a}^{\prime}\right]\left(𝔼\left[Z _ {a} Z _ {a}^{\prime}\right]\right)^{-1} 𝔼\left[Z _ {a} X^{\prime}\right]\right)^{-1} \sigma^{2} \cr
    & =\mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {a}\right]
    \end{aligned}
$$

with strict inequality if $𝔼\left[X Z _ {b}^{\prime}\right] \neq 0$. Thus the 2SLS estimator with the full instrument set has a smaller asymptotic variance than the estimator with the smaller instrument set.

**Note (addendum).** Mathematical completion: Assume `Assumption 12.2` holds for the full instrument vector $Z = (Z _ {a}^{\prime}, Z _ {b}^{\prime})^{\prime} \in ℝ^{\ell _ {a} + \ell _ {b}}$ together with conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2} \gt 0$ and subset identification $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ (requiring $\ell _ {a} \ge k$, not merely $\ell _ {a} \ge k$ without full rank!). Complete justification of every step and two essential precision clarifications: (1) *Exact orthogonalization and invariance*: For any $𝑪 \in \mathrm{GL} _ {\ell}(ℝ)$, replacing $Z$ with $\widetilde{Z} := 𝑪Z$ replaces $𝑸 _ {X Z}𝑸 _ {Z Z}^{-1}𝑸 _ {Z X}$ with $𝑸 _ {XZ}𝑪^{\prime}(𝑪𝑸 _ {ZZ}𝑪^{\prime})^{-1}𝑪𝑸 _ {ZX} = 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$. Choosing the nonsingular lower-block-triangular matrix $𝑪 := \bigl[\substack{𝑰 _ {\ell _ {a}}\cr -𝑸 _ {Z _ {b}Z _ {a}}𝑸 _ {Z _ {a}Z _ {a}}^{-1}}\mkern4mu \substack{0\cr 𝑰 _ {\ell _ {b}}}\bigr]$ transforms $Z$ into $(Z _ {a}^{\prime}, \widetilde{Z} _ {b}^{\prime})^{\prime}$ where $\widetilde{Z} _ {b} := Z _ {b} - 𝑸 _ {Z _ {b}Z _ {a}}𝑸 _ {Z _ {a}Z _ {a}}^{-1}Z _ {a}$ satisfies $𝔼[Z _ {a}\widetilde{Z} _ {b}^{\prime}] = 0$ and $𝑸 _ {\widetilde{Z} _ {b}\widetilde{Z} _ {b}} = 𝑸 _ {Z _ {b}Z _ {b}} - 𝑸 _ {Z _ {b}Z _ {a}}𝑸 _ {Z _ {a}Z _ {a}}^{-1}𝑸 _ {Z _ {a}Z _ {b}} \gt 0$ (Schur complement of $𝑸 _ {Z _ {a}Z _ {a}} \gt 0$ in $𝑸 _ {ZZ} \gt 0$, `Result (A.6 partitioned matrix inverse)`). (2) *Loewner inverse monotonicity and exact strictness condition*: Define $𝑴 _ {a} := 𝑸 _ {XZ _ {a}}𝑸 _ {Z _ {a}Z _ {a}}^{-1}𝑸 _ {Z _ {a}X} \gt 0$ and $\boldsymbol{\Delta} _ {b} := 𝑸 _ {X\widetilde{Z} _ {b}}𝑸 _ {\widetilde{Z} _ {b}\widetilde{Z} _ {b}}^{-1}𝑸 _ {\widetilde{Z} _ {b}X} \ge 0$, so $𝑴 := 𝑴 _ {a} + \boldsymbol{\Delta} _ {b} \ge 𝑴 _ {a} \gt 0$. By Loewner-order inversion (Horn and Johnson (2012, Corollary 7.7.4)) and `Result (A.6 Woodbury matrix identity)`, $𝑴 _ {a}^{-1} - 𝑴^{-1} = 𝑴 _ {a}^{-1}𝑸 _ {X\widetilde{Z} _ {b}}\big(𝑸 _ {\widetilde{Z} _ {b}\widetilde{Z} _ {b}} + 𝑸 _ {\widetilde{Z} _ {b}X}𝑴 _ {a}^{-1}𝑸 _ {X\widetilde{Z} _ {b}}\big)^{-1}𝑸 _ {\widetilde{Z} _ {b}X}𝑴 _ {a}^{-1} \ge 0$, proving $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta}] = \sigma^{2}𝑴^{-1} \le \sigma^{2}𝑴 _ {a}^{-1} = \mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {a}]$. Precision note on \"strict inequality if $𝔼[X\widetilde{Z} _ {b}^{\prime}] \neq 0$\": when $𝑸 _ {X\widetilde{Z} _ {b}} \neq 0$, $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta}] \neq \mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {a}]$ with strictly smaller trace ($\mathop{\mathrm{tr}}\nolimits(𝑴^{-1}) \lt \mathop{\mathrm{tr}}\nolimits(𝑴 _ {a}^{-1}){}$), whereas strict Loewner definiteness $v^{\prime}𝑴^{-1}v \lt v^{\prime}𝑴 _ {a}^{-1}v$ for *every* $v \in ℝ^{k} \setminus \lbrace0\rbrace$ holds if and only if $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {X\widetilde{Z} _ {b}}) = k$ (for instance, on the exogenous block $Z _ {1} \subseteq Z _ {a}$, if $Z _ {1} \perp Y _ {2}$ and $Z _ {1} \perp Z _ {b}$, adding $Z _ {b}$ strictly reduces $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {2}]$ while leaving $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}]$ unchanged!). (3) *Counterexample under conditional heteroskedasticity*: Without $𝔼[e^{2} \mid Z] = \sigma^{2}$, adding a valid, relevant instrument $Z _ {b}$ can *strictly increase* the 2SLS asymptotic variance! Take $k = 1$, $(Z _ {a}, Z _ {b})$ with $𝔼[Z _ {a}^{2}] = 𝔼[Z _ {b}^{2}] = 1$, $𝔼[Z _ {a}Z _ {b}] = 0$, $𝔼[X Z _ {a}] = 𝔼[X Z _ {b}] = 1$, $𝔼[Z _ {a}e] = 𝔼[Z _ {b}e] = 0$, $𝔼[Z _ {a}Z _ {b}e^{2}] = 0$, $𝔼[Z _ {a}^{2}e^{2}] = 1$, and heteroskedastic $𝔼[Z _ {b}^{2}e^{2}] = 4$: then $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {a}] = 1^{-2}(1) = 1$, whereas $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta}] = (1 + 1)^{-2}(1 + 4) = 5/4 \gt 1$!

**Note.** The block-diagonal homoskedastic variance comparison precedes the summary claim in Section 12.17. Section 12.17 Determinants of 2SLS Variance. Source passage: Ch_12/Ch_12.md, lines 1120-1120; proof lines 1094-1118; manuscript p. 355.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L2967-L3612)
