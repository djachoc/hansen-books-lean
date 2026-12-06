[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.21 partialing-out equation)

**Depends on:** Definition (29.20 high-dimensional treatment model and auxiliary reduced forms)

**Statement.**
A potential improvement on double-selection Lasso is the **post-regularization** Lasso estimator of Chernozhukov, Hansen, and Spindler (2015), which is labeled as **partialing-out Lasso** in the Stata manual. The estimator is essentially the same as Robinson (1988) for the partially linear model (see Section 19.24) but estimated by Lasso rather than kernel regression.

We first transform the structural equation (29.22) to eliminate the high-dimensional component. Take the expected value of (29.22) conditional on $X$, and subtract from each side. This leads to the equation

$$
    Y-𝔼[Y \mid X]=(D-𝔼[D \mid X]) \theta+e .
$$

Notice that this elminates the regressor $X$ and the high-dimensional coefficient $\beta$. The models (29.23)-(29.24) specify $𝔼[Y \mid X]$ and $𝔼[D \mid X]$ as linear functions of $X$. Substituting these expressions we obtain

$$
    Y-X^{\prime} \eta=\left(D-X^{\prime} \gamma\right) \theta+e . \qquad (29.25)
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =D \theta+X^{\prime} \beta+e  \qquad (29.22)\cr
    𝔼[e \mid D, X] & =0
    \end{aligned}
$$

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼[\vert Y\vert + \vert D\vert + \Vert X\Vert _ {2} + \vert e\vert] \lt \infty$, conditioning $Y = D\theta + X^{\prime}\beta + e$ on $X$ uses $\sigma(X)$-measurability of $X^{\prime}\beta$ ($𝔼[X^{\prime}\beta \mid X] = X^{\prime}\beta$) and the law of iterated expectations $𝔼[e \mid X] = 𝔼[𝔼[e \mid D, X] \mid X] = 0$ a.s. to obtain $𝔼[Y \mid X] = 𝔼[D \mid X]\theta + X^{\prime}\beta$ a.s., so subtracting from (29.22) cancels $X^{\prime}\beta$ (and more generally cancels any nonparametric nuisance $g _ {0}(X)$ in $Y = D\theta + g _ {0}(X) + e$, Robinson (1988) eq. (1.1)). Unique identification of $\theta$ from (29.25) requires $𝔼[(D - 𝔼[D \mid X])^{2}] = 𝔼[V^{2}] \gt 0$ (ruling out $D$ being a deterministic function of $X$).

**Note.** Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 824-836; manuscript p. 947.

**Note (references).** (1) Chernozhukov, Victor, Christian B. Hansen, and Martin Spindler (2015): “Post-selection and post-regularization inference in linear models with many controls and instruments,” *American Economic Review Papers and Proceedings*, 105, 486-490. · [DOI 10.1257/aer.p20151022](https://doi.org/10.1257/aer.p20151022) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)
