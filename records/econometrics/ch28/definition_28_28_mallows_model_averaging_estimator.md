[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.28 Mallows model averaging estimator)

**Depends on:** Definition (28.6 Mallows criterion), Definition (28.23 restricted James-Stein shrinkage estimator), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
Suppose that there are $M$ models for $m(X)$, each which takes the form $\beta _ {m}^{\prime} X _ {m}$ for some $K _ {m} \times 1$ regression vector $X _ {m}$. The $m^{t h}$ model estimator of the coefficient is $\widehat{\beta} _ {m}=\left(𝑿 _ {m}^{\prime} 𝑿 _ {m}\right)^{-1} 𝑿 _ {m}^{\prime} 𝒀$, and the estimator of the vector $𝒎$ is $\widehat{𝒎} _ {m}=𝑷 _ {m} 𝒀$ where $𝑷 _ {m}=𝑿 _ {m}\left(𝑿 _ {m}^{\prime} 𝑿 _ {m}\right)^{-1} 𝑿 _ {m}^{\prime}$. The corresponding residual vector is $\widehat{𝒆} _ {m}=$ $\left(𝑰 _ {n}-𝑷 _ {m}\right) 𝒀$.

The model averaging estimator for fixed weights is

$$
    \widehat{𝒎} _ {m}(w)=\sum _ {m=1}^{M} w _ {m} 𝑷 _ {m} 𝒀=𝑷(w) 𝒀
$$

where

$$
    𝑷(w)=\sum _ {m=1}^{M} w _ {m} 𝑷 _ {m} .
$$

The model averaging residual is

$$
    \widehat{𝒆}(w)=\left(𝑰 _ {n}-𝑷(w)\right) 𝒀=\sum _ {m=1}^{M} w _ {m}\left(𝑰 _ {n}-𝑷 _ {m}\right) 𝒀 .
$$

The estimator $\widehat{𝒎} _ {m}(w)$ is linear in $𝒀$ so the Mallows criterion can be applied. It equals

$$
    \begin{aligned}
    C(w) & =\widehat{𝒆}(w)^{\prime} \widehat{𝒆}(w)+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑷(w)) \cr
    & =\widehat{𝒆}(w)^{\prime} \widehat{𝒆}(w)+2 \widetilde{\sigma}^{2} \sum _ {m=1}^{M} w _ {m} K _ {m}
    \end{aligned}
$$

where $\widetilde{\sigma}^{2}$ is a preliminary ${ }^{7}$ estimator of $\sigma^{2}$.

The Mallows-selected weight vector is that which minimizes the Mallows criterion. It equals

$$
    \widehat{w} _ {\mathrm{mma}}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} C(w) . \qquad (28.30)
$$

Computationally it is useful to observe that $C(w)$ is a quadratric function in $w$. Indeed, by defining the $n \times M$ matrix $\widehat{𝑬}=\left[\widehat{𝒆} _ {1}, \ldots, \widehat{𝒆} _ {M}\right]$ of residual vectors and the $M \times 1$ vector $𝑲=\left[K _ {1}, \ldots, K _ {M}\right]$ the criterion is

$$
    C(w)=w^{\prime} \widehat{𝑬}^{\prime} \widehat{𝑬} w+2 \widetilde{\sigma}^{2} 𝑲^{\prime} w .
$$

The probability simplex $𝒮$ is defined by one equality and ${2} M$ inequality constraints. The minimization problem (28.30) falls in the category of **quadratic programming** which means optimization of a quadratic subject to linear equality and inequality constraints. This is a well-studied area of numerical optimization and numerical solutions are widely available. In R use the command `solve.QP` in the package `quadprog`. In MATLAB use the command `quadprog`.

Once the weights $\widehat{w}$ are obtained the model averaging estimator of the coefficients are found by averaging the model estimates $\widehat{\beta} _ {m}$ using the weights.

In the special case of two nested models the Mallows criterion can be written as

$$
    \begin{aligned}
    C(w) & =(w, 1-w)\left(\begin{array}{cc}
    \widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {1} & \widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {2} \cr
    \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {1} & \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}
    \end{array}\right)\binom{w}{1-w}+2 \widetilde{\sigma}^{2}\left(w K _ {1}+(1-w) K _ {2}\right) \cr
    & =(w, 1-w)\left(\begin{array}{cc}
    \widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {1} & \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2} \cr
    \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2} & \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}
    \end{array}\right)\binom{1-w}{w}+2 \widetilde{\sigma}^{2}\left(w K _ {1}+(1-w) K _ {2}\right) \cr
    & =w^{2}\left(\widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {1}-\widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}\right)+\widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}-2 \widetilde{\sigma}^{2}\left(K _ {2}-K _ {1}\right) w+2 \widetilde{\sigma}^{2}
    \end{aligned}
$$

where we assume $K _ {1}\lt K _ {2}$ so that $\widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {2}=𝒀^{\prime}\left(𝑰 _ {n}-𝑷 _ {1}\right)\left(𝑰 _ {n}-𝑷 _ {2}\right) 𝒀=𝒀^{\prime}\left(𝑰 _ {n}-𝑷 _ {2}\right) 𝒀=\widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}$. The minimizer
of this criterion is

$$
    \widehat{w}=\left(\frac{\widetilde{\sigma}^{2}\left(K _ {2}-K _ {1}\right)}{\widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {1}-\widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}}\right) _ {1} .
$$

This is the same as the Stein Rule weight (28.27) with a slightly different shrinkage constant. Thus the Mallows averaging estimator for $M=2$ is a Stein Rule estimator. Hence for $M\gt2$ the Mallows averaging estimator is a generalization of the James-Stein estimator to multiple models.

**Referenced equations:**

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{q-2}{J}\right) _ {1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) \qquad (28.27)
$$

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (printed slip).** The fixed-weight averaging fit is written $\widehat{𝒎} _ m(w)$ in two places with a stray subscript $m$ even though $m$ is summed over $1,\ldots,M$; read $\widehat{𝒎}(w)$.

**Note (printed slip).** In the three-line Mallows expansion for $M=2$ nested models ($K _ 1\lt K _ 2$), the second line flips the column vector $\binom{w}{1-w}$ to $\binom{1-w}{w}$, and the third line omits the factor $K _ 2$ on the final constant term $+2\widetilde{\sigma}^2$ (read $+2\widetilde{\sigma}^2 K _ 2$, which does not affect the minimizer $\widehat{w}$).

**Note (addendum).** Mathematical completion: (1) *Well-posedness and convex QP structure*: Assume $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {m}) = K _ {m} \le n$ for each $m = 1, \dots, M$. The residual identity $\widehat{𝒆}(w) = (𝑰 _ {n} - 𝑷(w))𝒀 = \sum _ {m=1}^{M}w _ {m}\widehat{𝒆} _ {m} = \widehat{𝑬}w$ *relies on* $\sum _ {m=1}^{M}w _ {m} = 1$ ($𝑰 _ {n} = \sum _ {m=1}^{M}w _ {m}𝑰 _ {n}$). Because $\widehat{𝑬}^{\prime}\widehat{𝑬} \ge 0$ is symmetric positive semidefinite, $w \mapsto C(w) = w^{\prime}\widehat{𝑬}^{\prime}\widehat{𝑬}w + 2\widetilde{\sigma}^{2}𝑲^{\prime}w$ is continuous and convex on the nonempty compact simplex $𝒮$, so $\mathop{\mathrm{argmin}}\nolimits _ {w \in 𝒮}C(w)$ is nonempty and convex (unique whenever $\widehat{𝑬}v \ne 0$ for every nonzero $v \in ℝ^{M}$ with $𝟏 _ {M}^{\prime}v = 0$; note also that $𝒮$ requires only $M$ nonnegativity constraints $w _ {m} \ge 0$ plus $𝟏 _ {M}^{\prime}w = 1$, since $w _ {m} \le 1$ is automatically implied). For any deterministic $w \in 𝒮$, `Theorem 28.5` gives $𝔼[C(w) - 𝒆^{\prime}𝒆 \mid 𝑿] = 𝔼[\Vert\widehat{𝒎}(w) - 𝒎\Vert^{2} \mid 𝑿]$ under $𝔼[𝒆 \mid 𝑿] = 0$, $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$, and $𝔼[\widetilde{\sigma}^{2} \mid 𝑿] = \sigma^{2}$ (noting $𝑷(w)$ is symmetric with $0 \le 𝑷(w) \le 𝑰 _ {n}$, though generally non-idempotent). (2) *Two nested models (*$M = 2$, $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \subset \mathop{\mathrm{col}}\nolimits(𝑿 _ {2})$, $K _ {1} \lt K _ {2}$): Since $𝑷 _ {2}𝑷 _ {1} = 𝑷 _ {1}$, $(𝑰 _ {n} - 𝑷 _ {1})(𝑰 _ {n} - 𝑷 _ {2}) = 𝑰 _ {n} - 𝑷 _ {2}$ and $\widehat{𝒆} _ {1}^{\prime}\widehat{𝒆} _ {1} - \widehat{𝒆} _ {2}^{\prime}\widehat{𝒆} _ {2} = 𝒀^{\prime}(𝑷 _ {2} - 𝑷 _ {1})𝒀 \ge 0$; when $\widehat{𝒆} _ {1}^{\prime}\widehat{𝒆} _ {1} \gt \widehat{𝒆} _ {2}^{\prime}\widehat{𝒆} _ {2}$ and $\widetilde{\sigma}^{2} \ge 0$, projecting the unconstrained parabola minimizer onto $[0, 1]$ yields $\widehat{w}$, while if $\widehat{𝒆} _ {1}^{\prime}\widehat{𝒆} _ {1} = \widehat{𝒆} _ {2}^{\prime}\widehat{𝒆} _ {2}$ and $\widetilde{\sigma}^{2} \gt 0$, $C(w)$ decreases linearly on $[0, 1]$ to its unique minimizer $\widehat{w} = 1$. (3) *Asymptotic optimality and regret dominance*: Hansen (2007, Theorem 1) proves $L _ {n}(\widehat{w} _ {\mathrm{mma}})/\inf _ {w \in 𝒮 _ {N}}L _ {n}(w) \xrightarrow{p} 1$ ($L _ {n}(w) = \Vert\widehat{𝒎}(w) - 𝒎\Vert^{2}$) over discrete weight grids $𝒮 _ {N} \subset 𝒮$ of nested models under $𝔼[\vert e _ {i}\vert^{4r} \mid X _ {i}] \le B \lt \infty$ and $\xi _ {n} := \inf _ {w \in 𝒮}R _ {n}(w) \to \infty$; Wan, Zhang, and Zou (2010, Theorem 1) extend asymptotic optimality $L _ {n}(\widehat{w} _ {\mathrm{mma}})/\inf _ {w \in 𝒮}L _ {n}(w) \xrightarrow{p} 1$ to the full continuous simplex $𝒮$ and non-nested models when $M^{2}/\xi _ {n}^{2r} \to 0$ (via $\sup _ {w \in 𝒮}\vert w^{\prime}𝑨w\vert \le \max _ {m,\ell}\vert A _ {m\ell}\vert$); and Hansen (2014, Theorem 1) proves asymptotic local-to-zero WMSE dominance over unrestricted OLS when consecutive nested models differ by at least ${4}$ regressors.

**Note.** Defines the Mallows model averaging (MMA) criterion $C(w)=w'\widehat{𝑬}'\widehat{𝑬}w+2\widetilde{\sigma}^2𝑲'w$ (where Footnote 7 notes $\widetilde{\sigma}^2$ is typically the bias-corrected least squares variance estimate from the largest model), simplex minimizer $\widehat{w} _ {\mathrm{mma}}$ (28.30) computed by quadratic programming, and closed-form Stein-Rule specialization for $M=2$ nested models. Section 28.28 Mallows Model Averaging. Source passage: Ch_28/Ch_28.md, lines 1390-1419, 1423-1435, 1442-1467; manuscript p. 909-911.

**Note (references).** (1) Hansen, Bruce E. (2007): “Least squares model averaging,” *Econometrica*, 75, 1175-1189. · [DOI 10.1111/j.1468-0262.2007.00785.x](https://doi.org/10.1111/j.1468-0262.2007.00785.x) (2) Hansen, Bruce E. (2014): “Model averaging, asymptotic risk, and regressor groups,” *Quantitative Economics*, 5, 495-530. · [DOI 10.3982/qe332](https://doi.org/10.3982/qe332) (3) Wan, Alan T. K., Xinyu Zhang, and Guohua Zou (2010): “Least squares model averaging by Mallows criterion,” *Journal of Econometrics*, 156, 277-283. · [DOI 10.1016/j.jeconom.2009.10.030](https://doi.org/10.1016/j.jeconom.2009.10.030)
