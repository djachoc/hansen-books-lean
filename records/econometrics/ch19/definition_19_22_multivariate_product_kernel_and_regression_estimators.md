[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.22 multivariate product kernel and regression estimators)

**Depends on:** Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.12 cross-validation criterion)

**Statement.**
Our analysis has focused on the case of real-valued $X$ for simplicity, but the methods of kernel regression extend to the multiple regressor case at the cost of a reduced rate of convergence. In this section we consider the case of estimation of the conditional expectation function $𝔼[Y \mid X=x]=m(x)$ where

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    \vdots \cr
    X _ {d}
    \end{array}\right) \in ℝ^{d} .
$$

For any evaluation point $x$ and observation $i$ define the kernel weights

$$
    K _ {i}(x)=K\left(\frac{X _ {1 i}-x _ {1}}{h _ {1}}\right) K\left(\frac{X _ {2 i}-x _ {2}}{h _ {2}}\right) \cdots K\left(\frac{X _ {d i}-x _ {d}}{h _ {d}}\right),
$$

a $d$-fold product kernel. The kernel weights $K _ {i}(x)$ assess if the regressor vector $X _ {i}$ is close to the evaluation point $x$ in the Euclidean space $ℝ^{d}$.

These weights depend on a set of $d$ bandwidths, $h _ {j}$, one for each regressor. Given these weights, the Nadaraya-Watson estimator takes the form

$$
    \widehat{m}(x)=\frac{\sum _ {i=1}^{n} K _ {i}(x) Y _ {i}}{\sum _ {i=1}^{n} K _ {i}(x)} .
$$

For the local-linear estimator, define

$$
    Z _ {i}(x)=\binom{1}{X _ {i}-x}
$$

and then the local-linear estimator can be written as $\widehat{m}(x)=\widehat{\alpha}(x)$ where

$$
    \begin{aligned}
    \binom{\widehat{\alpha}(x)}{\widehat{\beta}(x)} & =\left(\sum _ {i=1}^{n} K _ {i}(x) Z _ {i}(x) Z _ {i}(x)^{\prime}\right)^{-1} \sum _ {i=1}^{n} K _ {i}(x) Z _ {i}(x) Y _ {i} \cr
    & =\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} 𝒁^{\prime} 𝑲 𝒀
    \end{aligned}
$$

where $𝑲=\mathop{\mathrm{diag}}\nolimits\left\lbrace K _ {1}(x), \ldots, K _ {n}(x)\right\rbrace$.

In multiple regressor kernel regression cross-validation remains a recommended method for bandwidth selection. The leave-one-out residuals $\widetilde{e} _ {i}$ and cross-validation criterion $\mathop{\mathrm{CV}}\nolimits\left(h _ {1}, \ldots, h _ {d}\right)$ are defined identically as in the single regressor case. The only difference is that now the CV criterion is a function over the $d$ bandwidths $h _ {1}, \ldots, h _ {d}$. This means that numerical minimization needs to be done more efficiently than by a simple grid search.

Let $f(x)$ denote the marginal density of $X, \sigma^{2}(x)=𝔼\left[e^{2} \mid X=x\right]$ denote the conditional variance of $e=Y-m(X)$, and set $\vert h\vert=h _ {1} h _ {2} \cdots h _ {d}$.

**Note (addendum).** Mathematical completion: Well-posedness requires $h _ {j} \gt 0$ for every $j = 1, \dots, d$ (so $\vert h\vert = \prod _ {j=1}^{d} h _ {j} \gt 0$). If the univariate kernel $K$ satisfies `Definition 19.1` and `Definition 19.2`, Fubini's theorem implies that the $d$-fold product kernel $\boldsymbol{\mathcal{K}}(u) := \prod _ {j=1}^{d} K(u _ {j})$ on $ℝ^{d}$ is bounded ($0 \le \boldsymbol{\mathcal{K}}(u) \le \bar{K}^{d}$), integrates to ${1}$, has vanishing odd-order monomial moments $\int _ {ℝ^{d}} u _ {1}^{\ell _ {1}}\cdots u _ {d}^{\ell _ {d}}\boldsymbol{\mathcal{K}}(u)\thinspace du = 0$ whenever $\ell _ {1} + \dots + \ell _ {d}$ is odd, has identity second-moment matrix $\int _ {ℝ^{d}} u u^{\prime}\boldsymbol{\mathcal{K}}(u)\thinspace du = 𝑰 _ {d}$, and has roughness $\int _ {ℝ^{d}} \boldsymbol{\mathcal{K}}(u)^{2}\thinspace du = R _ {K}^{d}$. For the multivariate local linear estimator, the $(1 + d) \times (1 + d)$ matrix $𝒁^{\prime}𝑲𝒁 = \sum _ {i=1}^{n} K _ {i}(x)Z _ {i}(x)Z _ {i}(x)^{\prime}$ satisfies $c^{\prime}(𝒁^{\prime}𝑲𝒁)c = \sum _ {i=1}^{n} K _ {i}(x)(c _ {0} + c _ {1}^{\prime}(X _ {i} - x))^{2} \ge 0$ for all $c = (c _ {0}, c _ {1}^{\prime})^{\prime} \in ℝ^{1+d}$, and is symmetric positive definite (hence invertible) if and only if the active regressor set $\lbrace X _ {i} : K _ {i}(x) \gt 0\rbrace \subset ℝ^{d}$ is affinely spanning—i.e., lies in no $(d - 1)$-dimensional affine hyperplane of $ℝ^{d}$ (requiring at least $d + 1$ active observations in general position). The single-pass leave-one-out identity $\widetilde{e} _ {i} = \widehat{e} _ {i}/(1 - w _ {ii})$ from `Definition (19.11 nonparametric residuals and leave-one-out prediction errors)` continues to hold in $ℝ^{d}$ with $w _ {ii} = K(0)^{d}e _ {1}^{\prime}(𝒁 _ {i}^{\prime}𝑲 _ {i}𝒁 _ {i})^{-1}e _ {1}$.

**Note.** Section 19.22 Multiple Regressors. Source passage: Ch_19/Ch_19.md, lines 813-854, 857-857; manuscript p. 695-697.
