[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.6 nonlinear panel models and transformations)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator)

**Statement.**
Consider the nonlinear regression model with an additive individual effect

$$
    \begin{aligned}
    Y _ {i t} & =m\left(X _ {i t}, \theta\right)+u _ {i}+\varepsilon _ {i t} \cr
    𝔼\left[\varepsilon _ {i t} \mid X _ {i t}\right] & =0 .
    \end{aligned}
$$

To eliminate the individual effect we can apply the within or first-differencing transformations. Applying the within transformation we obtain

$$
    \dot{Y} _ {i t}=\dot{m}\left(X _ {i t}, \theta\right)+\dot{\varepsilon} _ {i t} \qquad (23.7)
$$

where

$$
    \dot{m}\left(X _ {i t}, \theta\right)=m\left(X _ {i t}, \theta\right)-\frac{1}{T _ {i}} \sum _ {t \in S _ {i}} m\left(X _ {i t}, \theta\right)
$$

using the panel data notation. Thus $\dot{m}\left(X _ {i t}, \theta\right)$ is the within transformation applied to $m\left(X _ {i t}, \theta\right)$. It is not $m\left(\dot{X} _ {i t}, \theta\right)$. Equation (23.7) is a nonlinear panel model. The coefficient can be estimated by NLLS. The estimator is appropriate when $X _ {i t}$ is strictly exogenous, as $\dot{m}\left(X _ {i t}, \theta\right)$ is a function of $X _ {i s}$ for all time periods.

An alternative is to apply the first-difference transformation. Thus yields

$$
    \Delta Y _ {i t}=\Delta m\left(X _ {i t}, \theta\right)+\Delta \varepsilon _ {i t} \qquad (23.8)
$$

where $\Delta m\left(X _ {i t}, \theta\right)=m\left(X _ {i t}, \theta\right)-m\left(X _ {i, t-1}, \theta\right)$. Equation (23.8) can be estimated by NLLS. Again this requires that $X _ {i t}$ is strictly exogenous for consistent estimation.

If the regressors $X _ {i t}$ contains a lagged dependent variable $Y _ {i, t-1}$ then NLLS is not an appropriate estimator. GMM can be applied to (23.8) similar to linear dynamic panel regression models.

**Note (addendum).** Mathematical completion: Contemporaneous exogeneity $𝔼[\varepsilon _ {it} \mid X _ {it}] = 0$ as displayed in the first block is *not* sufficient for consistency of within-transformed NLLS on (23.7) or first-differenced NLLS on (23.8) as $N \to \infty$ with fixed $T _ {i} \ge 2$: because $\dot{m}(X _ {it}, \theta) = m(X _ {it}, \theta) - T _ {i}^{-1}\sum _ {s \in S _ {i}}m(X _ {is}, \theta)$ depends on the entire regressor trajectory $𝑿 _ {i} := \lbrace X _ {is}\rbrace _ {s \in S _ {i}}$ (and $\Delta m(X _ {it}, \theta)$ depends on $(X _ {i t}, X _ {i,t-1}){}$), population orthogonality $𝔼[\dot{\varepsilon} _ {it}\dot{m} _ {\theta}(𝑿 _ {i}, t, \theta _ {0})] = 0$ requires *strict exogeneity* $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, u _ {i}] = 0$ (or $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ after eliminating $u _ {i}$; for example, if $T = 2$, $X _ {i1} = 0$, $X _ {i2} = \varepsilon _ {i1}$ with $\varepsilon _ {i1}, \varepsilon _ {i2} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, and $m(x, \theta) = e^{\theta x}$ at $\theta _ {0} = 0$, then $𝔼[\varepsilon _ {it} \mid X _ {it}] = 0$ holds for $t = 1, 2$ yet $𝔼[\Delta\varepsilon _ {i2}\Delta m _ {\theta}(X _ {i2}, 0)] = 𝔼[(\varepsilon _ {i2} - \varepsilon _ {i1})\varepsilon _ {i1}] = -1 \ne 0$, rendering both FD-NLLS and FE-NLLS inconsistent). Furthermore, both transformations annihilate any additive constant or time-invariant regressor in $m(X _ {it}, \theta)$, induce within-unit error correlation ($\mathop{\mathrm{cov}}\nolimits(\dot{\varepsilon} _ {it}, \dot{\varepsilon} _ {is} \mid 𝑿 _ {i}) = -\sigma^{2}/T _ {i}$ for $t \ne s$ and $\mathop{\mathrm{cov}}\nolimits(\Delta\varepsilon _ {it}, \Delta\varepsilon _ {i,t-1} \mid 𝑿 _ {i}) = -\sigma^{2}$ under i.i.d. $\varepsilon _ {it}$) so standard errors must be clustered at the individual level $i$, and eliminate $u _ {i}$ only because $u _ {i}$ enters *additively* outside $m(X _ {it}, \theta)$ (non-additive $m(X _ {it}, \theta, u _ {i})$ estimated with fixed effects suffers the incidental-parameters bias for fixed $T$, Neyman and Scott (1948)).

**Note.** Section 23.6 Panel Data. Source passage: Ch_23/Ch_23.md, lines 254-285; manuscript p. 779.

**Note (references).** (1) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)
