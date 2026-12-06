[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.28 fixed effects 2SLS model and estimator)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators), Definition (17.11 dummy variable estimator)

**Statement.**
Take the fixed effects model

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.68)
$$

We say $X _ {i t}$ is exogenous for $\varepsilon _ {i t}$ if $𝔼\left[X _ {i t} \varepsilon _ {i t}\right]=0$, and we say $X _ {i t}$ is endogenous for $\varepsilon _ {i t}$ if $𝔼\left[X _ {i t} \varepsilon _ {i t}\right] \neq 0$. In Chapter 12 we discussed several economic examples of endogeneity and the same issues apply in the panel data context. The primary difference is that in the fixed effects model we only need to be concerned if the regressors are correlated with the idiosyncratic error $\varepsilon _ {i t}$, as correlation between $X _ {i t}$ and $u _ {i}$ is allowed.

As in Chapter 12 if the regressors are endogenous the fixed effects estimator will be biased and inconsistent for the structural coefficient $\beta$. The standard approach to handling endogeneity is to specify instrumental variables $Z _ {i t}$ which are both relevant (correlated with $X _ {i t}$ ) yet exogenous (uncorrelated with $\varepsilon _ {i t}$ ).

Let $Z _ {i t}$ be an ${\ell \times 1}$ instrumental variable where $\ell \geq k$. As in the cross-section case, $Z _ {i t}$ may contain both included exogenous variables (variables in $X _ {i t}$ that are exogenous) and excluded exogenous variables (variables not in $X _ {i t}$ ). Let $𝒁 _ {i}$ be the stacked instruments by individual and $𝒁$ be the stacked instruments for the full sample.

The dummy variable formulation of the fixed effects model is $Y _ {i t}=X _ {i t}^{\prime} \beta+d _ {i}^{\prime} u+\varepsilon _ {i t}$ where $d _ {i}$ is an $N \times 1$ vector of dummy variables, one for each individual in the sample. The model in matrix notation for the full sample is

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.69)
$$

Consider 2SLS estimation of $\beta$ using the instruments $𝒁$ for $𝑿$. Since $𝑫$ is an included exogenous variable it should also be used as an instrument. Thus 2SLS estimation of the fixed effects model (17.68) is algebraically 2SLS of the regression (17.69) of $𝒀$ on $(𝑿, 𝑫)$ using the pair $(𝒁, 𝑫)$ as instruments.

**Note (addendum).** Mathematical completion: Two panel-specific exogeneity subtleties in Section 17.28 are essential: (1) Although the prose defines contemporaneous exogeneity $𝔼[X _ {it}\varepsilon _ {it}] = 𝟎$ vs endogeneity $𝔼[X _ {it}\varepsilon _ {it}] \ne 𝟎$ by analogy with cross-section Chapter 12, in $\text{fixed-}T$ fixed-effects 2SLS **both included exogenous regressors and excluded instruments $Z _ {it} \in ℝ^{\ell}$ ($\ell \ge k$) must be strictly exogenous across all periods $s, t$**, i.e. $𝔼[Z _ {is}\varepsilon _ {it}] = 𝟎$ for all $s, t \in \lbrace1, \dots, T\rbrace$ (`Assumption 17.4`.3), because within-demeaning $\dot{Z} _ {it} = Z _ {it} - T _ {i}^{-1}\sum _ {s \in S _ {i}} Z _ {is}$ mixes all periods $s \in S _ {i}$ (if $Z _ {i t}$ is merely predetermined, e.g. $Z _ {i t} = Y _ {i,t-1}$, within-demeaned 2SLS is inconsistent for fixed $T$ and one must instead use first-differencing or forward orthogonal deviations as in Sections 17.38–17.43!). (2) Conversely, correlation between $Z _ {i t}$ and the individual fixed effect $u _ {i}$ ($𝔼[Z _ {it}u _ {i}] \ne 𝟎$) is *completely unrestricted*, because including the dummy matrix $𝑫$ as both regressor and instrument projects $u _ {i}$ out via $𝑴 _ {𝑫}𝑫u = 𝟎$ (`Result (17.28 within-transformation representation of fixed effects 2SLS)`). Finite-sample existence and uniqueness of dummy-variable 2SLS on (17.69) require $T _ {i} \ge 1$ ($\forall i$), $\dot{𝒁}^{\prime}\dot{𝒁} = 𝒁^{\prime}𝑴 _ {𝑫}𝒁 \gt 𝟎$ (hence $n - N \ge \ell$, ruling out time-invariant instruments!), and $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$.

**Note.** Section 17.28 Instrumental Variables. Source passage: Ch_17/Ch_17.md, lines 1418-1434, 1438-1438; manuscript p. 631-632.
