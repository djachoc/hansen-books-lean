[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.23 panel fixed effects series estimator)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
The one-way error components nonparametric regression model is

$$
    Y _ {i t}=m\left(X _ {i t}\right)+u _ {i}+\varepsilon _ {i t}
$$

for $i=1, \ldots, N$ and $t=1, \ldots, T$. It is standard to treat the individual effect $u _ {i}$ as a fixed effect. This model can be interpreted as a special case of the partially linear model from the previous section though the dimension of $u _ {i}$ is increasing with $N$.

A series estimator approximates the function $m(x)$ with $m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K}$ as in (20.4). This leads to the series regression model $Y _ {i t}=X _ {K i t}^{\prime} \beta _ {K}+u _ {i}+\varepsilon _ {K i t}$ where $X _ {K i t}=X _ {K}\left(X _ {i t}\right)$.

The fixed effects estimator is the same as in linear panel data regression. First, the within transformation is applied to $Y _ {i t}$ and to the elements of the basis transformations $X _ {K i t}$. These are $\dot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i}$
and $\dot{X} _ {K i t}=X _ {K i t}-\bar{X} _ {K i t}$. The transformed regression equation is $\dot{Y} _ {i t}=\dot{X} _ {K i t}^{\prime} \beta _ {K}+\dot{\varepsilon} _ {K i t}$. What is important about the within transformation for the regressors is that it is applied to the transformed variables $\dot{X} _ {K i t}$ not the original regressor $X _ {i t}$. For example, in a polynomial regression the within transformation is applied to the powers $X _ {i t}^{j}$. It is inappropriate to apply the within transformation to $X _ {i t}$ and then construct the basis transformations.

The coefficient is estimated by least squares on the within transformed variables

$$
    \widehat{\beta} _ {K}=\left(\sum _ {i=1}^{n} \mkern0mu \sum _ {t=1}^{T} \dot{X} _ {K i t} \dot{X} _ {K i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \sum _ {t=1}^{T} \dot{X} _ {K i t} \dot{Y} _ {i t}\right) .
$$

**Referenced equations:**

$$
    m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K} . \qquad (20.4)
$$

**Note (printed slip).** The within-transformation formula for the series regressors prints $\dot{X} _ {K i t} = X _ {K i t} - \bar{X} _ {K i t}$; read $\dot{X} _ {K i t} = X _ {K i t} - \bar{X} _ {K i}$ where $\bar{X} _ {K i} = T^{-1} \sum _ {t=1}^{T} X _ {K i t}$ is the individual time-mean.

**Note (printed slip).** The within least-squares display indexes the cross-sectional sum as $\sum _ {i=1}^{n}$ whereas the model specifies $i = 1, \ldots, N$; read the upper limit as $N$.

**Note (addendum).** Mathematical completion: Because the within transformation $\dot{X} _ {Kit} = X _ {Kit} - \bar{X} _ {Ki}$ ($\bar{X} _ {Ki} = T^{-1}\sum _ {s=1}^{T}X _ {Kis}$) annihilates any time-invariant function, $X _ {K}(x)$ MUST omit a constant intercept (so for a $\text{degree-}p$ polynomial $X _ {K}(x) = (x, x^{2}, \dots, x^{p})^{\prime}$ has $K = p$, and $m(x)$ is identified only up to an additive constant, e.g., normalized by $m(x _ {0}) = 0$, while differences $m(x _ {2}) - m(x _ {1})$ and derivatives $m^{\prime}(x)$ are point-identified). Crucially, consistency as $N \to \infty$ with fixed $T \ge 2$ requires **strict exogeneity** $𝔼[\varepsilon _ {it} \mid X _ {i1}, \dots, X _ {iT}, u _ {i}] = 0$ rather than contemporaneous exogeneity $𝔼[\varepsilon _ {it} \mid X _ {it}, u _ {i}] = 0$ (since $\dot{X} _ {Kit}$ depends on all $t = 1, \dots, T$, contemporaneous exogeneity alone fails if $X _ {i s}$ responds to past shocks $\varepsilon _ {it}$, inducing $\text{fixed-}T$ Nickell bias), together with within-individual regressor variation $𝔼[\sum _ {t=1}^{T}\dot{X} _ {Kit}\dot{X} _ {Kit}^{\prime}] \gt 0$ (which requires support points with $X _ {it} \ne X _ {is}$ for some $t \ne s$) and series rate $\frac{\zeta _ {K}^{2}\log K}{N} \to 0$ as $N \to \infty$, with inference clustered at the individual level $i = 1, \dots, N$ (`Definition (20.19 clustered series regression and CR1 CR3 variance estimators)`).

**Note.** Defines the one-way fixed-effects nonparametric panel model $Y _ {i t} = m(X _ {i t}) + u _ i + \varepsilon _ {i t}$ and the within series OLS estimator obtained by demeaning each basis transformation $X _ {K i t} = X _ K(X _ {i t})$ across $t$ before least squares. Section 20.23 Panel Fixed Effects. Source passage: Ch_20/Ch_20.md, lines 786-803; manuscript p. 729-730.
