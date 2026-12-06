[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.6 random effects error covariance and equi-correlation model)

**Depends on:** Assumption 17.1

**Statement.**
Assumption 17.1 is known as a **random effects** specification. It implies that the vector of errors $𝒆 _ {i}$ for individual $i$ has the covariance structure

$$
    \begin{aligned}
    𝔼\left[𝒆 _ {i} \mid 𝑿 _ {i}\right] & =0 \cr
    𝔼\left[𝒆 _ {i} 𝒆 _ {i}^{\prime} \mid 𝑿 _ {i}\right] & =𝟏 _ {i} 𝟏 _ {i}^{\prime} \sigma _ {u}^{2}+𝑰 _ {i} \sigma _ {\varepsilon}^{2} \cr
    & =\left(\begin{array}{cccc}
    \sigma _ {u}^{2}+\sigma _ {\varepsilon}^{2} & \sigma _ {u}^{2} & \cdots & \sigma _ {u}^{2} \cr
    \sigma _ {u}^{2} & \sigma _ {u}^{2}+\sigma _ {\varepsilon}^{2} & \cdots & \sigma _ {u}^{2} \cr
    \vdots & \vdots & \ddots & \vdots \cr
    \sigma _ {u}^{2} & \sigma _ {u}^{2} & \cdots & \sigma _ {u}^{2}+\sigma _ {\varepsilon}^{2}
    \end{array}\right) \cr
    & =\sigma _ {\varepsilon}^{2} \Omega _ {i},
    \end{aligned}
$$

say, where $𝑰 _ {i}$ is an identity matrix of dimension $T _ {i}$. The matrix $\Omega _ {i}$ depends on $i$ since its dimension depends on the number of observed time periods $T _ {i}$.

Assumptions 17.1.1 and 17.1.4 state that the idiosyncratic error $\varepsilon _ {i t}$ and individual-specific error $u _ {i}$ are strictly mean independent so the combined error $e _ {i t}$ is strictly mean independent as well.

The random effects model is equivalent to an **equi-correlation** model. That is, suppose that the error $e _ {i t}$ satisfies

$$
    \begin{aligned}
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right] & =0 \cr
    𝔼\left[e _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma^{2}
    \end{aligned}
$$

and

$$
    𝔼\left[e _ {i s} e _ {i t} \mid 𝑿 _ {i}\right]=\rho \sigma^{2}
$$

for $s \neq t$. These conditions imply that $e _ {i t}$ can be written as (17.4) with the components satisfying Assumption 17.1 with $\sigma _ {u}^{2}=\rho \sigma^{2}$ and $\sigma _ {\varepsilon}^{2}=(1-\rho) \sigma^{2}$. Thus random effects and equi-correlation are identical.

The random effects regression model is

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}
$$

or $𝒀 _ {i}=𝑿 _ {i} \beta+𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i}$ where the errors satisfy Assumption 17.1.

**Referenced equations:**

$$
    e _ {i t}=u _ {i}+\varepsilon _ {i t} \qquad (17.4)
$$

**Note (printed slip).** The text refers to 'Assumptions 17.1.1 and 17.1.4', meaning conditions (17.5) and (17.8) of Assumption 17.1.

**Note (addendum).** Mathematical completion: (1) *Covariance derivation*: Under `Assumption 17.1` (reading $\varepsilon _ {is}$ in (17.7)), linearity gives $𝔼[𝒆 _ {i} \mid 𝑿 _ {i}] = 𝟏 _ {i}𝔼[u _ {i} \mid 𝑿 _ {i}] + 𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿 _ {i}] = 𝟎$ and $𝔼[𝒆 _ {i}𝒆 _ {i}^{\prime} \mid 𝑿 _ {i}] = 𝟏 _ {i}𝟏 _ {i}^{\prime}𝔼[u _ {i}^{2} \mid 𝑿 _ {i}] + 𝟏 _ {i}𝔼[u _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}] + 𝔼[\boldsymbol{\varepsilon} _ {i}u _ {i} \mid 𝑿 _ {i}]𝟏 _ {i}^{\prime} + 𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}] = 𝟏 _ {i}𝟏 _ {i}^{\prime}\sigma _ {u}^{2} + 𝑰 _ {i}\sigma _ {\varepsilon}^{2} = \sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i}$ where $\boldsymbol{\Omega} _ {i} := 𝑰 _ {i} + (\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2})𝟏 _ {i}𝟏 _ {i}^{\prime}$ (well-defined whenever $\sigma _ {\varepsilon}^{2} \gt 0$). (2) *Exact domain of the equi-correlation equivalence*: The text's claim that random effects and equi-correlation are "identical" holds *if and only if* the intra-class correlation satisfies $\rho \in [0, 1]$ (with $\rho \in [0, 1)$ when $\sigma _ {\varepsilon}^{2} \gt 0$). Indeed, for $T _ {i} \ge 2$ and $\sigma^{2} \gt 0$, the equi-correlation matrix $\boldsymbol{\Sigma} _ {i}(\rho) := \sigma^{2}[(1 - \rho)𝑰 _ {i} + \rho 𝟏 _ {i}𝟏 _ {i}^{\prime}] = \sigma^{2}(1 - \rho)𝑴 _ {i} + \sigma^{2}[1 + (T _ {i} - 1)\rho]𝑷 _ {i}$ has eigenvalues $\sigma^{2}(1 - \rho)$ (multiplicity $T _ {i} - 1$) and $\sigma^{2}[1 + (T _ {i} - 1)\rho]$ (multiplicity ${1}$), so $\boldsymbol{\Sigma} _ {i}(\rho) \gt 𝟎$ for all $\rho \in (-(T _ {i} - 1)^{-1}, 1)$; however, for negative correlation $\rho \in (-(T _ {i} - 1)^{-1}, 0)$, setting $\sigma _ {u}^{2} = \rho\sigma^{2} \lt 0$ violates nonnegativity $𝔼[u _ {i}^{2} \mid 𝑿 _ {i}] \ge 0$ in (17.9), so no real additive representation $e _ {it} = u _ {i} + \varepsilon _ {it}$ exists! Conversely, when $\rho \in [0, 1]$ and $\sigma^{2} \gt 0$, setting $\sigma _ {u}^{2} := \rho\sigma^{2} \ge 0$, $\sigma _ {\varepsilon}^{2} := (1 - \rho)\sigma^{2} \ge 0$, and augmenting the probability space with an auxiliary random variable $\eta _ {i}$ satisfying $𝔼[\eta _ {i} \mid 𝑿 _ {i}, 𝒆 _ {i}] = 0$ and $𝔼[\eta _ {i}^{2} \mid 𝑿 _ {i}, 𝒆 _ {i}] = 1$, the explicit construction $u _ {i} := \frac{T _ {i}\rho}{1 + (T _ {i} - 1)\rho}\bar{e} _ {i} + \sigma\sqrt{\frac{\rho(1 - \rho)}{1 + (T _ {i} - 1)\rho}}\thinspace\eta _ {i}$ (for $1 + (T _ {i} - 1)\rho \gt 0$) and $\varepsilon _ {it} := e _ {it} - u _ {i}$ satisfies all six equations (17.5)–(17.10) of `Assumption 17.1` identically (note that for finite $T _ {i}$ and $\rho \in (0, 1)$, $u _ {i}$ cannot be chosen $\sigma(𝒆 _ {i}, 𝑿 _ {i})$-measurable because $T _ {i} + 1$ mutually orthogonal nonzero components $(u _ {i}, \varepsilon _ {i1}, \dots, \varepsilon _ {iT _ {i}})$ cannot lie in the $T _ {i}$-dimensional span of $𝒆 _ {i}$).

**Note.** Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 231-274; manuscript p. 606.
