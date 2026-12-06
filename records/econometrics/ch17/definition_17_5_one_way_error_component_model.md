[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.5 one-way error component model)

**Depends on:** Definition (17.3 stacked individual and full-sample panel notation)

**Statement.**
One approach to panel data regression is to model the correlation structure of the regression error $e _ {i t}$. The most common choice is an error-components structure. The simplest takes the form

$$
    e _ {i t}=u _ {i}+\varepsilon _ {i t} \qquad (17.4)
$$

where $u _ {i}$ is an individual-specific effect and $\varepsilon _ {i t}$ are idiosyncratic (i.i.d.) errors. This is known as a **one-way error component model**.

In vector notation we can write $𝒆 _ {i}=𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i}$ where $𝟏 _ {i}$ is a $T _ {i} \times 1$ vector of 1's.

The one-way error component regression model is

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}
$$

written at the level of the observation, or $𝒀 _ {i}=𝑿 _ {i} \beta+𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i}$ written at the level of the individual.

**Note (addendum).** Mathematical completion: Writing $e _ {it} = u _ {i} + \varepsilon _ {it}$ in $Y _ {it} = X _ {it}^{\prime}\beta + u _ {i} + \varepsilon _ {it}$ requires two normalizations for statistical well-posedness: (1) if $X _ {i t}$ contains a constant ${1}$ with intercept $\alpha$, shifting $(u _ {i}, \alpha) \mapsto (u _ {i} - c, \alpha + c)$ leaves $X _ {it}^{\prime}\beta + u _ {i}$ invariant, so location is normalized by $𝔼[u _ {i}] = 0$ (alongside $𝔼[\varepsilon _ {it}] = 0$); and (2) for finite $T _ {i}$, the decomposition of a single composite vector $𝒆 _ {i} \in ℝ^{T _ {i}}$ into $𝟏 _ {i}u _ {i} + \boldsymbol{\varepsilon} _ {i}$ is underdetermined without cross-period covariance or conditioning restrictions (`Assumption 17.1` or `Definition 17.1`), while the prose parenthetical "idiosyncratic (i.i.d.) errors" is relaxed throughout the fixed-effects sections (`Sections 17.9, 17.12, 17.20`) to allow $\varepsilon _ {it}$ to be heteroskedastic and serially correlated across $t$ within individual $i$.

**Note.** Section 17.5 One-Way Error Component Model. Source passage: Ch_17/Ch_17.md, lines 151-157, 175-183; manuscript p. 604-605.
