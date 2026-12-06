[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition 17.1

**Depends on:** Definition (17.7 fixed effect model)

**Statement.**
**Definition 17.1** The regressor $X _ {i t}$ is **strictly exogenous** for the error $\varepsilon _ {i t}$ if

$$
    𝔼\left[X _ {i s} \varepsilon _ {i t}\right]=0 \qquad (17.17)
$$

for all $s=1, \ldots, T$.

**Note (addendum).** Mathematical completion: Well-posedness of (17.17) requires $𝔼\Vert X _ {is}\varepsilon _ {it}\Vert \lt \infty$ (implied by $𝔼\Vert X _ {is}\Vert^{2} \lt \infty$ and $𝔼[\varepsilon _ {it}^{2}] \lt \infty$) for all $s, t \in \lbrace1, \dots, T\rbrace$. In $\text{fixed-}T$ panels, *contemporaneous* exogeneity $𝔼[\varepsilon _ {it} \mid X _ {it}, u _ {i}] = 0$ (hence $𝔼[X _ {it}\varepsilon _ {it}] = 0$) is **strictly insufficient** for consistency of fixed effects ($\widehat{\beta} _ {\mathrm{fe}}$) or first differences ($\widehat{\beta} _ {\Delta}$), because within-demeaning $\dot{X} _ {it} = X _ {it} - T^{-1}\sum _ {s=1}^{T} X _ {is}$ mixes regressors from *all* periods $s \in \lbrace1, \dots, T\rbrace$, so $𝔼[\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] = \sum _ {t=1}^{T}𝔼[X _ {it}\varepsilon _ {it}] - T^{-1}\sum _ {t=1}^{T}\sum _ {s=1}^{T}𝔼[X _ {is}\varepsilon _ {it}] = 0$ requires the cross-period terms $𝔼[X _ {is}\varepsilon _ {it}]$ ($s \ne t$) to vanish as well! *Explicit* $T = 2$ *counterexample*: Let $i = 1, \dots, N$ be i.i.d. scalar units with $(X _ {i1}, \varepsilon _ {i1}, \varepsilon _ {i2}, u _ {i}) \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 𝑰 _ {4})$ and feedback $X _ {i2} := \varepsilon _ {i1}$, with $Y _ {it} = \beta X _ {it} + u _ {i} + \varepsilon _ {it}$ ($t = 1, 2$). Then contemporaneous strict conditional mean independence $𝔼[\varepsilon _ {it} \mid X _ {it}, u _ {i}] = 0$ holds for *both* $t = 1$ (since $\varepsilon _ {i1} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (X _ {i1}, u _ {i}){}$) and $t = 2$ (since $\varepsilon _ {i2} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (\varepsilon _ {i1}, u _ {i}) = (X _ {i2}, u _ {i}){}$); yet $\Delta X _ {i2} = \varepsilon _ {i1} - X _ {i1}$ and $\Delta\varepsilon _ {i2} = \varepsilon _ {i2} - \varepsilon _ {i1}$ give $𝔼[\dot{X} _ {i1}\dot{\varepsilon} _ {i1} + \dot{X} _ {i2}\dot{\varepsilon} _ {i2}] = \frac{1}{2}𝔼[\Delta X _ {i2}\Delta\varepsilon _ {i2}] = -\frac{1}{2}𝔼[\varepsilon _ {i1}^{2}] = -\frac{1}{2} \ne 0$ and $𝔼[\dot{X} _ {i1}^{2} + \dot{X} _ {i2}^{2}] = \frac{1}{2}𝔼[(\Delta X _ {i2})^{2}] = 1$, so $\widehat{\beta} _ {\mathrm{fe}} = \widehat{\beta} _ {\Delta} \xrightarrow{p} \beta - \frac{1}{2} \ne \beta$ as $N \to \infty$!

**Note.** Section 17.7 Fixed Effect Model. Source passage: Ch_17/Ch_17.md, lines 357-363; manuscript p. 609.
