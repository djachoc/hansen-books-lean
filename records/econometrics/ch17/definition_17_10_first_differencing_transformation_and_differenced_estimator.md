[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.10 first-differencing transformation and differenced estimator)

**Depends on:** Definition (17.7 fixed effect model)

**Statement.**
The **first-differencing** transformation is $\Delta Y _ {i t}=Y _ {i t}-Y _ {i t-1}$. This can be applied to all but the first observation (which is essentially lost). At the level of the individual this can be written as $\Delta 𝒀 _ {i}=𝑫 _ {i} 𝒀 _ {i}$ where $𝑫 _ {i}$ is the $\left(T _ {i}-1\right) \times T _ {i}$ matrix differencing operator

$$
    𝑫 _ {i}=\left[\begin{array}{cccccc}
    -1 & 1 & 0 & \cdots & 0 & 0 \cr
    0 & -1 & 1 & & 0 & 0 \cr
    \vdots & & & \ddots & & \vdots \cr
    0 & 0 & 0 & \cdots & -1 & 1
    \end{array}\right] .
$$

Applying the transformation $\Delta$ to (17.15) or (17.16) we obtain $\Delta Y _ {i t}=\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t}$ or

$$
    \Delta 𝒀 _ {i}=\Delta 𝑿 _ {i} \beta+\Delta \boldsymbol{\varepsilon} _ {i} . \qquad (17.29)
$$

We can see that the individual effect $u _ {i}$ has been eliminated.

Least squares applied to the differenced equation (17.29) is

$$
    \begin{aligned}
    \widehat{\beta} _ {\Delta} & =\left(\sum _ {i=1}^{N} \sum _ {t \geq 2} \Delta X _ {i t} \Delta X _ {i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \geq 2} \Delta X _ {i t} \Delta Y _ {i t}\right) \cr
    & =\left(\sum _ {i=1}^{N} \Delta 𝑿 _ {i}^{\prime} \Delta 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \Delta 𝑿 _ {i}^{\prime} \Delta 𝒀 _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu 𝑫 _ {i}^{\prime} 𝑫 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu 𝑫 _ {i}^{\prime} 𝑫 _ {i} 𝒀 _ {i}\right) . \qquad (17.30)
    \end{aligned}
$$

(17.30) is called the **differenced estimator**. For $T=2, \widehat{\beta} _ {\Delta}=\widehat{\beta} _ {\mathrm{fe}}$ equals the fixed effects estimator. See Exercise 17.6. They differ, however, for $T\gt2$.

**Referenced equations:**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} \qquad (17.15)
$$

$$
    𝒀 _ {i}=𝑿 _ {i} \beta+𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i} . \qquad (17.16)
$$

**Note (addendum).** Mathematical completion: (1) *Domain and rank*: Writing $\Delta 𝒀 _ {i} = 𝑫 _ {i}𝒀 _ {i}$ with the $(T _ {i} - 1) \times T _ {i}$ bidiagonal matrix $𝑫 _ {i}$ assumes $T _ {i} \ge 2$ and contiguous observation times $S _ {i} = \lbrace t _ {i,0} + 1, \dots, t _ {i,0} + T _ {i}\rbrace$ (if $S _ {i}$ has internal gaps, $\Delta Y _ {it} = Y _ {it} - Y _ {i,t-1}$ is formed only on adjacent observed pairs $\lbrace t - 1, t\rbrace \subseteq S _ {i}$), and uniqueness of $\widehat{\beta} _ {\Delta}$ in (17.30) requires $\sum _ {i=1}^{N}\Delta 𝑿 _ {i}^{\prime}\Delta 𝑿 _ {i} \gt 𝟎$ (hence $\sum _ {i: T _ {i} \ge 2}(T _ {i} - 1) \ge k$). (2) *Exact* $T = 2$ *equivalence proof*: When every multi-period individual has $T _ {i} = 2$ ($S _ {i} = \lbrace1, 2\rbrace$; singleton $T _ {i} = 1$ units vanish in both estimators), $\bar{X} _ {i} = \frac{1}{2}(X _ {i1} + X _ {i2})$ gives $\dot{X} _ {i2} = X _ {i2} - \bar{X} _ {i} = \frac{1}{2}(X _ {i2} - X _ {i1}) = \frac{1}{2}\Delta X _ {i2}$ and $\dot{X} _ {i1} = X _ {i1} - \bar{X} _ {i} = -\frac{1}{2}\Delta X _ {i2}$ (and identically $\dot{Y} _ {i2} = \frac{1}{2}\Delta Y _ {i2}$, $\dot{Y} _ {i1} = -\frac{1}{2}\Delta Y _ {i2}$). Hence $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} = (-\frac{1}{2}\Delta X _ {i2})(-\frac{1}{2}\Delta X _ {i2})^{\prime} + (\frac{1}{2}\Delta X _ {i2})(\frac{1}{2}\Delta X _ {i2})^{\prime} = \frac{1}{2}\Delta X _ {i2}\Delta X _ {i2}^{\prime}$ (equivalently $𝑫 _ {i}^{\prime}𝑫 _ {i} = \bigl(\substack{1\cr -1}\mkern4mu \substack{-1\cr 1}\bigr) = 2𝑴 _ {i}$) and $\dot{𝑿} _ {i}^{\prime}\dot{𝒀} _ {i} = \frac{1}{2}\Delta X _ {i2}\Delta Y _ {i2}$, so the scalar $\frac{1}{2}$ cancels in $\widehat{\beta} _ {\mathrm{fe}} = (\frac{1}{2}\sum _ {i=1}^{N}\Delta X _ {i2}\Delta X _ {i2}^{\prime})^{-1}(\frac{1}{2}\sum _ {i=1}^{N}\Delta X _ {i2}\Delta Y _ {i2}) = \widehat{\beta} _ {\Delta}$ whenever $\sum _ {i=1}^{N}\Delta X _ {i2}\Delta X _ {i2}^{\prime} \gt 𝟎$. (3) *Weaker exogeneity requirement for* $T \ge 3$: Whereas fixed effects requires all-period strict exogeneity $𝔼[X _ {is}\varepsilon _ {it}] = 0$ for all $s, t \in \lbrace1, \dots, T\rbrace$, consistency of $\widehat{\beta} _ {\Delta}$ as $N \to \infty$ requires only $\sum _ {t=2}^{T}𝔼[\Delta X _ {it}\Delta\varepsilon _ {it}] = 0$ (sufficient: local 3-period exogeneity $𝔼[\varepsilon _ {it} \mid X _ {i,t-1}, X _ {it}, X _ {i,t+1}, u _ {i}] = 0$, or $𝔼[X _ {is}\varepsilon _ {it}] = 0$ for $\vert s - t\vert \le 1$; Wooldridge (2010, Section 10.6)). For $T = 3$ with independent zero-mean unit-variance $(X _ {i1}, X _ {i2}, \varepsilon _ {i1}, \varepsilon _ {i2}, \varepsilon _ {i3})$ and two-period delayed feedback $X _ {i3} := \varepsilon _ {i1}$, $\vert s - t\vert \le 1 \implies 𝔼[X _ {is}\varepsilon _ {it}] = 0$ so $\widehat{\beta} _ {\Delta} \xrightarrow{p} \beta$ is consistent, whereas $𝔼[\sum _ {t=1}^{3}\dot{X} _ {it}\varepsilon _ {it}] = -\frac{1}{3}𝔼[X _ {i3}\varepsilon _ {i1}] = -\frac{1}{3} \ne 0$ makes $\widehat{\beta} _ {\mathrm{fe}}$ inconsistent!

**Note.** Section 17.10 Differenced Estimator. Source passage: Ch_17/Ch_17.md, lines 555-584; manuscript p. 612-613.

**Note (references).** (1) Wooldridge, Jeffrey M. (2010): *Econometric Analysis of Cross Section and Panel Data*, Second Edition, MIT Press. · [ISBN 978-0-262-23258-6](https://mitpress.mit.edu/9780262232586/econometric-analysis-of-cross-section-and-panel-data/)
