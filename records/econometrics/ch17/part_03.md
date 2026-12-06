[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 3 of 12

### Result (17.9 variance comparison of fixed effects and pooled estimators Eq. 17.28)

**Depends on:** Definition (17.4 pooled regression model and estimator), Result (17.9 conditional unbiasedness and variance of fixed effects estimator), Exercise 17.5

**Regime.** fixed effects model with u_i = 0 under strict mean independence (17.18), conditional homoskedasticity (17.25), and serial uncorrelation (17.26)

**Delivers.** Loewner-order inequality V_fe^0 >= V_pool showing efficiency loss from within-demeaning when individual effects are absent

**Statement.**
It is instructive to compare the variances of the fixed-effects and pooled estimators under (17.25)-(17.26) and the assumption that there is no individual-specific effect $u _ {i}=0$. In this case we see that

$$
    𝑽 _ {\mathrm{fe}}^{0}=\sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} \geq \sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}=𝑽 _ {\text {pool }} . \qquad (17.28)
$$

The inequality holds since the demeaned variables $\dot{𝑿} _ {i}$ have reduced variation relative to the original observations $𝑿 _ {i}$. (See Exercise 17.28.) This shows the cost of using fixed effects relative to pooled estimation. The estimation variance increases due to reduced variation in the regressors. This reduction in efficiency is a necessary by-product of the robustness of the estimator to the individual effects $u _ {i}$.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {\varepsilon}^{2}  \qquad (17.25)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i j} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.26)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 17.28.)"

**Note (printed slip).** The pointer '(See Exercise 17.28.)' cites a nonexistent exercise (Chapter 17 ends at Exercise 17.18); Exercise 17.5 asks to show (17.28).

**Note (addendum).** Mathematical completion (omitted proof of Loewner-order variance inequality (17.28)): Assume $u _ {i} \equiv 0$, $\sigma _ {\varepsilon}^{2} \ge 0$, (17.18) and (17.25)–(17.26) conditional on $𝑿$ with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$), and $𝑨 := \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$. Set $𝑩 := \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i}$ and $𝑷 _ {i} := 𝑰 _ {i} - 𝑴 _ {i} = T _ {i}^{-1}𝟏 _ {i}𝟏 _ {i}^{\prime}$. Since each $𝑷 _ {i}$ is symmetric idempotent ($𝑷 _ {i}^{\prime}𝑷 _ {i} = 𝑷 _ {i}$), for every $i = 1, \dots, N$ we have $𝑿 _ {i}^{\prime}𝑿 _ {i} - \dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} = 𝑿 _ {i}^{\prime}(𝑰 _ {i} - 𝑴 _ {i})𝑿 _ {i} = 𝑿 _ {i}^{\prime}𝑷 _ {i}𝑿 _ {i} = (𝑷 _ {i}𝑿 _ {i})^{\prime}(𝑷 _ {i}𝑿 _ {i}) = T _ {i}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \ge 𝟎$. Summing over $i = 1, \dots, N$ gives $𝑩 - 𝑨 = \sum _ {i=1}^{N} T _ {i}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \ge 𝟎$, hence $𝑩 \ge 𝑨 \gt 𝟎$ (so $𝑩$ is automatically symmetric positive definite and invertible). Conjugating $𝑩 - 𝑨 \ge 𝟎$ by the symmetric positive definite square root $𝑨^{-1/2}$ gives $𝑪 := 𝑨^{-1/2}𝑩𝑨^{-1/2} \ge 𝑰 _ {k}$; by the spectral theorem (Horn and Johnson (2012, Corollary 7.7.4(a))), every eigenvalue of $𝑪$ lies in $[1, \infty)$, so every eigenvalue of $𝑪^{-1} = 𝑨^{1/2}𝑩^{-1}𝑨^{1/2}$ lies in $(0, 1]$, giving $𝑰 _ {k} - 𝑨^{1/2}𝑩^{-1}𝑨^{1/2} \ge 𝟎$. Conjugating again by $𝑨^{-1/2}$ yields $𝑨^{-1} - 𝑩^{-1} \ge 𝟎$ (explicitly, by the Woodbury identity with $\overline{𝑿} := 𝑷 _ {𝑫}𝑿$, $𝑨^{-1} - 𝑩^{-1} = 𝑨^{-1}\overline{𝑿}^{\prime}(𝑰 _ {n} + \overline{𝑿}𝑨^{-1}\overline{𝑿}^{\prime})^{-1}\overline{𝑿}𝑨^{-1} \ge 𝟎$), and multiplying by $\sigma _ {\varepsilon}^{2} \ge 0$ establishes (17.28) $𝑽 _ {\mathrm{fe}}^{0} = \sigma _ {\varepsilon}^{2}𝑨^{-1} \ge \sigma _ {\varepsilon}^{2}𝑩^{-1} = 𝑽 _ {\mathrm{pool}}$ (with equality when $\sigma _ {\varepsilon}^{2} \gt 0$ if and only if $\bar{X} _ {i} = 𝟎$ for every $i = 1, \dots, N$).

**Note.** The book defers the proof to Exercise 17.5 (misprinted as Exercise 17.28), which is marked UNVERIFIED (an exercise posed without a solution). Section 17.9 Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 543-549; manuscript p. 612.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dummies.lean#L130-L163)

---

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

---

### Result (17.10 GLS on first-differenced equation equals fixed effects estimator)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.10 first-differencing transformation and differenced estimator)

**Regime.** fixed effects model with serially uncorrelated and homoskedastic idiosyncratic errors across t

**Delivers.** algebraic equality of GLS on the first-differenced equation with the fixed effects estimator and Gauss-Markov efficiency over first-differenced OLS

**Statement.**
What we have shown is that under i.i.d. errors, GLS applied to the first-differenced equation precisely equals the fixed effects estimator. Since the Gauss-Markov theorem shows that GLS has lower variance than least squares, this means that the fixed effects estimator is more efficient than first differencing under the assumption that $\varepsilon _ {i t}$ is i.i.d.

This argument extends to any other transformation which eliminates the fixed effect. GLS applied after such a transformation is equal to the fixed effects estimator and is more efficient than least squares applied after the same transformation under i.i.d. errors. This shows that the fixed effects estimator is Gauss-Markov efficient in the class of estimators which eliminate the fixed effect, under these assumptions.

**Referenced equations:**

$$
    \Delta 𝒀 _ {i}=\Delta 𝑿 _ {i} \beta+\Delta \boldsymbol{\varepsilon} _ {i} . \qquad (17.29)
$$

**Proof.**
When the errors $\varepsilon _ {i t}$ are serially uncorrelated and homoskedastic then the error $\Delta \boldsymbol{\varepsilon} _ {i}=𝑫 _ {i} \boldsymbol{\varepsilon} _ {i}$ in (17.29) has covariance matrix $𝑯 \sigma _ {\varepsilon}^{2}$ where

$$
    𝑯=𝑫 _ {i} 𝑫 _ {i}^{\prime}=\left(\begin{array}{cccc}
    2 & -1 & 0 & 0 \cr
    -1 & 2 & \ddots & 0 \cr
    0 & \ddots & \ddots & -1 \cr
    0 & 0 & -1 & 2
    \end{array}\right) . \qquad (17.31)
$$

We can reduce estimation variance by using GLS. When the errors $\varepsilon _ {i t}$ are i.i.d. (serially uncorrelated and homoskedastic), this is

$$
    \begin{aligned}
    \widetilde{\beta} _ {\Delta} & =\left(\sum _ {i=1}^{N} \Delta 𝑿 _ {i}^{\prime} 𝑯^{-1} \Delta 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \Delta 𝑿 _ {i}^{\prime} 𝑯^{-1} \Delta 𝒀 _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu 𝑫 _ {i}^{\prime}\left(𝑫 _ {i} 𝑫 _ {i}^{\prime}\right)^{-1} 𝑫 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu 𝑫 _ {i}^{\prime}\left(𝑫 _ {i} 𝑫 _ {i}^{\prime}\right)^{-1} 𝑫 _ {i} 𝒀 _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝒀 _ {i}\right)
    \end{aligned}
$$

where $𝑴 _ {i}=𝑫 _ {i}^{\prime}\left(𝑫 _ {i} 𝑫 _ {i}^{\prime}\right)^{-1} 𝑫 _ {i}$. Recall, the matrix $𝑫 _ {i}$ is $\left(T _ {i}-1\right) \times T _ {i}$ with rank $T _ {i}-1$ and is orthogonal to the vector of ones $𝟏 _ {i}$. This means $𝑴 _ {i}$ projects orthogonally to $𝟏 _ {i}$ and thus equals the within transformation matrix. Hence $\widetilde{\beta} _ {\Delta}=\widehat{\beta} _ {\mathrm{fe}}$, the fixed effects estimator!

**Note (addendum).** Mathematical completion (complete proof for $𝑫 _ {i}$ and arbitrary fixed-effect-eliminating transformations): Assume $T _ {i} \ge 2$ for all $i = 1, \dots, N$ (singleton units with $T _ {i} = 1$ carry zero information on $\beta$ after eliminating $u _ {i}$), $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, $\sigma _ {\varepsilon}^{2} \gt 0$, and conditional moments (17.18) and (17.25)–(17.26) given $𝑿$ across mutually uncorrelated individuals. (1) *Invertibility of* $𝑯 _ {i} = 𝑫 _ {i}𝑫 _ {i}^{\prime}$ *and projection identity*: Note that $𝑯$ in (17.31) has dimension $(T _ {i} - 1) \times (T _ {i} - 1)$ (so it depends on $T _ {i}$ in unbalanced panels). If $v \in ℝ^{T _ {i}-1}$ satisfies $𝑫 _ {i}^{\prime}v = 𝟎$, reading the entries $(-v _ {1}, v _ {1} - v _ {2}, \dots, v _ {T _ {i}-2} - v _ {T _ {i}-1}, v _ {T _ {i}-1})^{\prime} = 𝟎$ gives $v = 𝟎$, so $\mathop{\mathrm{rank}}\nolimits(𝑫 _ {i}) = T _ {i} - 1$ and $𝑯 _ {i} = 𝑫 _ {i}𝑫 _ {i}^{\prime} \gt 𝟎$ is invertible (with explicit inverse $(𝑯 _ {i}^{-1}) _ {rs} = \min(r, s) - rs/T _ {i}$ for $1 \le r, s \le T _ {i} - 1$). Setting $𝑷 _ {𝑫 _ {i}^{\prime}} := 𝑫 _ {i}^{\prime}(𝑫 _ {i}𝑫 _ {i}^{\prime})^{-1}𝑫 _ {i}$, $𝑷 _ {𝑫 _ {i}^{\prime}}$ is the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑫 _ {i}^{\prime})$; since $𝑫 _ {i}𝟏 _ {i} = 𝟎$ implies $\mathop{\mathrm{col}}\nolimits(𝑫 _ {i}^{\prime}) \subseteq \mathop{\mathrm{span}}\nolimits(𝟏 _ {i})^{\perp}$ and both subspaces of $ℝ^{T _ {i}}$ have dimension $T _ {i} - 1$, they coincide, proving $𝑷 _ {𝑫 _ {i}^{\prime}} = 𝑰 _ {i} - T _ {i}^{-1}𝟏 _ {i}𝟏 _ {i}^{\prime} = 𝑴 _ {i}$ and $\widetilde{\beta} _ {\Delta} = \widehat{\beta} _ {\mathrm{fe}}$. (2) *Extension to arbitrary invariant linear transformations*: Let $𝑳 _ {i} \in ℝ^{m _ {i} \times T _ {i}}$ be *any* matrix annihilating $u _ {i}$, i.e. $𝑳 _ {i}𝟏 _ {i} = 𝟎$; then $\mathop{\mathrm{col}}\nolimits(𝑳 _ {i}^{\prime}) \subseteq \mathop{\mathrm{span}}\nolimits(𝟏 _ {i})^{\perp} = \mathop{\mathrm{col}}\nolimits(𝑴 _ {i})$. If $\mathop{\mathrm{rank}}\nolimits(𝑳 _ {i}) = T _ {i} - 1$ (maximal invariant rank; if $m _ {i} \gt T _ {i} - 1$, $𝑳 _ {i}𝑳 _ {i}^{\prime}$ is singular and GLS uses the Moore–Penrose pseudoinverse $(𝑳 _ {i}𝑳 _ {i}^{\prime})^{+}$), then $𝑳 _ {i}^{\prime}(𝑳 _ {i}𝑳 _ {i}^{\prime})^{+}𝑳 _ {i} = 𝑷 _ {\mathop{\mathrm{col}}\nolimits(𝑳 _ {i}^{\prime})} = 𝑴 _ {i}$, so GLS on $𝑳 _ {i}𝒀 _ {i} = 𝑳 _ {i}𝑿 _ {i}\beta + 𝑳 _ {i}\boldsymbol{\varepsilon} _ {i}$ equals $\widehat{\beta} _ {\mathrm{fe}}$; and for any linear estimator $\widetilde{\beta} = \sum _ {i=1}^{N}𝑪 _ {i}^{\prime}𝒀 _ {i}$ invariant to $(u _ {1}, \dots, u _ {N})$ ($𝑪 _ {i}^{\prime}𝟏 _ {i} = 𝟎$, hence $𝑪 _ {i} = 𝑴 _ {i}𝑪 _ {i}$) and conditionally unbiased ($\sum _ {i=1}^{N}𝑪 _ {i}^{\prime}\dot{𝑿} _ {i} = 𝑰 _ {k}$), setting $𝑬 _ {i} := 𝑪 _ {i} - \dot{𝑿} _ {i}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$ gives $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}𝑬 _ {i} = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] - 𝑽 _ {\mathrm{fe}}^{0} = \sigma _ {\varepsilon}^{2}\sum _ {i=1}^{N}𝑬 _ {i}^{\prime}𝑬 _ {i} \ge 𝟎$! (Conversely, at the opposite extreme where $\varepsilon _ {it} = \varepsilon _ {i,t-1} + \nu _ {it}$ is a random walk with homoskedastic serially uncorrelated $\nu _ {it}$, $\Delta\varepsilon _ {it} = \nu _ {it}$ is spherical, so `Theorem 4.4` implies $\widehat{\beta} _ {\Delta}$ is BLUE among invariant estimators and dominates $\widehat{\beta} _ {\mathrm{fe}}$.)

**Note.** Proved in the preceding paragraphs by showing that $𝑫 _ i' (𝑫 _ i 𝑫 _ i')^{-1} 𝑫 _ i$ projects orthogonally to $𝟏 _ i$ and therefore equals the within operator $𝑴 _ i$. Section 17.10 Differenced Estimator. Source passage: Ch_17/Ch_17.md, lines 609-611; proof lines 586-607; manuscript p. 613.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FirstDifferences.lean#L74-L142). Also: [`result_17_10_gls_first_differenced_equation_panel`](../../../lean/Hansen_METRICS/Ch17/FirstDifferences.lean#L144-L190)

---

### Definition (17.11 dummy variable estimator)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators)

**Statement.**
Now consider the error-component model with regressors, which can be written as

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+d _ {i}^{\prime} u+\varepsilon _ {i t} \qquad (17.33)
$$

since $u _ {i}=d _ {i}^{\prime} u$ as discussed above. In matrix notation

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.34)
$$

We consider estimation of ( $\beta, u$ ) by least squares and write the estimates as $𝒀=𝑿 \widehat{\beta}+𝑫 \widehat{u}+\widehat{\boldsymbol{\varepsilon}}$. We call this the **dummy variable estimator** of the fixed effects model.

**Note (addendum).** Mathematical completion: Unique existence of the joint OLS estimator $(\widehat{\beta}, \widehat{u})$ in (17.34) $𝒀 = 𝑿\beta + 𝑫u + \boldsymbol{\varepsilon}$ requires the $n \times (k + N)$ partitioned design matrix $𝑾 := [𝑿, 𝑫]$ to have full column rank $k + N$. Since $𝑫 = \mathop{\mathrm{diag}}\nolimits(𝟏 _ {T _ {1}}, \dots, 𝟏 _ {T _ {N}})$ satisfies $𝑫^{\prime}𝑫 = \mathop{\mathrm{diag}}\nolimits(T _ {1}, \dots, T _ {N}) \gt 𝟎$ whenever $T _ {i} \ge 1$ for all $i = 1, \dots, N$, the block determinant / Schur complement formula $\det(𝑾^{\prime}𝑾) = \det(𝑫^{\prime}𝑫)\det(𝑿^{\prime}𝑴 _ {𝑫}𝑿) = (\prod _ {i=1}^{N} T _ {i})\det(\dot{𝑿}^{\prime}\dot{𝑿})$ (Horn and Johnson (2012, Section 0.8.5)) shows that $\mathop{\mathrm{rank}}\nolimits([𝑿, 𝑫]) = k + N$ if and only if $T _ {i} \ge 1$ for every $i = 1, \dots, N$ and $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$ (which excludes any constant intercept column in $𝑿$, since $𝑫𝟏 _ {N} = 𝟏 _ {n}$, and requires $n - N \ge k$). Note that a singleton unit with $T _ {i} = 1$ *is* permitted in (17.34): its individual dummy $d _ {i}$ fits $Y _ {i1}$ with zero residual ($\widehat{u} _ {i} = Y _ {i1} - X _ {i1}^{\prime}\widehat{\beta}$, $\widehat{\varepsilon} _ {i1} = 0$) while contributing $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} = 𝟎$ to $\widehat{\beta}$.

**Note.** Section 17.11 Dummy Variables Regression. Source passage: Ch_17/Ch_17.md, lines 646-658; manuscript p. 614.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Theorem 17.1

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator), Definition (17.11 dummy variable estimator), Theorem 3.5

**Regime.** deterministic sample algebra for linear panel regression with full-rank demeaned regressor matrix

**Delivers.** exact algebraic equality of slope estimates and residuals between the fixed effects (within) estimator and the individual dummy variable OLS estimator

**Statement.**
**Theorem 17.1** The fixed effects estimator of $\beta$ algebraically equals the dummy variable estimator of $\beta$. The two estimators have the same residuals.

**Referenced equations:**

$$
    𝑴 _ {𝑫} 𝒀=\dot{𝒀}=\left(\begin{array}{c}
    \dot{𝒀} _ {1} \cr
    \vdots \cr
    \dot{𝒀} _ {N}
    \end{array}\right), \quad 𝑴 _ {𝑫} 𝑿=\dot{𝑿}=\left(\begin{array}{c}
    \dot{𝑿} _ {1} \cr
    \vdots \cr
    \dot{𝑿} _ {N}
    \end{array}\right) . \qquad (17.19)
$$

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.34)
$$

**Proof.**
To see this start with the error-component model without a regressor:

$$
    Y _ {i t}=u _ {i}+\varepsilon _ {i t} . \qquad (17.32)
$$

Consider least squares estimation of the vector of fixed effects $u=\left(u _ {1}, \ldots, u _ {N}\right)^{\prime}$. Since each fixed effect $u _ {i}$ is an individual-specific mean and the least squares estimate of the intercept is the sample mean it follows that the least squares estimate of $u _ {i}$ is $\widehat{u} _ {i}=\bar{Y} _ {i}$. The least squares residual is then $\widehat{\varepsilon} _ {i t}=Y _ {i t}-\bar{Y} _ {i}=$ $\dot{Y} _ {i t}$, the within transformation.

If you would prefer an algebraic argument, let $d _ {i}$ be a vector of $N$ dummy variables where the $i^{t h}$ element indicates the $i^{\text {th }}$ individual. Thus the $i^{\text {th }}$ element of $d _ {i}$ is 1 and the remaining elements are zero. Notice that $u _ {i}=d _ {i}^{\prime} u$ and (17.32) equals $Y _ {i t}=d _ {i}^{\prime} u+\varepsilon _ {i t}$. This is a regression with the regressors $d _ {i}$ and coefficients $u$. We can also write this in vector notation at the level of the individual as $𝒀 _ {i}=𝟏 _ {i} d _ {i}^{\prime} u+\boldsymbol{\varepsilon} _ {i}$ or using full matrix notation as $𝒀=𝑫 u+\boldsymbol{\varepsilon}$ where $𝑫=\mathop{\mathrm{diag}}\nolimits\left\lbrace 𝟏 _ {T _ {1}}, \ldots, 𝟏 _ {T _ {N}}\right\rbrace$.

The least squares estimate of $u$ is

$$
    \begin{aligned}
    \widehat{𝒖} & =\left(𝑫^{\prime} 𝑫\right)^{-1}\left(𝑫^{\prime} 𝒀\right) \cr
    & =\mathop{\mathrm{diag}}\nolimits\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1}\left\lbrace 𝟏 _ {i}^{\prime} 𝒀 _ {i}\right\rbrace _ {i=1, \ldots, n} \cr
    & =\left\lbrace\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime} 𝒀 _ {i}\right\rbrace _ {i=1, \ldots, n} \cr
    & =\left\lbrace\bar{Y} _ {i}\right\rbrace _ {i=1, \ldots, n} .
    \end{aligned}
$$

The least squares residuals are

$$
    \widehat{\boldsymbol{\varepsilon}}=\left(𝑰 _ {n}-𝑫\left(𝑫^{\prime} 𝑫\right)^{-1} 𝑫^{\prime}\right) 𝒀=\dot{𝒀}
$$

as shown in (17.19). Thus the least squares residuals from the simple error-component model are the within transformed variables.

By the Frisch-Waugh-Lovell Theorem (Theorem 3.5) the dummy variable estimator $\widehat{\beta}$ and residuals $\widehat{\boldsymbol{\varepsilon}}$ may be obtained by the least squares regression of the residuals from the regression of $𝒀$ on $𝑫$ on the residuals from the regression of $𝑿$ on $𝑫$. We learned above that the residuals from the regression on $𝑫$ are the within transformations. Thus the dummy variable estimator $\widehat{\beta}$ and residuals $\widehat{\boldsymbol{\varepsilon}}$ may be obtained from least squares regression of the within transformed $\dot{𝒀}$ on the within transformed $\dot{𝑿}$. This is exactly the fixed effects estimator $\widehat{\beta} _ {\mathrm{fe}}$. Thus the dummy variable and fixed effects estimators of $\beta$ are identical.

**Note (printed slip).** In the proof's display for the dummy-regression intercept vector $\widehat{𝒖}$, the index subscript is printed three times as $i = 1, \ldots, n$; read $i = 1, \ldots, N$.

**Note (addendum).** Mathematical completion (complete FWL and partitioned normal-equations proof): Assume $T _ {i} \ge 1$ for all $i = 1, \dots, N$ and $\dot{𝑿}^{\prime}\dot{𝑿} = 𝑿^{\prime}𝑴 _ {𝑫}𝑿 \gt 𝟎$, so $[𝑿, 𝑫]^{\prime}[𝑿, 𝑫] \gt 𝟎$ (`Definition (17.11 dummy variable estimator)`). In (17.34) $𝒀 = 𝑿\beta + 𝑫u + \boldsymbol{\varepsilon}$, the OLS normal equations for $(\widehat{\beta}, \widehat{u})$ are (i) $𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta} - 𝑫\widehat{u}) = 𝟎$ and (ii) $𝑫^{\prime}(𝒀 - 𝑿\widehat{\beta} - 𝑫\widehat{u}) = 𝟎$. Since $𝑫^{\prime}𝑫 = \mathop{\mathrm{diag}}\nolimits(T _ {1}, \dots, T _ {N}) \gt 𝟎$ (reading $i = 1, \dots, N$ in the proof's display for $\widehat{𝒖}$), solving (ii) for $\widehat{u}$ yields $\widehat{u} = (𝑫^{\prime}𝑫)^{-1}𝑫^{\prime}(𝒀 - 𝑿\widehat{\beta}) = (\bar{Y} _ {i} - \bar{X} _ {i}^{\prime}\widehat{\beta}) _ {i=1}^{N}$. Substituting $𝑫\widehat{u} = 𝑫(𝑫^{\prime}𝑫)^{-1}𝑫^{\prime}(𝒀 - 𝑿\widehat{\beta}) = (𝑰 _ {n} - 𝑴 _ {𝑫})(𝒀 - 𝑿\widehat{\beta})$ into the residual vector gives $\widehat{\boldsymbol{\varepsilon}} = 𝒀 - 𝑿\widehat{\beta} - 𝑫\widehat{u} = 𝑴 _ {𝑫}(𝒀 - 𝑿\widehat{\beta}) = \dot{𝒀} - \dot{𝑿}\widehat{\beta}$, and substituting this into (i) using symmetry and idempotence $𝑴 _ {𝑫}^{\prime}𝑴 _ {𝑫} = 𝑴 _ {𝑫}$ yields $(𝑿^{\prime}𝑴 _ {𝑫}𝑿)\widehat{\beta} = 𝑿^{\prime}𝑴 _ {𝑫}𝒀$, i.e. $\widehat{\beta} = (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿}^{\prime}\dot{𝒀} = \widehat{\beta} _ {\mathrm{fe}}$ and $\widehat{\boldsymbol{\varepsilon}} = \dot{𝒀} - \dot{𝑿}\widehat{\beta} _ {\mathrm{fe}}$ (`Theorem 3.5`), matching (17.23) entry-by-entry.

**Note.** Proved in the paragraphs preceding the theorem statement: first showing that regressing on the individual dummies yields the within-transformed variables, and then applying the Frisch-Waugh-Lovell Theorem (Theorem 3.5) to (17.34). Section 17.11 Dummy Variables Regression. Source passage: Ch_17/Ch_17.md, lines 664-664; proof lines 617-644, 660-660; manuscript p. 614.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dummies.lean#L72-L97)

---

### Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
First consider estimation of the classical covariance matrix $𝑽 _ {\mathrm{fe}}^{0}$ as defined in (17.27). This is

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{0}=\widehat{\sigma} _ {\varepsilon}^{2}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \qquad (17.36)
$$

with

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

The classical covariance matrix estimator (17.36) for the fixed effects estimator is valid when the errors $\varepsilon _ {i t}$ are homoskedastic and serially uncorrelated but is invalid otherwise. A covariance matrix estimator which allows $\varepsilon _ {i t}$ to be heteroskedastic and serially correlated across $t$ is the cluster-robust covariance matrix estimator, clustered by individual

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝑿} _ {i}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \qquad (17.38)
$$

where $\widehat{\boldsymbol{\varepsilon}} _ {i}$ as the fixed effects residuals as defined in (17.23). (17.38) was first proposed by Arellano (1987). As in (4.55) $\widehat{𝑽} _ {\text {fe }}^{\text {cluster }}$ can be multiplied by a degree-of-freedom adjustment. The adjustment recommended by the theory of C. Hansen (2007) is

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{\text {cluster }}=\left(\frac{N}{N-1}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝑿} _ {i}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \qquad (17.39)
$$

and that corresponding to (4.55) is

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{\text {cluster }}=\left(\frac{n-1}{n-N-k}\right)\left(\frac{N}{N-1}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝑿} _ {i}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} . \qquad (17.40)
$$

These estimators are convenient because they are simple to apply and allow for unbalanced panels.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}=a _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{\Omega} _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.55)
$$

$$
    \begin{aligned}
    \widehat{\varepsilon} _ {i t} & =\dot{Y} _ {i t}-\dot{X} _ {i t}^{\prime} \widehat{\beta} _ {\mathrm{fe}} \cr
    \widehat{\boldsymbol{\varepsilon}} _ {i} & =\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \widehat{\beta} _ {\mathrm{fe}} . \qquad (17.23)
    \end{aligned}
$$

$$
    𝑽 _ {\mathrm{fe}}^{0}=\sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.27)
$$

**Note (printed slip).** In equation (17.37), both sums over individuals $i$ print upper summation limit $n$ instead of $N$.

**Note (addendum).** Mathematical completion: (1) *Degrees of freedom and Neyman–Scott incidental-parameters bias*: Well-posedness of (17.37) (reading upper limit $N$ in both sums) requires $n - N - k = \sum _ {i=1}^{N}(T _ {i} - 1) - k \gt 0$ and $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$. Dividing by $n - N - k$ rather than $n$ or $n - k$ is essential even asymptotically as $N \to \infty$ with $T$ fixed: in a balanced panel under Gaussian errors, the joint maximum likelihood estimator of $\sigma _ {\varepsilon}^{2}$ in (17.34) is $\widehat{\sigma} _ {\varepsilon,\mathrm{MLE}}^{2} = (NT)^{-1}\sum _ {i=1}^{N}\sum _ {t=1}^{T}\widehat{\varepsilon} _ {it}^{2} = \frac{NT - N - k}{NT}\widehat{\sigma} _ {\varepsilon}^{2} \xrightarrow{p} \frac{T - 1}{T}\sigma _ {\varepsilon}^{2} \ne \sigma _ {\varepsilon}^{2}$ (Neyman and Scott (1948)), underestimating $\sigma _ {\varepsilon}^{2}$ by $50{\char"25}$ at $T = 2$ and $33{\char"25}$ at $T = 3$ because estimating $N$ incidental parameters $u _ {i}$ consumes $N$ degrees of freedom (${1}/T$ of the sample!). (2) *Cluster-robust asymptotics and nested-FE adjustment*: Under `Assumption 17.2` or `Assumption 17.3` (or non-identically distributed independent clusters with $\max _ {i \le N} T _ {i}^{2}/n \to 0$ and uniform moments of some order $2s \gt 4$; Arellano (1987); Hansen (2007, Theorem 1); Hansen and Lee (2019, Theorem 9)), $N\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}}$ in (17.38) and (17.39) satisfies $N\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}} \xrightarrow{p} 𝑽 _ {\beta} = 𝑸 _ {T}^{-1}\boldsymbol{\Omega} _ {T}𝑸 _ {T}^{-1}$ as $N \to \infty$ for fixed $T \ge 2$ (requiring $N \ge k + 1$ for potential nonsingularity, since $\mathop{\mathrm{rank}}\nolimits(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i}\widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime}\dot{𝑿} _ {i}) \le \min(k, N){}$). By contrast, (17.40) converges in probability after $N$-scaling to $\frac{\bar{T}}{\bar{T} - 1}𝑽 _ {\beta}$ for fixed $T _ {i}$ (inconsistent by a factor of ${2}$ when $T = 2$!), because it treats the $N$ individual fixed effects as global parameters rather than parameters nested within individual clusters (Cameron, Gelbach and Miller (2011, Section 2.3); Stata's `xtreg, fe vce(cluster id)` and `reghdfe` omit $N$ from the degrees-of-freedom denominator so $a _ {n} = \frac{n - 1}{n - k}\frac{N}{N - 1} \to 1$).

**Note.** Section 17.12 Fixed Effects Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 684-694, 700-718; manuscript p. 615-616.

**Note (references).** (1) Arellano, Manuel (1987): “Computing standard errors for robust within-groups estimators,” *Oxford Bulletin of Economics and Statistics*, 49, 431-434. · [DOI 10.1111/j.1468-0084.1987.mp49004006.x](https://doi.org/10.1111/j.1468-0084.1987.mp49004006.x) (2) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (3) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (4) Hansen, Christian B. (2007): “Asymptotic properties of a robust variance matrix estimator for panel data when *T* is large,” *Journal of Econometrics*, 141, 597-620. · [DOI 10.1016/j.jeconom.2006.10.009](https://doi.org/10.1016/j.jeconom.2006.10.009) (5) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)

---

[Previous part](part_02.md) · [Next part](part_04.md)
