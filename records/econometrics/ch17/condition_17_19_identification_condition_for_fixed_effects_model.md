[Econometrics: records](../README.md) / [`ch17`](README.md)

### Condition (17.19 identification condition for fixed effects model)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Regime.** i.i.d. individuals in the fixed effects regression model

**Statement.**
In any given sample the fixed effects estimator is only defined if $\sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}$ is full rank. The population analog (when individuals are i.i.d.) is

$$
    𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]\gt0 . \qquad (17.54)
$$

Equation (17.54) is the identification condition for the fixed effects estimator. It requires that the regressor matrix is full-rank in expectation after application of the within transformation. The regressors cannot contain any variable which does not have time-variation at the individual level nor a set of regressors whose time-variation at the individual level is collinear.

**Note (addendum).** Mathematical completion: Well-posedness of (17.54) $𝑸 _ {T} := 𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] \gt 𝟎$ requires $T \ge 2$ and finite second moments $𝔼\Vert 𝑿 _ {i}\Vert^{2} \lt \infty$ (since $\Vert\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2} = \mathop{\mathrm{tr}}\nolimits(𝑿 _ {i}^{\prime}𝑴 _ {i}𝑿 _ {i}) \le \mathop{\mathrm{tr}}\nolimits(𝑿 _ {i}^{\prime}𝑿 _ {i}) = \Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}^{2}$ guarantees $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert \lt \infty$). Because $c^{\prime}𝑸 _ {T}c = 𝔼[\Vert\dot{𝑿} _ {i}c\Vert^{2}]$ for every $c \in ℝ^{k}$, (17.54) holds if and only if for every $c \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$, $ℙ(\dot{𝑿} _ {i}c = 𝟎) \lt 1$, i.e. with positive probability $X _ {it}^{\prime}c$ is non-constant across $t \in \lbrace1, \dots, T\rbrace$. Combined with (17.17) $𝔼[X _ {is}\varepsilon _ {it}] = 0$ ($\forall s, t$, with $𝔼[\varepsilon _ {it}^{2}] \lt \infty$), (17.22) gives $𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝒀} _ {i}] = 𝑸 _ {T}\beta + 𝔼[\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] = 𝑸 _ {T}\beta$, uniquely identifying $\beta = 𝑸 _ {T}^{-1}𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝒀} _ {i}]$; moreover, under i.i.d. sampling across $i$, `Theorem 6.1` and continuity of the minimum eigenvalue $\lambda _ {\min}$ (`Theorem 6.6`) imply $ℙ(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎) \to 1$ as $N \to \infty$.

**Note.** Section 17.19 Identification in the Fixed Effects Model. Source passage: Ch_17/Ch_17.md, lines 1041-1047; manuscript p. 622.
