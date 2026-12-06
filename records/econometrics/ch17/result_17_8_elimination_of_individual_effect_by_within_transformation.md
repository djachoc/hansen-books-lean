[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.8 elimination of individual effect by within transformation)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators)

**Regime.** deterministic algebraic transformation of the one-way error component model (17.15)-(17.16)

**Delivers.** within-transformed equations (17.21)-(17.22) eliminating u_i and all time-invariant regressors

**Statement.**
The equation (17.21) is a linear equation in the transformed (demeaned) variables. As desired the individual effect $u _ {i}$ has been eliminated. Consequently estimators constructed from (17.21) (or equivalently (17.22)) will be invariant to the values of $u _ {i}$. This means that the the endogeneity bias described in the previous section will be eliminated.

Another consequence, however, is that all time-invariant regressors are also eliminated. That is, if the original model (17.15) had included any regressors $X _ {i t}=X _ {i}$ which are constant over time for each individual then for these regressors the demeaned values are identically 0. What this means is that if equation (17.21) is used to estimate $\beta$ it will be impossible to estimate (or identify) a coefficient on any regressor which is time invariant. This is not a consequence of the estimation method but rather a consequence of the model assumptions. In other words, if the individual effect $u _ {i}$ has no known structure then it is impossible to disentangle the effect of any time-invariant regressor $X _ {i}$. The two have observationally equivalent effects and cannot be separately identified.

**Referenced equations:**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} \qquad (17.15)
$$

$$
    𝒀 _ {i}=𝑿 _ {i} \beta+𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i} . \qquad (17.16)
$$

**Proof.**
Now apply these operations to equation (17.15). Taking individual-specific averages we obtain

$$
    \bar{Y} _ {i}=\bar{X} _ {i}^{\prime} \beta+u _ {i}+\bar{\varepsilon} _ {i} \qquad (17.20)
$$

where $\bar{\varepsilon} _ {i}=\frac{1}{T _ {i}} \sum _ {t \in S _ {i}} \varepsilon _ {i t}$. Subtracting from (17.15) we obtain

$$
    \dot{Y} _ {i t}=\dot{X} _ {i t}^{\prime} \beta+\dot{\varepsilon} _ {i t} \qquad (17.21)
$$

where $\dot{\varepsilon} _ {i t}=\varepsilon _ {i t}-\bar{\varepsilon} _ {i t}$. The individual effect $u _ {i}$ has been eliminated!

We can alternatively write this in vector notation. Applying the demeaning operator $𝑴 _ {i}$ to (17.16) we obtain

$$
    \dot{𝒀} _ {i}=\dot{𝑿} _ {i} \beta+\dot{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.22)
$$

The individual-effect $u _ {i}$ is eliminated because $𝑴 _ {i} 𝟏 _ {i}=0$. Equation (17.22) is a vector version of (17.21).

**Note (printed slip).** After equation (17.21), the definition of the demeaned error prints $\dot{\varepsilon} _ {i t} = \varepsilon _ {i t} - \bar{\varepsilon} _ {i t}$; read $\bar{\varepsilon} _ {i}$ for $\bar{\varepsilon} _ {i t}$.

**Note (addendum).** Mathematical completion (observational equivalence and invariance proof): In (17.16) $𝒀 _ {i} = 𝑿 _ {i}\beta + 𝟏 _ {i}u _ {i} + \boldsymbol{\varepsilon} _ {i}$ ($T _ {i} \ge 1$), $𝟏 _ {i}^{\prime}𝟏 _ {i} = T _ {i}$ gives $𝑴 _ {i}𝟏 _ {i} = 𝟏 _ {i} - 𝟏 _ {i}T _ {i}^{-1}T _ {i} = 𝟎$, so $\dot{𝒀} _ {i} = 𝑴 _ {i}𝒀 _ {i} = \dot{𝑿} _ {i}\beta + \dot{\boldsymbol{\varepsilon}} _ {i}$ (reading $\dot{\varepsilon} _ {it} = \varepsilon _ {it} - \bar{\varepsilon} _ {i}$ in (17.21)) holds point-by-point for every realization of $(u _ {1}, \dots, u _ {N}) \in ℝ^{N}$ without any moment or measurability assumption on $u _ {i}$. To formalize the non-identification of time-invariant regressors, partition $X _ {it} = (X _ {1,it}^{\prime}, X _ {2,i}^{\prime})^{\prime}$ and $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime}$ where $X _ {2,i} \in ℝ^{k _ {2}}$ ($k _ {2} \ge 1$) is constant across $t \in S _ {i}$: for every $\delta \in ℝ^{k _ {2}}$, replacing $(\beta _ {2}, u _ {i})$ by $(\widetilde{\beta} _ {2}, \widetilde{u} _ {i}) := (\beta _ {2} + \delta, u _ {i} - X _ {2,i}^{\prime}\delta)$ leaves $X _ {1,it}^{\prime}\beta _ {1} + X _ {2,i}^{\prime}\beta _ {2} + u _ {i} + \varepsilon _ {it}$ *pointwise identical* across all $(i, t)$ while preserving every restriction on $\boldsymbol{\varepsilon} _ {i}$ ((17.17) or (17.18)) whenever the joint distribution of $(u _ {i}, X _ {i})$ is unrestricted, proving that $\beta _ {2}$ is distributionally unidentified.

**Note.** Derived in the preceding paragraphs by subtracting the individual-mean equation (17.20) from (17.15) and applying the idempotent annihilator $𝑴 _ i$ to (17.16). Section 17.8 Within Transformation. Source passage: Ch_17/Ch_17.md, lines 459-461; proof lines 437-457; manuscript p. 610-611.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Within.lean#L54-L62)
