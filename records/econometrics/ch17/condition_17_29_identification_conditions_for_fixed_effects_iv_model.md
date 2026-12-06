[Econometrics: records](../README.md) / [`ch17`](README.md)

### Condition (17.29 identification conditions for fixed effects IV model)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.28 fixed effects 2SLS model and estimator)

**Regime.** fixed effects linear IV model with l >= k instruments

**Statement.**
Thus for identification of the fixed effects instrumental variables model we need

$$
    𝔼\left[\dot{𝒁} _ {i}^{\prime} \dot{𝒁} _ {i}\right]\gt0 \qquad (17.70)
$$

and

$$
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[\dot{𝒁} _ {i}^{\prime} \dot{𝑿} _ {i}\right]\right)=k . \qquad (17.71)
$$

Condition (17.70) is the same as the condition for identification in fixed effects regression - the instruments must have full variation after the within transformation. Condition (17.71) is analogous to the relevance condition for identification of instrumental variable regression in the cross-section context but applies to the within-transformed instruments and regressors.

**Note (addendum).** Mathematical completion: Well-posedness of (17.70) and (17.71) requires $T \ge 2$ (or $ℙ(T _ {i} \ge 2) \gt 0$ on unbalanced panels under `Definition (17.21 selection indicators and unbalanced within operator)`), $\ell \ge k$ (order condition), and finite second moments $𝔼\Vert 𝒁 _ {i}\Vert^{2} \lt \infty$, $𝔼\Vert 𝑿 _ {i}\Vert^{2} \lt \infty$, and $𝔼\Vert\boldsymbol{\varepsilon} _ {i}\Vert^{2} \lt \infty$ (ensuring $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\dot{𝒁} _ {i}\Vert \lt \infty$, $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert \lt \infty$, and $𝔼\Vert\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert \lt \infty$ by Cauchy–Schwarz). Under strict instrument exogeneity $𝔼[Z _ {is}\varepsilon _ {it}] = 𝟎$ for all $s, t \in \lbrace1, \dots, T\rbrace$ (`Assumption 17.4`.3), within-demeaning (17.68) gives $\dot{𝒀} _ {i} = \dot{𝑿} _ {i}\beta + \dot{\boldsymbol{\varepsilon}} _ {i}$ and hence the ${\ell \times 1}$ population linear system $𝑸 _ {ZX}\beta = 𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝒀} _ {i}]$ where $𝑸 _ {ZX} := 𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝑿} _ {i}] \in ℝ^{\ell \times k}$. Rank condition (17.71) ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$) is **both necessary and sufficient** for unique identification of $\beta$ from $𝔼[\dot{𝒁} _ {i}^{\prime}(\dot{𝒀} _ {i} - \dot{𝑿} _ {i}\beta)] = 𝟎$ (since $𝑸 _ {ZX}(\beta _ {1} - \beta _ {2}) = 𝟎 \iff \beta _ {1} = \beta _ {2}$ iff $\mathop{\mathrm{ker}}\nolimits(𝑸 _ {ZX}) = \lbrace 𝟎\rbrace$), while (17.70) ($𝑸 _ {ZZ} := 𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝒁} _ {i}] \gt 𝟎$) rules out redundant/time-invariant linear combinations of instruments so $𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} \gt 𝟎$ and $\beta = (𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}𝑸 _ {ZX}^{\prime}𝑸 _ {ZZ}^{-1}𝔼[\dot{𝒁} _ {i}^{\prime}\dot{𝒀} _ {i}]$.

**Note.** Section 17.29 Identification with Instrumental Variables. Source passage: Ch_17/Ch_17.md, lines 1480-1492; manuscript p. 632-633.
