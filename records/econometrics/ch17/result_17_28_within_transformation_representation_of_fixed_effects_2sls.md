[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.28 within-transformation representation of fixed effects 2SLS)

**Depends on:** Theorem 17.1, Definition (17.28 fixed effects 2SLS model and estimator)

**Regime.** deterministic sample algebra for panel 2SLS of Y on (X, D) using instruments (Z, D)

**Delivers.** algebraic equivalence between dummy-variable 2SLS on (17.69) and 2SLS applied to the within-transformed variables (\dot{Y}, \dot{X}, \dot{Z})

**Statement.**

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(\dot{𝑿}^{\prime} \dot{𝒁}\left(\dot{𝒁}^{\prime} \dot{𝒁}\right)^{-1} \dot{𝒁}^{\prime} \dot{𝑿}\right)^{-1}\left(\dot{𝑿}^{\prime} \dot{𝒁}\left(\dot{𝒁}^{\prime} \dot{𝒁}\right)^{-1} \dot{𝒁}^{\prime} \dot{𝒀}\right) .
$$

This is convenient. It shows that the 2SLS estimator for the fixed effects model can be calculated by applying 2SLS to the within-transformed $Y _ {i t}, X _ {i t}$, and $Z _ {i t}$. The 2SLS residuals are $\widehat{𝒆}=\dot{𝒀}-\dot{𝑿} \widehat{\beta} _ {2 \text { sls }}$.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {1}\right) . \qquad (12.32)
    \end{aligned}
$$

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.68)
$$

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.69)
$$

**Proof.**
Theorem 17.1 shows that the fixed effects estimator for $\beta$ can be calculated by least squares estimation of (17.69). Thus the dummies $𝑫$ should be viewed as included exogenous variables.

Since the dimension of $𝑫$ can be excessively large, as discussed in Section 17.11, it is advisable to use residual regression to compute the 2SLS estimator as we now describe.

In Section 12.12, we described several alternative representations for the 2SLS estimator. The fifth (equation (12.32)) shows that the 2SLS estimator for $\beta$ equals

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(𝑿^{\prime} 𝑴 _ {𝑫} 𝒁\left(𝒁^{\prime} 𝑴 _ {𝑫} 𝒁\right)^{-1} 𝒁^{\prime} 𝑴 _ {𝑫} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑴 _ {𝑫} 𝒁\left(𝒁^{\prime} 𝑴 _ {𝑫} 𝒁\right)^{-1} 𝒁^{\prime} 𝑴 _ {𝑫} 𝒀\right)
$$

where $𝑴 _ {𝑫}=𝑰 _ {n}-𝑫\left(𝑫^{\prime} 𝑫\right)^{-1} 𝑫^{\prime}$. The latter is the matrix within operator, thus $𝑴 _ {𝑫} 𝒀=\dot{𝒀}, 𝑴 _ {𝑫} 𝑿=\dot{𝑿}$, and $𝑴 _ {𝑫} 𝒁=\dot{𝒁}$. It follows that the 2SLS estimator is

**Note (addendum).** Mathematical completion (self-contained verification of partitioned 2SLS projection (12.32) and residual identity): Assume $T _ {i} \ge 1$ for all $i = 1, \dots, N$, $\dot{𝒁}^{\prime}\dot{𝒁} = 𝒁^{\prime}𝑴 _ {𝑫}𝒁 \gt 𝟎$, and $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$ ($\ell \ge k$, $n - N \ge \ell$). Let $\overline{𝒁} := [𝒁, 𝑫] \in ℝ^{n \times (\ell + N)}$. Because $𝑫^{\prime}𝑫 = \mathop{\mathrm{diag}}\nolimits(T _ {1}, \dots, T _ {N}) \gt 𝟎$ and the Schur complement is $𝒁^{\prime}𝑴 _ {𝑫}𝒁 = \dot{𝒁}^{\prime}\dot{𝒁} \gt 𝟎$, $\overline{𝒁}$ has full column rank $\ell + N$, and decomposing $\mathop{\mathrm{col}}\nolimits([𝒁, 𝑫]) = \mathop{\mathrm{col}}\nolimits(𝑫) \oplus \mathop{\mathrm{col}}\nolimits(𝑴 _ {𝑫}𝒁) = \mathop{\mathrm{col}}\nolimits(𝑫) \oplus \mathop{\mathrm{col}}\nolimits(\dot{𝒁})$ into orthogonal subspaces ($𝑫^{\prime}\dot{𝒁} = 𝑫^{\prime}𝑴 _ {𝑫}𝒁 = 𝟎$) gives the orthogonal projection decomposition $𝑷 _ {[𝒁, 𝑫]} = 𝑷 _ {𝑫} + 𝑷 _ {\dot{𝒁}}$ where $𝑷 _ {𝑫} = 𝑫(𝑫^{\prime}𝑫)^{-1}𝑫^{\prime}$ and $𝑷 _ {\dot{𝒁}} = \dot{𝒁}(\dot{𝒁}^{\prime}\dot{𝒁})^{-1}\dot{𝒁}^{\prime}$. In Stage 1 of 2SLS on (17.69), projecting $[𝑿, 𝑫]$ onto $\mathop{\mathrm{col}}\nolimits([𝒁, 𝑫])$ gives $[\widehat{𝑿}, 𝑫]$ with $\widehat{𝑿} = 𝑷 _ {[𝒁, 𝑫]}𝑿 = 𝑷 _ {𝑫}𝑿 + 𝑷 _ {\dot{𝒁}}𝑿$. In Stage 2, OLS of $𝒀$ on $[\widehat{𝑿}, 𝑫]$ partials out $𝑫$ via `Theorem 3.5`: since $𝑴 _ {𝑫}𝑷 _ {𝑫} = 𝟎$ and $𝑴 _ {𝑫}𝑷 _ {\dot{𝒁}} = 𝑷 _ {\dot{𝒁}}$ (as $\dot{𝒁} = 𝑴 _ {𝑫}𝒁$), we obtain $𝑴 _ {𝑫}\widehat{𝑿} = 𝑷 _ {\dot{𝒁}}𝑿 = 𝑷 _ {\dot{𝒁}}\dot{𝑿}$. Because $𝑷 _ {\dot{𝒁}}$ is symmetric idempotent, $(𝑴 _ {𝑫}\widehat{𝑿})^{\prime}(𝑴 _ {𝑫}\widehat{𝑿}) = \dot{𝑿}^{\prime}𝑷 _ {\dot{𝒁}}\dot{𝑿} = \dot{𝑿}^{\prime}\dot{𝒁}(\dot{𝒁}^{\prime}\dot{𝒁})^{-1}\dot{𝒁}^{\prime}\dot{𝑿} \gt 𝟎$ (by $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$ and $\dot{𝒁}^{\prime}\dot{𝒁} \gt 𝟎$) and $(𝑴 _ {𝑫}\widehat{𝑿})^{\prime}𝑴 _ {𝑫}𝒀 = \dot{𝑿}^{\prime}𝑷 _ {\dot{𝒁}}\dot{𝒀}$, establishing the displayed formula for $\widehat{\beta} _ {2\mathrm{sls}}$, the estimated individual effects $\widehat{u} = (𝑫^{\prime}𝑫)^{-1}𝑫^{\prime}(𝒀 - 𝑿\widehat{\beta} _ {2\mathrm{sls}})$ (using actual $𝑿$, not $\widehat{𝑿}$, in structural 2SLS residuals; Section 12.11), and the exact residual equality $𝒀 - 𝑿\widehat{\beta} _ {2\mathrm{sls}} - 𝑫\widehat{u} = 𝑴 _ {𝑫}(𝒀 - 𝑿\widehat{\beta} _ {2\mathrm{sls}}) = \dot{𝒀} - \dot{𝑿}\widehat{\beta} _ {2\mathrm{sls}} = \widehat{𝒆}$. When $\ell = k$ (just-identified), $\dot{𝒁}^{\prime}\dot{𝑿} \in ℝ^{k \times k}$ is invertible and $\widehat{\beta} _ {2\mathrm{sls}}$ collapses to $\widehat{\beta} _ {\mathrm{iv}} = (\dot{𝒁}^{\prime}\dot{𝑿})^{-1}\dot{𝒁}^{\prime}\dot{𝒀}$ (`Result (12.12 reduction of 2SLS to IV under just-identification)`).

**Note.** Derived in the preceding paragraphs by applying the partitioned 2SLS residual-regression representation (12.32) with annihilator $𝑴 _ {𝑫}$. Section 17.28 Instrumental Variables. Source passage: Ch_17/Ch_17.md, lines 1450-1454; proof lines 1436-1436, 1440-1448; manuscript p. 631-632.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/WithinIV.lean#L109-L223)
