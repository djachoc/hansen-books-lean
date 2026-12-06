[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.21 case deletion and fitted values)

**Depends on:** Theorem 3.7, Definition (3.19 leverage value), Definition (3.20 leave-one-out prediction and residual)

**Regime.** Deterministic full-sample and leave-one-out regressions for which the displayed inverses exist.

**Delivers.** The individual change in the fitted outcome equals leverage times the leave-one-out prediction error.

**Statement.**
Observation $i$ is influential for the predicted value if $\left\vert h _ {i i} \widetilde{e} _ {i}\right\vert$ is large, which requires that both $h _ {i i}$ and $\left\vert\widetilde{e} _ {i}\right\vert$ are large.

**Referenced equations:**

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (3.43)
$$

**Proof.**
From (3.43) we know that

$$
    \widehat{\beta}-\widehat{\beta} _ {(-i)}=\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} . \qquad (3.48)
$$

By direct calculation of this quantity for each observation $i$, we can directly discover if a specific observation $i$ is influential for a coefficient estimate of interest.

For a general assessment, we can focus on the predicted values. The difference between the full-sample and leave-one-out predicted values is

$$
    \widehat{Y} _ {i}-\widetilde{Y} _ {i}=X _ {i}^{\prime} \widehat{\beta}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i}=h _ {i i} \widetilde{e} _ {i}
$$

which is a simple function of the leverage values $h _ {i i}$ and prediction errors $\widetilde{e} _ {i}$.

**Note (addendum).** Mathematical completion: Assume $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$. Substituting (3.44) into (3.48) and the fitted-value shift expresses both diagnostics purely in terms of full-sample quantities: $\widehat{\beta} - \widehat{\beta} _ {(-i)} = (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}\widehat{e} _ {i}$ and $\widehat{Y} _ {i} - \widetilde{Y} _ {i} = \widetilde{e} _ {i} - \widehat{e} _ {i} = h _ {ii}\widetilde{e} _ {i} = \frac{h _ {ii}}{1 - h _ {ii}}\widehat{e} _ {i}$. Across the entire sample vector, deleting observation $i$ shifts the fitted vector by $\widehat{𝒀} - 𝑿\widehat{\beta} _ {(-i)} = 𝑿(\widehat{\beta} - \widehat{\beta} _ {(-i)}) = (𝑷s _ {i})\widetilde{e} _ {i}$, whose squared Euclidean norm is $\Vert\widehat{𝒀} - 𝑿\widehat{\beta} _ {(-i)}\Vert _ {2}^{2} = s _ {i}^{\prime}𝑷^{2}s _ {i}\widetilde{e} _ {i}^{2} = h _ {ii}\widetilde{e} _ {i}^{2} = \frac{h _ {ii}}{(1 - h _ {ii})^{2}}\widehat{e} _ {i}^{2}$ (proportional to Cook's distance). Note also that because $h _ {ii} \in [0, 1)$ is bounded whereas $\vert\widetilde{e} _ {i}\vert \in [0, \infty)$ is unbounded, $\vert h _ {ii}\widetilde{e} _ {i}\vert$ vanishes whenever $h _ {i i} = 0$ or $\widetilde{e} _ {i} = 0$, and is large whenever $h _ {ii} \gt 0$ and $\vert\widetilde{e} _ {i}\vert \gg 1/h _ {ii}$.

**Note.** Section 3.21 subtracts the deleted coefficient and premultiplies by the observation's regressor. Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1198-1198; proof lines 1180-1184, 1186-1186, 1191-1197; manuscript p. 85.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1572-L1589)
