[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.15

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.24 group James-Stein estimator), Theorem 28.12, Theorem 28.13

**Regime.** Exact finite-sample normal estimator $\widehat{\theta}\sim\mathrm{N}(\theta,𝑽)$ partitioned into $G$ blocks with $K _ g\gt2$ for all $g=1,\ldots,G$, under separable block-diagonal weight matrix $𝑾=\mathop{\mathrm{diag}}\nolimits(𝑽 _ 1^{-1},\ldots,𝑽 _ G^{-1})$; inherited: Theorem 28.12.

**Delivers.** Strict uniform WMSE dominance $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ of the group James-Stein estimator over $\widehat{\theta}$.

**Statement.**
**Theorem 28.15** Under the assumptions of Theorem 28.12, if WMSE is defined with respect to $𝑾=\mathop{\mathrm{diag}}\nolimits\left(𝑽 _ {1}^{-1}, \ldots, 𝑽 _ {G}^{-1}\right)$ and $K _ {g}\gt2$ for all $g=1, \ldots, G$ then

$$
    \text { wmse }[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] .
$$

**Proof.**
The proof is a simple extension of the classical James-Stein theory. The block diagonal structure of $𝑾$ means that the WMSE is the sum of the WMSE of each group. The classical James-Stein theory can be applied to each group finding that the WMSE is reduced by shrinkage group-by-group. Thus the total WMSE is reduced by shrinkage.

**Note (addendum).** Mathematical completion: Assume $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, $G \ge 1$, $\sum _ {g=1}^{G}K _ {g} = K$ with $K _ {g} \gt 2$ for every $g = 1, \dots, G$, and $𝑾 = \mathop{\mathrm{diag}}\nolimits(𝑽 _ {1}^{-1}, \dots, 𝑽 _ {G}^{-1})$. Crucially, mutual independence of $\widehat{\theta} _ {1}, \dots, \widehat{\theta} _ {G}$ across groups is *not* required: even when off-diagonal covariance blocks $𝑽 _ {gh} = \mathop{\mathrm{cov}}\nolimits(\widehat{\theta} _ {g}, \widehat{\theta} _ {h})$ ($g \ne h$) are non-zero, each marginal block satisfies $\widehat{\theta} _ {g} \sim \mathrm{N}(\theta _ {g}, 𝑽 _ {g})$ (`Theorem 5.2`) with $𝑽 _ {g} \gt 0$ (Horn and Johnson (2012, Observation 7.1.2)), and block-diagonality of $𝑾$ gives $(\widetilde{\theta} - \theta)^{\prime}𝑾(\widetilde{\theta} - \theta) = \sum _ {g=1}^{G}(\widetilde{\theta} _ {g} - \theta _ {g})^{\prime}𝑽 _ {g}^{-1}(\widetilde{\theta} _ {g} - \theta _ {g})$. By linearity of expectation (which holds regardless of cross-group dependence), $\mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widetilde{\theta}] = \sum _ {g=1}^{G}𝔼[(\widetilde{\theta} _ {g} - \theta _ {g})^{\prime}𝑽 _ {g}^{-1}(\widetilde{\theta} _ {g} - \theta _ {g})] \lt \sum _ {g=1}^{G}K _ {g} = \mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widehat{\theta}]$, applying `Theorem 28.12` and `Theorem 28.13` to each block $g$. Conversely, separability of $𝑾$ cannot be dropped when $𝑽 _ {gh} \ne 0$: under full inverse-covariance loss $𝑾 = 𝑽^{-1}$ with $G = 2$, $K _ {1} = K _ {2} = 3$, $\theta _ {1} = 0$, $\Vert\theta _ {2}\Vert \to \infty$, and

$$
    𝑽 = \begin{pmatrix}1 & \rho \cr \rho & 1\end{pmatrix} \otimes 𝑰 _ {3}
$$

as ${\rho \uparrow 1}$, $\widetilde{\theta} _ {1}$ shrinks $\widehat{\theta} _ {1}$ while $\widetilde{\theta} _ {2} \approx \widehat{\theta} _ {2}$, destroying common-noise cancellation in $(\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta)$ and sending risk above $K = 6$.

**Note.** The argument is given in the paragraph immediately following the statement box, decomposing total WMSE across the block-diagonal weight matrix into the sum of group WMSEs and applying positive-part James-Stein dominance to each group. Section 28.24 Group James-Stein. Source passage: Ch_28/Ch_28.md, lines 1173-1177; proof lines 1179-1179; manuscript p. 901.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/GroupShrinkage.lean#L58-L124)
