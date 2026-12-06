[Econometrics: records](../README.md) / [`ch29`](README.md)

### Theorem 29.1

**Depends on:** Definition (29.5 group-penalized ridge regression), Definition (29.5 cross-validation ridge estimator), Exercise 29.1

**Regime.** Deterministic; linear sample with invertible X'X + Lambda and non-unit ridge leverages.

**Delivers.** Exact algebraic formula expressing leave-one-out ridge prediction errors in terms of full-sample ridge residuals.

**Statement.**
**Theorem 29.1** The leave-one-out ridge regression prediction errors are

$$
    \widetilde{e} _ {i}(\lambda)=\left(1-X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1} X _ {i}\right)^{-1} \widehat{e} _ {i}(\lambda) \qquad (29.6)
$$

where $\widehat{e} _ {i}(\lambda)=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\text {ridge }}(\lambda)$ are the ridge regression residuals.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 29.1."

**Note (addendum).** Mathematical completion (omitted proof of leave-one-out ridge prediction error formula): Correcting $\sum _ {j \ne i} X _ {j}Y _ {i}$ to $\sum _ {j \ne i} X _ {j}Y _ {j}$, assume $𝑨 := 𝑿^{\prime}𝑿 + \Lambda \gt 0$ and $h _ {ii}(\lambda) := X _ {i}^{\prime}𝑨^{-1}X _ {i} \lt 1$ (equivalently $𝑨 _ {-i} := 𝑨 - X _ {i}X _ {i}^{\prime} \gt 0$; both hold automatically for *every* $𝑿 \in ℝ^{n \times p}$ whenever ${\Lambda \gt 0}$ strictly, since $𝑨 \ge 𝑨 _ {-i} \ge \Lambda \gt 0$ and the Sherman–Morrison formula (`Result (A.6 Sherman-Morrison formula)`; Horn and Johnson (2012, Section 0.7.4)) gives $(𝑨 - X _ {i}X _ {i}^{\prime})^{-1} = 𝑨^{-1} + (1 - h _ {ii}(\lambda))^{-1}𝑨^{-1}X _ {i}X _ {i}^{\prime}𝑨^{-1}$ with $1 - h _ {ii}(\lambda) = (1 + X _ {i}^{\prime}𝑨 _ {-i}^{-1}X _ {i})^{-1} \in (0, 1]$). *Proof*: Premultiplying the leave-one-out normal equations $𝑨 _ {-i}\widehat{\beta} _ {-i}(\lambda) = 𝑿^{\prime}𝒀 - X _ {i}Y _ {i}$ by $𝑨^{-1}$ and substituting $𝑨 _ {-i} = 𝑨 - X _ {i}X _ {i}^{\prime}$ yields $\widehat{\beta} _ {-i}(\lambda) - 𝑨^{-1}X _ {i}X _ {i}^{\prime}\widehat{\beta} _ {-i}(\lambda) = 𝑨^{-1}𝑿^{\prime}𝒀 - 𝑨^{-1}X _ {i}Y _ {i} = \widehat{\beta} _ {\mathrm{ridge}}(\lambda) - 𝑨^{-1}X _ {i}Y _ {i}$. Rearranging gives the exact coefficient-deletion identity $\widehat{\beta} _ {-i}(\lambda) = \widehat{\beta} _ {\mathrm{ridge}}(\lambda) - 𝑨^{-1}X _ {i}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {-i}(\lambda)) = \widehat{\beta} _ {\mathrm{ridge}}(\lambda) - 𝑨^{-1}X _ {i}\widetilde{e} _ {i}(\lambda)$ (matching `Theorem 3.7`). Premultiplying by $X _ {i}^{\prime}$ and subtracting from $Y _ {i}$ yields $\widetilde{e} _ {i}(\lambda) = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {-i}(\lambda) = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {\mathrm{ridge}}(\lambda) + X _ {i}^{\prime}𝑨^{-1}X _ {i}\widetilde{e} _ {i}(\lambda) = \widehat{e} _ {i}(\lambda) + h _ {ii}(\lambda)\widetilde{e} _ {i}(\lambda)$, so $(1 - h _ {ii}(\lambda))\widetilde{e} _ {i}(\lambda) = \widehat{e} _ {i}(\lambda)$, and dividing by $1 - h _ {ii}(\lambda) \gt 0$ proves (29.6). When $\Lambda$ leaves a group unpenalized ($\lambda _ {1} = 0$), $h _ {ii}(\lambda) \lt 1$ cannot be dropped: for $n = p = 2$, $X _ {1} = (1, 0)^{\prime}, X _ {2} = (0, 1)^{\prime}$, and $\Lambda = \mathop{\mathrm{diag}}\nolimits(0, 1)$, $𝑨 = \mathop{\mathrm{diag}}\nolimits(1, 2) \gt 0$ yet $h _ {11}(\lambda) = 1$ and $𝑨 _ {-1} = \mathop{\mathrm{diag}}\nolimits(0, 2)$ is singular.

**Note.** The book defers the proof to Exercise 29.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 217-223; manuscript p. 927.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/RidgeLeaveOneOut.lean#L104-L119). Also: [`theorem_29_1`](../../../lean/Hansen_METRICS/Ch29/RidgeLeaveOneOut.lean#L76-L102)
