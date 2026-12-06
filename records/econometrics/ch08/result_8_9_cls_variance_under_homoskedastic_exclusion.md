[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.9 CLS variance under homoskedastic exclusion)

**Depends on:** Result (8.9 exclusion restriction variances)

**Regime.** Valid exclusion restriction and conditional homoskedasticity in the projection model of Section 8.9, inherited: Result (exclusion restriction variances)

**Delivers.** The asymptotic covariance of CLS is no larger than that of unrestricted least squares, with equality for uncorrelated regressor blocks.

**Statement.**
This means that under conditional homoskedasticity $\widetilde{\beta} _ {1}$ has a lower asymptotic covariance matrix than $\widehat{\beta} _ {1}$. Therefore in this context constrained least squares is more efficient than unconstrained least squares. This is consistent with our intuition that imposing a correct restriction (excluding an irrelevant regressor) improves estimation efficiency.

**Proof.**
First, assume conditional homoskedasticity. In this case the two covariance matrices simplify to $\mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {1}\right]=\sigma^{2} 𝑸 _ {11 \cdot 2}^{-1}$ and $\mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=\sigma^{2} 𝑸 _ {11}^{-1}$. If $𝑸 _ {12}=0$ (so $X _ {1}$ and $X _ {2}$ are uncorrelated) then these two variance matrices are equal and the two estimators have equal asymptotic efficiency. Otherwise, since $𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21} \geq 0$, then $𝑸 _ {11} \geq 𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}$ and consequently

$$
    𝑸 _ {11}^{-1} \sigma^{2} \leq\left(𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right)^{-1} \sigma^{2} .
$$

**Note (addendum).** Mathematical completion: Under `Assumption 7.2`, $\beta _ {2} = 0$, and conditional homoskedasticity $𝔼[e^{2} \mid X] = \sigma^{2} \in [0, \infty)$ (more generally $\mathop{\mathrm{cov}}\nolimits(XX^{\prime}, e^{2}) = 0$ as in `Result (7.3 covariance simplification)`), $\Omega = \sigma^{2}𝑸 _ {XX}$ gives $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] = \sigma^{2}𝑸 _ {11 \cdot 2}^{-1}$ and $\mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}] = \mathop{\mathrm{avar}}\nolimits[\bar{\beta} _ {1}] = \sigma^{2}𝑸 _ {11}^{-1}$. Because $𝑸 _ {XX} \gt 0$, the diagonal blocks $𝑸 _ {11} \gt 0$, $𝑸 _ {22} \gt 0$ and Schur complements $𝑸 _ {11 \cdot 2} = 𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} \gt 0$ and $𝑸 _ {22 \cdot 1} \gt 0$ are all symmetric positive definite (Horn and Johnson (2012, Result (Eq. 7.7.5))). Since $𝑸 _ {22}^{-1} \gt 0$ implies $𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} = 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {12}^{\prime} \ge 0$ (Horn and Johnson (2012, Observation 7.1.8)), we have $𝑸 _ {11} \ge 𝑸 _ {11 \cdot 2} \gt 0$, and order-reversal of matrix inversion on the positive definite cone ($𝑨 \ge 𝑩 \gt 0 \iff 𝑩^{-1} \ge 𝑨^{-1}$, Horn and Johnson (2012, Corollary 7.7.4)) yields $\sigma^{2}𝑸 _ {11}^{-1} \le \sigma^{2}𝑸 _ {11 \cdot 2}^{-1}$. Explicitly, the Sherman–Morrison–Woodbury identity gives $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] - \mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}] = \sigma^{2}(𝑸 _ {11 \cdot 2}^{-1} - 𝑸 _ {11}^{-1}) = \sigma^{2}𝑸 _ {11}^{-1}𝑸 _ {12}𝑸 _ {22 \cdot 1}^{-1}𝑸 _ {21}𝑸 _ {11}^{-1} \ge 0$, which for $\sigma^{2} \gt 0$ vanishes if and only if $𝑸 _ {12} = 0$.

**Note.** Section 8.9 compares the inverses of the regressor moment matrices after imposing conditional homoskedasticity. Section 8.9 Exclusion Restriction Revisited. Source passage: Ch_08/Ch_08.md, lines 578-578; proof lines 572-576; manuscript p. 207.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1443-L1564)
