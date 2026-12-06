[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.7

**Depends on:** Definition (9.15 Hausman statistic), Definition (9.9 Wald statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4, Result (A.11 Moore-Penrose generalized inverse of a symmetric idempotent matrix)

**Regime.** i.i.d. regression, finite fourth moments, positive definite regressor second moment, differentiable full-rank restriction and positive definite contrast covariance under the null; inherited: Assumptions 7.2, 7.3, 7.4

**Delivers.** Quadratic representation and chi-square null limit with q degrees of freedom for the Hausman statistic.

**Statement.**
**Theorem 9.7** For general hypotheses the Hausman test statistic is

$$
    H=n\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) .
$$

Under Assumptions 7.2, 7.3, 7.4, and $ℍ _ {0}: r(\beta)=\theta _ {0} \in ℝ^{q}, H \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Proof.**
The matrix $\widehat{𝑽} _ {\beta}^{1 / 2} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{1 / 2}$ idempotent so its generalized inverse is itself. (See Section A.11.) It follows that

$$
    \begin{aligned}
    \left(\widehat{𝑽} _ {\beta} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}\right)^{-} & =\widehat{𝑽} _ {\beta}^{-1 / 2}\left(\widehat{𝑽} _ {\beta}^{1 / 2} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{1 / 2}\right)^{-} \widehat{𝑽} _ {\beta}^{-1 / 2} \cr
    & =\widehat{𝑽} _ {\beta}^{-1 / 2} \widehat{𝑽} _ {\beta}^{1 / 2} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{1 / 2} \widehat{𝑽} _ {\beta}^{-1 / 2} \cr
    & =\widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} .
    \end{aligned}
$$

Thus the Hausman statistic is

$$
    H=n\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) .
$$

In the context of linear restrictions, $\widehat{𝑹}=𝑹$ and $𝑹^{\prime} \widetilde{\beta}=\theta _ {0}$ so the statistic takes the form

$$
    H=n\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-\theta _ {0}\right)^{\prime} \widehat{𝑹}\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-\theta _ {0}\right),
$$

which is precisely the Wald statistic. With nonlinear restrictions $W$ and $H$ can differ.

In either case we see that that the asymptotic null distribution of the Hausman statistic $H$ is $\chi _ {q}^{2}$, so the appropriate test is to reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $H\gt c$ where $c$ is a critical value taken from the $\chi _ {q}^{2}$ distribution.

**Note (printed slip).** The form for linear restrictions is printed H = n(R′β̂ols − θ₀)′ R̂ (R′V̂βR)⁻¹ (R′β̂ols − θ₀); the R̂ after the first factor does not belong there (the product is not conformable), and without it the expression is the Wald statistic (9.6).

**Note (addendum).** The text takes A⁻ to be the Moore–Penrose inverse and then moves the factors V̂β^(1/2) outside the generalized inverse of V̂β^(1/2) P V̂β^(1/2), with P idempotent; that step produces a generalized inverse (A A⁻ A = A holds) but in general not the Moore–Penrose inverse. The theorem is unaffected: it defines H by the resulting formula, and for linear restrictions the quadratic form is the same for every generalized inverse, because β̂ols − β̃emd lies in the column space of the matrix being inverted.

**Note (addendum).** Mathematical completion (invariance across all generalized inverses and omitted nonlinear proof of $H \xrightarrow{d} \chi _ {q}^{2}$): (1) *Generalized-inverse invariance*: Assume $\widehat{𝑽} _ {\beta} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q \le k$. Let $𝑨 _ {\mathrm{H}} := \widehat{𝑽} _ {\beta}\widehat{𝑹}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})^{-1}\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}$ and $𝑮 _ {\mathrm{H}} := \widehat{𝑹}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})^{-1}\widehat{𝑹}^{\prime}$. Direct multiplication verifies $𝑨 _ {\mathrm{H}}𝑮 _ {\mathrm{H}}𝑨 _ {\mathrm{H}} = 𝑨 _ {\mathrm{H}}$ and $𝑮 _ {\mathrm{H}}𝑨 _ {\mathrm{H}}𝑮 _ {\mathrm{H}} = 𝑮 _ {\mathrm{H}}$ (whereas the Moore–Penrose inverse `Definition (A.6 Moore-Penrose generalized inverse)` is $𝑨 _ {\mathrm{H}}^{+} = \widehat{𝑽} _ {\beta}\widehat{𝑹}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}^{2}\widehat{𝑹})^{-1}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}^{2}\widehat{𝑹})^{-1}\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}$). Crucially, when $\widehat{𝑹} = \frac{\partial}{\partial\beta}r(\widetilde{\beta} _ {\mathrm{emd}})^{\prime}$ as in (8.48), the Lagrange FOC $\widehat{𝑽} _ {\beta}^{-1}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = \widehat{𝑹}\widetilde{\lambda}$ implies $\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}} = \widehat{𝑽} _ {\beta}\widehat{𝑹}\widetilde{\lambda} = 𝑨 _ {\mathrm{H}}\widehat{𝑹}\widetilde{\lambda} \in \mathop{\mathrm{col}}\nolimits(𝑨 _ {\mathrm{H}})$, so $H = n(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}})^{\prime}𝑨 _ {\mathrm{H}}^{-}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}})$ is **identically invariant** across *every* generalized inverse $𝑨 _ {\mathrm{H}}^{-}$ (including $𝑨 _ {\mathrm{H}}^{+}$ and $𝑮 _ {\mathrm{H}}$; Newey and McFadden (1994, Lemma 9.7)) and in fact equals $J^{\ast} = n\widetilde{\lambda}^{\prime}\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹}\widetilde{\lambda}$ identically! (2) *Complete nonlinear proof of* $H \xrightarrow{d} \chi _ {q}^{2}$: Assume `Assumption 7.2`, `Assumption 7.3` with $r$ continuous on $ℝ^{k}$ and $C^{1}$ near $\beta _ {0}$, full $k \times k$ positive definiteness $𝑽 _ {\beta} \gt 0$ (strengthening `Assumption 7.4` so $\widetilde{\beta} _ {\mathrm{emd}}$ is well-defined w.p.a. 1), $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0}$. Whether $\widehat{𝑹}$ is evaluated at $\widehat{\beta} _ {\mathrm{ols}}$ or $\widetilde{\beta} _ {\mathrm{emd}}$, `Theorem 9.4` gives $\widehat{𝑹} \xrightarrow{p} 𝑹$ and $\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta _ {0}) + o _ {p}(1)$, so $\widehat{𝑹}^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = 𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta _ {0}) + o _ {p}(1) \xrightarrow{d} Z _ {\theta} \sim \mathrm{N}(𝟎, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$ (and if $𝑨 _ {\mathrm{H}}^{+}$ is used with $\widehat{𝑹}(\widehat{\beta} _ {\mathrm{ols}})$, $H _ {\mathrm{MP}} = H + o _ {p}(1)$ as well); by `Theorem 6.7` and item 5 of `Theorem 5.3`, $H = W + o _ {p}(1) = J^{\ast} + o _ {p}(1) \xrightarrow{d} Z _ {\theta}^{\prime}(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}Z _ {\theta} \sim \chi _ {q}^{2}$ (Hausman (1978, Theorem 2.1); Newey and McFadden (1994, Theorem 9.2)).

**Note.** The paragraphs preceding the box simplify the inverse weight, specialize to linear restrictions and state the null limit. Section 9.15 Hausman Tests. Source passage: Ch_09/Ch_09.md, lines 535-541; proof lines 509-533; manuscript p. 236.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3503-L3609). Also: [`theorem_9_7_hausman_eq_md`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3611-L3663), [`theorem_9_7`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3287-L3500)
