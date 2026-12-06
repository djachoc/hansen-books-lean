[Econometrics: records](../README.md) / [`ch05`](README.md)

### Result (5.13 equivalent F statistic)

**Depends on:** Result (5.13 normal regression log-likelihood ratio), Definition (5.13 joint exclusion restriction), Exercise 5.10

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). q joint coefficient exclusions.

**Delivers.** Rejection for large LR is equivalent to rejection for large F.

**Statement.**
The likelihood ratio test rejects $ℍ _ {0}$ for large values of LR, or equivalently (see Exercise 5.10) for large values of

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (5.19)
$$

This is known as the $F$ statistic for the test of hypothesis $ℍ _ {0}$ against $ℍ _ {1}$.

**Proof.** Not proved in source. The book says: “The likelihood ratio test rejects ℍ₀ for large values of LR, or equivalently (see Exercise 5.10) for large values of” the statistic in (5.19).

**Note (addendum).** Mathematical completion (omitted proof of equivalence of LR and F tests): Assume $n \gt k = k _ {1} + q$ with $q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\widehat{\sigma}^{2} \gt 0$ (which implies $\widetilde{\sigma}^{2} \ge \widehat{\sigma}^{2} \gt 0$, $\mathrm{LR} \ge 0$, and $\mathrm{F} \ge 0$ by `Result (5.13 normal regression log-likelihood ratio)`). Dividing numerator and denominator of (5.19) by $\widehat{\sigma}^{2} \gt 0$ gives $\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}} - 1 = \frac{q}{n - k}\mathrm{F}$, so substituting $\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}} = 1 + \frac{q}{n - k}\mathrm{F}$ into (5.18) yields the exact deterministic identity $\mathrm{LR} = g(\mathrm{F}) := n\log\bigl(1 + \frac{q}{n - k}\mathrm{F}\bigr)$ on $[0, \infty)$. Because $n \gt 0$ and $\frac{q}{n - k} \gt 0$, $g : [0, \infty) \to [0, \infty)$ is a strictly increasing $C^{\infty}$ bijection with inverse $g^{-1}(u) = \frac{n - k}{q}(\exp(u/n) - 1)$. Consequently, for any cutoff $c _ {1} \ge 0$ and $c _ {2} := g^{-1}(c _ {1})$, $\lbrace\mathrm{LR} \gt c _ {1}\rbrace = \lbrace\mathrm{F} \gt c _ {2}\rbrace$ and $\lbrace\mathrm{LR} \ge c _ {1}\rbrace = \lbrace\mathrm{F} \ge c _ {2}\rbrace$ hold identically on every sample; in particular, when both tests are calibrated to exact finite-sample size $\alpha \in (0, 1)$, quantile equivariance under $g$ selects $c _ {1} = g(c _ {2})$ where $c _ {2} = G _ {F _ {q,n-k}}^{-1}(1 - \alpha)$, making the exact $\text{size-}\alpha$ LR and $F$ tests algebraically identical (whereas comparing $\mathrm{LR}$ against its asymptotic $\chi _ {q}^{2}$ quantile rather than $g(G _ {F _ {q,n-k}}^{-1}(1 - \alpha))$ produces a different finite-sample test that over-rejects under $ℍ _ {0}$ since $n\log(1 + \frac{q}{n-k}u)$ and $\chi _ {q}^{2}$ differ at finite $n$).

**Note.** The book defers the proof to Exercise 5.10, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 639-645; manuscript p. 152.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1993-L2066)
