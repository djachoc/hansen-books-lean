[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Result (17.10 normal-reference pilot bandwidths)

**Depends on:** Result (17.10 MSE-optimal pilot bandwidth), Theorem 17.5, Definition (17.10 derivative roughness estimator)

**Regime.** Normal reference with scale σ for estimating derivative roughness using a Gaussian kernel.

**Delivers.** Reference pilot bandwidths for the second and third density-derivative roughness estimators.

**Statement.**
Used for estimation of $S _ {m}$ we obtain the feasible estimator $\widetilde{S} _ {m}=\widehat{S} _ {m}\left(\widetilde{b} _ {m}\right)$. It turns out that two reference bandwidths of interest are

$$
    \widetilde{b} _ {2}=1.24 \sigma n^{-1 / 7}
$$

and

$$
    \widetilde{b} _ {3}=1.23 \sigma n^{-1 / 9}
$$

for $\widetilde{S} _ {2}$ and $\widetilde{S} _ {3}$.

**Referenced equations:**

$$
    b _ {m}=\left(\sqrt{\frac{2}{\pi}} \frac{\mu _ {2 m}}{S _ {m+1}}\right)^{1 /(3+2 m)} n^{-1 /(3+2 m)} \qquad (17.19)
$$

**Proof.**
where $\mu _ {2 m}=(2 m-1)!!$. The bandwidth (17.19) depends on the unknown $S _ {m+1}$. One solution is to replace $S _ {m+1}$ with a reference estimate. Given Theorem 17.5 this is $S _ {m+1}=\sigma^{-3-2 m} \mu _ {2 m+2} / 2^{m+2} \sqrt{\pi}$. Substituted into (17.19) and simplifying we obtain the reference bandwidth

$$
    \widetilde{b} _ {m}=\sigma\left(\frac{2^{m+5 / 2}}{2 m+1}\right)^{1 /(3+2 m)} n^{-1 /(3+2 m)} .
$$

**Note (addendum).** Mathematical completion: Assumes ${0 \lt \sigma \lt \infty}$. For $f(x) = \sigma^{-1}\phi((x - \mu)/\sigma)$ ($\mu \in ℝ$, ${\sigma \gt 0}$), $f^{(m+1)}(x) = \sigma^{-(m+2)}\phi^{(m+1)}((x - \mu)/\sigma)$, so $z = (x - \mu)/\sigma$ ($dx = \sigma\thinspace dz$) and `Theorem 17.5` give $S _ {m+1} = \sigma^{-(3+2m)}R(\phi^{(m+1)}) = \sigma^{-(3+2m)}\frac{\mu _ {2m+2}}{2^{m+2}\sqrt{\pi}}$. Using the odd-double-factorial recurrence $\mu _ {2m+2} = (2m + 1)!! = (2m + 1)(2m - 1)!! = (2m + 1)\mu _ {2m}$ from `Result (A.3 double factorial identities)`, substituting into (17.19) simplifies $\sqrt{\frac{2}{\pi}}\frac{\mu _ {2m}}{S _ {m+1}} = \sigma^{3+2m}\frac{\sqrt{2}}{\sqrt{\pi}}\frac{2^{m+2}\sqrt{\pi}}{2m + 1} = \sigma^{3+2m}\frac{2^{m+5/2}}{2m + 1}$, yielding $\widetilde{b} _ m$ upon taking the $(3 + 2m)^{\text{th}}$ root. At $m = 2$ and $m = 3$, the exact constants are $(16\sqrt{2}/5)^{1/7} \approx 1.240699$ and $(32\sqrt{2}/7)^{1/9} \approx 1.230447$; in feasible data-dependent implementation, the unknown population $\sigma$ in $\widetilde{b} _ 2$ and $\widetilde{b} _ 3$ must also be replaced by a positive sample scale estimator $\widehat{\sigma} \gt 0$ (such as $s$ or $\widetilde{\sigma}$ in `Definition (11.14 robust standard deviation estimator)`).

**Note.** The immediately preceding paragraph substitutes the normal reference value from Theorem 17.5 into (17.19) and gives the general pilot formula. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 452-464; proof lines 446-450; manuscript p. 347.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L461-L525)
