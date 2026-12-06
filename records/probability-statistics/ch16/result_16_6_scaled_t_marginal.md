[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.6 scaled t marginal)

**Depends on:** Definition (16.6 normal-gamma distribution)

**Regime.** Normal-gamma hierarchy with parameters μ, λ, α and β. No extra moment condition is used.

**Delivers.** A scaled Student t marginal with 2α degrees of freedom.

**Statement.**
The marginal distribution of $X$ is a scaled student t.

**Proof.**
To see this, define $Z=\sqrt{\lambda \nu}(X-\mu)$ which is scaled so that $Z \mid \nu \sim \mathrm{\nobreakspace N}(0,1)$. Since this is independent of $\nu$ this means that $Z$ and $\nu$ are independent. This implies that $Z$ and $Q=2 \beta \nu \sim \chi _ {2 \alpha}^{2}$ are independent. Hence $Z / \sqrt{Q / 2 \alpha}$ is distributed student t with ${2 \alpha}$ degrees of freedom. We can write $X$ as

$$
    X-\mu=\sqrt{\frac{\beta}{\lambda \alpha}} \frac{Z}{\sqrt{Q / 2 \alpha}}
$$

which is scaled student t with scale parameter $\beta / \lambda \alpha$ and degrees of freedom ${2 \alpha}$.

**Note (addendum).** Mathematical completion: Requires $\mu \in ℝ$ and ${\lambda, \alpha, \beta \gt 0}$. In the printed proof, $Z = \sqrt{\lambda\nu}(X - \mu) \mid \nu \sim \mathrm{N}(0, 1)$ implies $Z {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \nu$ (`Definition 4.11`) because for all Borel sets $A \subseteq ℝ$ and $B \subseteq (0, \infty)$, $ℙ[Z \in A, \nu \in B] = 𝔼[\mathbb{1} _ {B}(\nu)ℙ[Z \in A \mid \nu]] = \Phi(A)ℙ[\nu \in B] = ℙ[Z \in A]ℙ[\nu \in B]$; moreover, writing $Q = 2\beta\nu \sim \chi^{2} _ {2\alpha}$ for arbitrary real ${\alpha \gt 0}$ uses the continuous gamma extension $\chi^{2} _ {r} := \mathop{\mathrm{gamma}}\nolimits(r/2, 1/2)$ ($r \gt 0$; `Result (3.17 gamma special cases and rescaling)`). Integrating the normalized joint density of `Definition (16.6 normal-gamma distribution)` directly over $\nu \in (0, \infty)$ via Fubini-Tonelli (Bass (2024, Theorem 11.3)) and the substitution $u = (\beta + \frac{1}{2}\lambda(x - \mu)^{2})\nu$ avoids integer degree-of-freedom restrictions altogether: $f _ {X}(x) = \frac{\lambda^{1/2}\beta^{\alpha}}{\Gamma(\alpha)\sqrt{2\pi}}\frac{\Gamma(\alpha + 1/2)}{(\beta + \frac{1}{2}\lambda(x - \mu)^{2})^{\alpha + 1/2}} = \frac{\Gamma(\alpha + 1/2)}{\Gamma(\alpha)\sqrt{2\pi\alpha s}}(1 + \frac{(x - \mu)^{2}}{2\alpha s})^{-(\alpha + 1/2)}$ with $s = \beta/(\lambda\alpha) \gt 0$ (`Theorem A.28`). Note a Chapter 3 vs Chapter 16 parameter-convention difference: `Definition (3.14 scaled Student t distribution)` calls the standard-deviation multiplier $\sigma _ {t} = \sqrt{s}$ the scale parameter, whereas Chapter 16 calls the squared scale $s = \beta/(\lambda\alpha)$ the "scale parameter" (so $X = \mu + \sqrt{s}\thinspace T _ {2\alpha}$ with $T _ {2\alpha} \sim t _ {2\alpha}$, and `Result (3.14 scaled Student t variance)` gives $\mathop{\mathrm{var}}\nolimits[X] = \frac{2\alpha}{2\alpha - 2}s = \frac{\beta}{\lambda(\alpha - 1)} \lt \infty$ if and only if ${\alpha \gt 1}$).

**Note.** The argument immediately following the claim standardizes the conditional normal variable and divides it by an independent chi-square scale. Section 16.6 Normal-Gamma Distribution. Source passage: Ch_16/Ch_16.md, lines 183-183; proof lines 184-190; manuscript p. 320.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L356-L530)
