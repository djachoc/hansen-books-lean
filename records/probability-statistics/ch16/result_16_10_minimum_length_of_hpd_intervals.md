[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.10 minimum length of HPD intervals)

**Depends on:** Definition 16.1, Definition 16.2

**Regime.** Comparison among credible intervals of equal posterior probability. No sampling or moment condition stated.

**Delivers.** Smallest interval length at the specified posterior probability.

**Statement.**
The most common approach in Bayesian statistics is to select $C$ by the principle of highest posterior density (HPD). A property of HPD intervals is that they have the smallest length among all $1-\eta$ credible intervals.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of minimum Lebesgue measure of HPD sets): Let $\pi(\cdot \mid X) : ℝ \to [0, \infty)$ be a normalized posterior Lebesgue density, fix $\eta \in (0, 1)$, and let $C^{\ast} = [L^{\ast}, U^{\ast}]$ (or more generally any Borel HPD superlevel set $C^{\ast} \subseteq ℝ$) satisfy $\int _ {C^{\ast}} \pi(\theta \mid X)\thinspace d\theta = 1 - \eta$ and $\pi(\theta _ {1} \mid X) \ge \pi(\theta _ {2} \mid X)$ for all $\theta _ {1} \in C^{\ast}$ and $\theta _ {2} \notin C^{\ast}$. Set $k := \inf _ {\theta \in C^{\ast}} \pi(\theta \mid X)$; then $\pi(\theta \mid X) \ge k$ on $C^{\ast}$ and $\pi(\theta \mid X) \le k$ on $ℝ \setminus C^{\ast}$. Because $\int _ {ℝ \setminus C^{\ast}} \pi(\theta \mid X)\thinspace d\theta = \eta \gt 0$, there exists $\theta _ {0} \notin C^{\ast}$ with $\pi(\theta _ {0} \mid X) \gt 0$, whence $k \ge \pi(\theta _ {0} \mid X) \gt 0$ and $\lambda(C^{\ast}) \le \frac{1}{k}\int _ {C^{\ast}} \pi(\theta \mid X)\thinspace d\theta = \frac{1 - \eta}{k} \lt \infty$ (where $\lambda$ denotes Lebesgue measure; for $C^{\ast} = [L^{\ast}, U^{\ast}]$, $\lambda(C^{\ast}) = U^{\ast} - L^{\ast}$). Now let $C \subseteq ℝ$ be *any* Borel credible set (in particular, any credible interval $C = [L, U]$) satisfying $\int _ {C} \pi(\theta \mid X)\thinspace d\theta \ge 1 - \eta$ and $\lambda(C) \lt \infty$ (if $\lambda(C) = \infty$, $\lambda(C^{\ast}) \lt \lambda(C)$ holds trivially). By the Neyman-Pearson level-set multiplier identity (the Lebesgue-measure analog of `Theorem 13.5`), for every $\theta \in ℝ$ we have $(\mathbb{1} _ {C^{\ast}}(\theta) - \mathbb{1} _ {C}(\theta))(\pi(\theta \mid X) - k) \ge 0$: the product vanishes on $C^{\ast} \cap C$ and $(ℝ \setminus (C^{\ast} \cup C))$, equals $\pi(\theta \mid X) - k \ge 0$ on $C^{\ast} \setminus C$, and equals $k - \pi(\theta \mid X) \ge 0$ on $C \setminus C^{\ast}$. Integrating over $ℝ$ (Bass (2024, Theorem 7.4)) gives $0 \le (\int _ {C^{\ast}} \pi(\theta \mid X)\thinspace d\theta - \int _ {C} \pi(\theta \mid X)\thinspace d\theta) - k(\lambda(C^{\ast}) - \lambda(C)) \le -k(\lambda(C^{\ast}) - \lambda(C))$; dividing by $k \gt 0$ proves $\lambda(C^{\ast}) \le \lambda(C)$, with equality among $1 - \eta$ credible sets if and only if $\pi(\theta \mid X) = k$ for Lebesgue-almost every $\theta \in (C^{\ast} \setminus C) \cup (C \setminus C^{\ast})$ (the exact same proof on $ℝ^{k}$ shows an HPD region minimizes $k$-dimensional Lebesgue volume).

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 485-485; manuscript p. 328.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/HPDModelSelectionAndSampling.lean#L139-L151). Also: [`result_16_10_minimum_length_hpd_intervals_isHPDSet`](../../../lean/Hansen_PSE/Ch16/HPDModelSelectionAndSampling.lean#L153-L164)
