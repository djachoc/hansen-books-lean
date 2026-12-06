[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.18 confidence region)

**Depends on:** Definition (7.13 set estimator), Definition (7.13 coverage probability)

**Statement.**
A confidence region $\widehat{C}$ is a set estimator for $\theta \in ℝ^{q}$ when $q\gt1$. A confidence region $\widehat{C}$ is a set in $ℝ^{q}$ intended to cover the true parameter value with a pre-selected probability $1-\alpha$. Thus an ideal confidence region has the coverage probability $ℙ[\theta \in \widehat{C}]=1-\alpha$. In practice it is typically not possible to construct a region with exact coverage but we can calculate its asymptotic coverage.

**Note (addendum).** Mathematical completion: Formally, a confidence region $\widehat{C} _ {n} : \Omega \to 𝒫(ℝ^{q})$ ($q \ge 1$) requires $\lbrace\omega \in \Omega : \theta \in \widehat{C} _ {n}(\omega)\rbrace \in ℱ$ for every $\theta \in ℝ^{q}$, has exact level $1 - \alpha$ ($\alpha \in (0, 1){}$) over a model $𝒫$ if $\inf _ {P \in 𝒫}ℙ _ {P}[\theta(P) \in \widehat{C} _ {n}] \ge 1 - \alpha$, and has pointwise asymptotic coverage $1 - \alpha$ on $𝒫$ if $\lim _ {n \to \infty}ℙ _ {P}[\theta(P) \in \widehat{C} _ {n}] = 1 - \alpha$ for every fixed $P \in 𝒫$.

**Note.** Section 7.18 Confidence Regions. Source passage: Ch_07/Ch_07.md, lines 1133-1133; manuscript p. 185.
