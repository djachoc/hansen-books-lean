[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.1 parametric distribution)

**Depends on:** none

**Statement.**
A **parametric distribution** $F(x \mid \theta)$ is a distribution indexed by a **parameter** $\theta \in \Theta$. For each $\theta$, the function $F(x \mid \theta)$ is a valid distribution function. As $\theta$ varies, the distribution function changes. The set $\Theta$ is called the **parameter space**. We sometimes call $F(x \mid \theta)$ a **family** of distributions.

**Note (addendum).** Mathematical completion: Formally, a parametric family requires a nonempty parameter space $\Theta \ne \varnothing$ (typically $\Theta \subseteq ℝ^{d}$) and, for each $\theta \in \Theta$, a distribution function $x \mapsto F(x \mid \theta)$ on $ℝ$ that is nondecreasing and right-continuous with $\lim _ {x \to -\infty} F(x \mid \theta) = 0$ and $\lim _ {x \to +\infty} F(x \mid \theta) = 1$ (Theorem 2.2; Bass (2024, Proposition 21.1)), uniquely determining a Borel probability measure $P _ {\theta}$ on $(ℝ, ℬ(ℝ))$ via Lebesgue–Stieltjes correspondence ($P _ {\theta}((a, b]) = F(b \mid \theta) - F(a \mid \theta)$ and Skorokhod's quantile construction $X _ {\theta}(\omega) = \sup\lbrace y \in ℝ : F(y \mid \theta) \lt \omega\rbrace$ on $((0, 1), ℬ((0, 1)), \mathrm{Leb})$ in Bass (2024, Proposition 21.2); `MeasureTheory.ProbabilityMeasure` / `ProbabilityTheory.cdf` in `Mathlib`). The prose statement that $F(\cdot \mid \theta)$ changes as $\theta$ varies corresponds to point identifiability ($\theta _ {1} \ne \theta _ {2} \implies F(\cdot \mid \theta _ {1}) \ne F(\cdot \mid \theta _ {2})$, cf. `Definition 4.23`), which holds for the standard one- and two-parameter families below on their restricted parameter domains, whereas general indexed families such as `Definition (3.25 mixture of normals)` are merely maps $\theta \mapsto P _ {\theta}$ unless label-ordering and non-degeneracy constraints are imposed.

**Note.** Section 3.1 Introduction. Source passage: Ch_03/Ch_03.md, lines 7-7; manuscript p. 56.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
