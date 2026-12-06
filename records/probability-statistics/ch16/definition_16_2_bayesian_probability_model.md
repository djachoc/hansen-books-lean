[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.2 Bayesian probability model)

**Depends on:** none

**Statement.**
Bayesian methods are applied in contexts of complete probability models. This means that the user has a probability model $f(x \mid \theta)$ for a random variable $X$ with parameter space $\theta \in \Theta$. In Bayesian analysis we assume that the model is correctly specified in the sense that the true distribution $f(x)$ is a member of this parametric family.

**Note (addendum).** Mathematical completion: In `Mathlib` / `StatLean` measure-theoretic terms, let $(𝒳, 𝒜, \mu)$ be a $\sigma$-finite sample space (such as Lebesgue measure on $ℝ^{d}$ or counting measure on a countable set) and $(\Theta, ℬ _ {\Theta})$ a measurable parameter space (typically a standard Borel subset of $ℝ^{k}$). Well-posedness of a Bayesian probability model requires that every sampling law $P _ {\theta}$ ($\theta \in \Theta$) be dominated by the common $\sigma$-finite reference measure $\mu$ with Radon-Nikodym density $f(\cdot \mid \theta) = dP _ {\theta}/d\mu \ge 0$ satisfying $\int _ {𝒳} f(x \mid \theta)\thinspace d\mu(x) = 1$ (`Theorem 2.3`), and that $(x, \theta) \mapsto f(x \mid \theta)$ be jointly $𝒜 \otimes ℬ _ {\Theta}$-measurable so that every section is measurable by Bass (2024, Lemma 11.1) and $\theta \mapsto P _ {\theta}$ defines a Markov kernel from $(\Theta, ℬ _ {\Theta})$ to $(𝒳, 𝒜)$ (conceptually motivated for exchangeable infinite sequences by de Finetti's representation theorem in Kallenberg (2005, Theorem 1.1)). Note that correct specification ($f(x) = f(x \mid \theta _ {0})$ $\mu$-almost everywhere for some true $\theta _ {0} \in \Theta$; `Definition 10.2`) is a frequentist data-generating hypothesis invoked in Sections 16.12 to 16.13, whereas finite-sample Bayesian conditioning requires only the joint probability measure on $𝒳^{n} \times \Theta$ (Kallenberg (2005, Theorem A5.1)), and under frequentist misspecification $\theta _ {0}$ is replaced by the KLIC-minimizing pseudo-true parameter of `Definition 10.12`.

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 19-19; manuscript p. 317.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)
