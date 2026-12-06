[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.7 conjugate prior)

**Depends on:** Definition (16.3 posterior density), Definition (16.5 parametric prior)

**Statement.**
We say that the prior $\pi(\theta)$ is **conjugate** to the likelihood $L(X \mid \theta)$ if the prior and posterior $\pi(\theta \mid X)$ are members of the same parametric family. This is convenient for estimation and inference, for in this case the posterior mean and other statistics of interest are simple calculations. It is therefore useful to know how to calculate conjugate priors (when they exist).

**Note (addendum).** Mathematical completion: Conjugacy is a closure property of a parametric family of prior densities $𝒫 = \lbrace\pi(\cdot \mid \alpha) : \alpha \in 𝒜\rbrace$ relative to a statistical likelihood family $\lbrace L _ {n}(x \mid \theta) : \theta \in \Theta\rbrace$ (not a property of a single isolated prior; Robert and Casella (2004, Section 1.2)): $𝒫$ is conjugate if for every $\alpha \in 𝒜$ and every sample realization $x$ with $0 \lt m(x) \lt \infty$, there exists an updated hyperparameter $\alpha^{\prime}(x, \alpha) \in 𝒜$ such that $\pi(\theta \mid x, \alpha) = \pi(\theta \mid \alpha^{\prime}(x, \alpha))$ $\nu _ {\Theta}$-almost everywhere. For conditionally independent subsamples $X _ {(1)}$ and $X _ {(2)}$, Bayes' rule gives $\pi(\theta \mid X _ {(1)}, X _ {(2)}, \alpha) \propto L _ {n _ {2}}(X _ {(2)} \mid \theta)[L _ {n _ {1}}(X _ {(1)} \mid \theta)\pi(\theta \mid \alpha)] \propto L _ {n _ {2}}(X _ {(2)} \mid \theta)\pi(\theta \mid \alpha^{\prime}(X _ {(1)}, \alpha))$, so sequential Bayesian updating across subsamples yields the exact same posterior distribution as one-shot batch updating on $(X _ {(1)}, X _ {(2)})$. Structurally, natural conjugate families arise unconditionally in $s$-parameter canonical exponential families $f(x \mid \theta) = h(x)\exp(\eta(\theta)^{\prime}T(x) - A(\theta))$, where $\pi(\theta \mid \tau _ {0}, n _ {0}) \propto \exp(\eta(\theta)^{\prime}\tau _ {0} - n _ {0}A(\theta))$ updates additively via $(\tau _ {0}, n _ {0}) \mapsto (\tau _ {0} + \sum _ {i=1}^{n} T(X _ {i}), n _ {0} + n)$ through the sufficient statistic $\sum _ {i=1}^{n} T(X _ {i})$.

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 194-194; manuscript p. 321.

**Note (references).** (1) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)
