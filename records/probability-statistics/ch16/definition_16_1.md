[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition 16.1

**Depends on:** Definition (16.3 posterior density)

**Statement.**
**Definition 16.1** A $1-\eta$ **credible interval** for $\theta$ is an interval estimator $C=[L, U]$ such that

$$
    ℙ[\theta \in C \mid X]=1-\eta .
$$

**Note (addendum).** Mathematical completion: Requires $\eta \in (0, 1)$, scalar parameter $\theta \in \Theta \subseteq ℝ$, sample-measurable endpoints $L(X) \le U(X)$, and a proper posterior distribution ($0 \lt m(X) \lt \infty$). Conceptually, contrast `Definition 16.1` with frequentist confidence intervals (`Definition 14.1`, `Definition 14.2`): here $X$ is fixed at its observed realization and $\theta$ is integrated under $\Pi(\cdot \mid X)$, whereas in `Definition 14.1` $\theta$ is fixed and $(L(X), U(X))$ is random under $P _ {\theta}^{\otimes n}$ (the two coverages coincide asymptotically at rate $o _ {p}(1)$ under correct specification by `Theorem 16.2`, but diverge under misspecification!). Exact equality $ℙ[\theta \in [L, U] \mid X] = 1 - \eta$ is attainable for every $\eta \in (0, 1)$ whenever the posterior CDF $\theta \mapsto ℙ[\theta^{\prime} \le \theta \mid X]$ is continuous (in particular, whenever $\theta \mid X$ admits a Lebesgue density $\pi(\theta \mid X)$, e.g. via the equal-tailed quantile interval $[q _ {\eta/2}(\theta \mid X), q _ {1 - \eta/2}(\theta \mid X)]$); for discrete or mixed posteriors with atoms, one relaxes equality to $ℙ[\theta \in C \mid X] \ge 1 - \eta$.

**Note.** C is the interval computed from the data. The following paragraph evaluates its probability by integrating the posterior over C. Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 473-477; manuscript p. 328.
