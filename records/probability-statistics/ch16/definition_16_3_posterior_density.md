[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.3 posterior density)

**Depends on:** Definition (16.2 prior), Definition (16.3 marginal likelihood)

**Statement.**
Bayes Rule states that the conditional density of the parameters given $X=x$ is

$$
    \pi(\theta \mid x)=\frac{f(x, \theta)}{\int _ {\Theta} f(x, \theta) d \theta}=\frac{L _ {n}(x \mid \theta) \pi(\theta)}{m(x)} .
$$

This is conditional on $X=x$. Because of this many authors describe Bayesian analysis as treating the data as fixed. This is not quite right but if it helps the intuition that’s okay. The correct statement is that Bayesian analysis is conditional on the data.

Evaluated at the observations $X$ this conditional density is called the **posterior density** of $\theta$, or more simply the **posterior**.

$$
    \pi(\theta \mid X)=\frac{f(X, \theta)}{\int _ {\Theta} f(X, \theta) d \theta}=\frac{L _ {n}(X \mid \theta) \pi(\theta)}{m(X)} .
$$

The labels “prior” and “posterior” convey that the prior $\pi(\theta)$ is the distribution for $\theta$ before observing the data, and the posterior $\pi(\theta \mid X)$ is the distribution for $\theta$ after observing the data.

**Note (addendum).** Mathematical completion: Under the joint measurability and proper-prior hypotheses of `Definition (16.2 marginal density)`, Bayes' formula (`Theorem 4.4`) gives a valid probability density $\pi(\theta \mid x) = L _ {n}(x \mid \theta)\pi(\theta)/m(x)$ on $(\Theta, ℬ _ {\Theta}, \nu _ {\Theta})$ for every $x \in E := \lbrace x \in 𝒳^{n} : 0 \lt m(x) \lt \infty\rbrace$, where $P _ {X}(E) = 1$ by Bass (2024, Theorem 11.3); setting $\pi(\cdot \mid x) := \pi(\cdot)$ for $x \notin E$ constructs a globally defined Markov kernel / regular conditional distribution of $\theta$ given $X$ on standard Borel $\Theta$ (Kallenberg (2005, Theorem A5.1)). By contrast, when $\pi : \Theta \to [0, \infty)$ is an improper $\sigma$-finite prior ($\int _ {\Theta} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = \infty$; Robert and Casella (2004, Section 1.2)), Tonelli's theorem no longer forces $m(x) \lt \infty$, so posterior propriety $0 \lt m(x) \lt \infty$ is a nontrivial sample-size-dependent integrability condition: (a) for Bernoulli sampling on $\Theta = (0, 1)$ under Haldane's prior $\pi(p) = p^{-1}(1-p)^{-1}$, $m(X) = \int _ {0}^{1} p^{S _ {n}-1}(1-p)^{n-S _ {n}-1}\thinspace dp \lt \infty$ holds if and only if $1 \le S _ {n} \le n - 1$ (impossible for $n = 1$), whereas Jeffreys's prior $\pi(p) \propto p^{-1/2}(1-p)^{-1/2}$ is proper $\mathop{\mathrm{beta}}\nolimits(1/2, 1/2)$ for all $n \ge 0$; (b) for $\mathrm{N}(\mu, \nu^{-1})$ with known ${\nu \gt 0}$ and flat prior $\pi(\mu) = 1$ on $ℝ$, $0 \lt m(X) \lt \infty$ holds if and only if $n \ge 1$, giving $\mu \mid X \sim \mathrm{N}(\bar{X} _ {n}, (n\nu)^{-1})$; and (c) for $\mathrm{N}(\mu, \sigma^{2})$ with unknown $(\mu, \sigma^{2})$ under Jeffreys's location-scale prior $\pi(\mu, \sigma^{2}) \propto \sigma^{-2}$ (equivalently $\pi(\mu, \nu) \propto \nu^{-1}$ on $ℝ \times (0, \infty){}$), $n = 1$ yields $m(X _ {1}) = \int _ {0}^{\infty} (2\pi)^{-1/2}\nu^{-1/2}(\int _ {-\infty}^{\infty} e^{-\nu(X _ {1}-\mu)^{2}/2}\thinspace d\mu)\thinspace d\nu = \int _ {0}^{\infty} \nu^{-1}\thinspace d\nu = \infty$ (improper!), whereas for $n \ge 2$ with $s^{2} = (n-1)^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \gt 0$ ($P _ {\mu,\sigma^{2}}$-a.s.), $m(X) = (2\pi)^{-(n-1)/2}n^{-1/2}\Gamma(\frac{n-1}{2})(\frac{1}{2}(n-1)s^{2})^{-(n-1)/2} \in (0, \infty)$ is proper. Moreover, even if all full conditional densities are proper, an improper joint posterior ($m(x) = \infty$) renders any Gibbs sampler non-positive-recurrent (Hobert and Casella (1996); Robert and Casella (2004, Result (a Gibbs sampler for an improper posterior is not positive recurrent))).

**Note.** Section 16.3 Posterior Density. Source passage: Ch_16/Ch_16.md, lines 66-80; manuscript p. 318.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hobert, James P. and George Casella (1996): “The effect of improper priors on Gibbs sampling in hierarchical linear mixed models,” *Journal of the American Statistical Association*, 91, 1461-1473. · [DOI 10.1080/01621459.1996.10476714](https://doi.org/10.1080/01621459.1996.10476714) (3) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158) (4) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)
