[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.7 sufficient conditions for conjugacy)

**Depends on:** Definition (16.7 conjugate prior), Definition (16.7 proportionality to a density), Definition (16.3 posterior density)

**Regime.** Likelihood kernel in the prior family, with that family closed under products up to proportionality. No moment condition.

**Delivers.** The posterior belongs to the same parametric family as the prior.

**Statement.**
We deduce that the posterior and prior will be members of the same parametric family when two conditions hold:

1. The likelihood viewed as a function of the parameters $\theta$ is proportional to $\pi(\theta \mid \alpha)$ for some $\alpha$.
2. The product $\pi\left(\theta \mid \alpha _ {1}\right) \pi\left(\theta \mid \alpha _ {2}\right)$ is proportional to $\pi(\theta \mid \alpha)$ for some $\alpha$.

**Proof.**
The formula

$$
    \pi(\theta \mid X)=\frac{L _ {n}(X \mid \theta) \pi(\theta \mid \alpha)}{m(X)}
$$

shows that the posterior is proportional to the product of the likelihood and prior.

These conditions imply the posterior is proportional to $\pi(\theta \mid \alpha)$ and consequently the prior is conjugate to the likelihood.

**Note (addendum).** Mathematical completion: Disambiguating the three distinct roles played by $\alpha$ across hyperparameter space $𝒜$, suppose that for sample $X$ and prior hyperparameter $\alpha _ {0} \in 𝒜$: (1) $L _ {n}(X \mid \theta) = c _ {1}(X)\pi(\theta \mid \alpha _ {\mathrm{lik}}(X))$ $\nu _ {\Theta}$-a.e. with $c _ {1}(X) \in (0, \infty)$ and $\alpha _ {\mathrm{lik}}(X) \in 𝒜$, and (2) $\pi(\theta \mid \alpha _ {\mathrm{lik}}(X))\pi(\theta \mid \alpha _ {0}) = c _ {2}(X, \alpha _ {0})\pi(\theta \mid \alpha _ {\ast}(X, \alpha _ {0}))$ $\nu _ {\Theta}$-a.e. with $c _ {2}(X, \alpha _ {0}) \in (0, \infty)$ and $\alpha _ {\ast}(X, \alpha _ {0}) \in 𝒜$. Multiplying gives $L _ {n}(X \mid \theta)\pi(\theta \mid \alpha _ {0}) = c _ {1}(X)c _ {2}(X, \alpha _ {0})\pi(\theta \mid \alpha _ {\ast}(X, \alpha _ {0}))$ $\nu _ {\Theta}$-a.e.; integrating over $\Theta$ immediately proves posterior propriety $m(X) = c _ {1}(X)c _ {2}(X, \alpha _ {0}) \in (0, \infty)$, and dividing by $m(X)$ gives $\pi(\theta \mid X, \alpha _ {0}) = \pi(\theta \mid \alpha _ {\ast}(X, \alpha _ {0}))$ $\nu _ {\Theta}$-a.e. Note that condition 2 typically holds only on an integrable subdomain of $𝒜 \times 𝒜$ (such as $\alpha _ {1} + \alpha _ {2} \gt 1$ in `Example (16.7 Beta)` and `Example (16.7 Gamma)`), and condition 1 is sufficient but *not necessary* for conjugacy: when $n = 1$ in `Result (16.9 joint posterior of mean and precision)` or `Exercise 16.7`, $L _ {1}(X \mid \theta)$ alone is not integrable in $\theta$, yet $L _ {1}(X \mid \theta)\pi(\theta \mid \alpha _ {0})$ is proportional to a proper member of the conjugate family.

**Note.** The section applies the posterior formula immediately before the two conditions and draws the conclusion just after them. Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 211-214; proof lines 204-210, 216-216; manuscript p. 321.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L69-L107). Also: [`result_16_7_sufficient_conditions_conjugacy`](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L28-L67)
