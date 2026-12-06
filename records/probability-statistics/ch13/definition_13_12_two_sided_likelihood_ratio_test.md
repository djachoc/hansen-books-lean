[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.12 two-sided likelihood ratio test)

**Depends on:** Definition 13.4

**Statement.**
We now consider two-sided alternatives $ℍ _ {1}: \theta \neq \theta _ {0}$. The log-likelihood under $ℍ _ {1}$ is the unrestricted maximum. Let $\widehat{\theta}$ be the MLE which maximizes $\ell _ {n}(\theta)$. Then the maximized likelihood is $\ell _ {n}(\widehat{\theta})$. The likelihood ratio statistic of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ is twice the difference in the maximized log-likelihoods

$$
    \mathrm{LR} _ {n}=2\left(\ell _ {n}(\widehat{\theta})-\ell _ {n}\left(\theta _ {0}\right)\right) .
$$

The test accepts $ℍ _ {0}$ if $\mathrm{LR} _ {n} \leq c$ for some $c$ and rejects $ℍ _ {0}$ if $\mathrm{LR} _ {n}\gt c$.

**Note (printed slip).** The paragraph calls ℓₙ at the MLE the maximized likelihood. The expression and test use the maximized log-likelihood.

**Note (addendum).** Mathematical completion: Well-posedness requires $\theta _ {0} \in \Theta$ with $\ell _ {n}(\theta _ {0}) \in ℝ$; more generally, even when an unconstrained MLE $\widehat{\theta} \in \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \ell _ {n}(\theta)$ fails to exist or is non-unique, one defines $\mathrm{LR} _ {n} := 2(\sup _ {\theta \in \Theta} \ell _ {n}(\theta) - \ell _ {n}(\theta _ {0})) \in [0, \infty]$ (compare `hansen_2022_econometrics :: Definition (9.11 criterion-based statistic)`). Note two exact finite-sample properties: (1) since $\theta _ {0} \in \Theta$, $\sup _ {\theta \in \Theta} \ell _ {n}(\theta) \ge \ell _ {n}(\theta _ {0})$, so $\mathrm{LR} _ {n} \ge 0$ identically (and whenever $\theta \mapsto \ell _ {n}(\theta)$ is continuous at a non-isolated point $\theta _ {0} \in \Theta$, $\sup _ {\theta \in \Theta \setminus \lbrace\theta _ {0}\rbrace} \ell _ {n}(\theta) = \sup _ {\theta \in \Theta} \ell _ {n}(\theta){}$); and (2) for any bijection $g : \Theta \to \Phi$ defining $\ell _ {n}^{\ast}(\phi) := \ell _ {n}(g^{-1}(\phi))$, $\sup _ {\phi \in \Phi} \ell _ {n}^{\ast}(\phi) - \ell _ {n}^{\ast}(g(\theta _ {0})) = \sup _ {\theta \in \Theta} \ell _ {n}(\theta) - \ell _ {n}(\theta _ {0})$, so $\mathrm{LR} _ {n}$ is identically invariant to reparameterizations in every finite sample.

**Note.** Section 13.10 introduces ℓₙ as the sample log-likelihood. Section 13.12 Likelihood Ratio Test Against Composite Alternatives. Source passage: Ch_13/Ch_13.md, lines 494-500; manuscript p. 287.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
