[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.7 efficient score)

**Depends on:** Definition 10.2, Definition (10.7 likelihood score)

**Statement.**
The **efficient score** is the derivative of the log-likelihood for a single observation, evaluated at the random vector $X$ and the true parameter vector

$$
    S=\frac{\partial}{\partial \theta} \log f\left(X \mid \theta _ {0}\right) .
$$

**Note (addendum).** Mathematical completion: Requires $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and $P _ {\theta _ {0}}$-almost sure differentiability of $\theta \mapsto f(X \mid \theta)$ at $\theta _ {0}$ (strict positivity $f(X \mid \theta _ {0}) \gt 0$ holds $P _ {\theta _ {0}}$-almost surely automatically since $\int _ {\lbrace x : f(x \mid \theta _ {0}) = 0\rbrace} f(x \mid \theta _ {0})\thinspace d\mu(x) = 0$). If $(x, \theta) \mapsto f(x \mid \theta)$ is $ℬ$-measurable in $x$ and differentiable in $\theta$ near $\theta _ {0}$, $S$ is $ℬ$-measurable as a pointwise limit of measurable rational difference quotients (Bass (2024, Proposition 5.8)). Under mis-specification in Sections 10.18–10.19, the same formula $S = \frac{\partial}{\partial \theta}\log f(X \mid \theta _ {0})$ is evaluated at the pseudo-true parameter $\theta _ {0}$, requiring $P _ {0}(\lbrace x : f(x \mid \theta _ {0}) \gt 0\rbrace) = 1$.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 453-457; manuscript p. 203.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
