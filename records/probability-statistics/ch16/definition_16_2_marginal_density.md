[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.2 marginal density)

**Depends on:** Definition (16.2 prior)

**Statement.**
The joint density of $X$ and $\theta$ is

$$
    f(x, \theta)=f(x \mid \theta) \pi(\theta) .
$$

This is a standard factorization of a joint density into the product of a conditional $f(x \mid \theta)$ and marginal $\pi(\theta)$. The implied **marginal density** of $X$ is obtained by integrating over $\theta$

$$
    m(x)=\int _ {\Theta} f(x, \theta) d \theta.
$$

The joint distribution for $n$ independent draws $X=\left(X _ {1}, \ldots, X _ {n}\right)$ from $f(x \mid \theta)$ is

$$
    L _ {n}(x \mid \theta)=\prod _ {i=1}^{n} f\left(x _ {i} \mid \theta\right)
$$

where $x=\left(x _ {1}, \ldots, x _ {n}\right)$. The joint density of $X$ and $\theta$ is

$$
    f(x, \theta)=L _ {n}(x \mid \theta) \pi(\theta) .
$$

The marginal density of $X$ is

$$
    m(x)=\int _ {\Theta} f(x, \theta) d \theta=\int _ {\Theta} L _ {n}(x \mid \theta) \pi(\theta) d \theta.
$$

**Note (addendum).** Mathematical completion: Let $(𝒳, 𝒜, \mu)$ and $(\Theta, ℬ _ {\Theta}, \nu _ {\Theta})$ be $\sigma$-finite measure spaces, suppose $(x _ {i}, \theta) \mapsto f(x _ {i} \mid \theta) \ge 0$ is $𝒜 \otimes ℬ _ {\Theta}$-measurable with $\int _ {𝒳} f(u \mid \theta)\thinspace d\mu(u) = 1$ for all $\theta \in \Theta$, and let $\pi : \Theta \to [0, \infty)$ be a $ℬ _ {\Theta}$-measurable proper prior density ($\int _ {\Theta} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = 1$). For $n \ge 1$ conditionally independent draws on $(𝒳^{n}, 𝒜^{\otimes n}, \mu^{\otimes n})$, $(x, \theta) \mapsto L _ {n}(x \mid \theta)\pi(\theta) = (\prod _ {i=1}^{n} f(x _ {i} \mid \theta))\pi(\theta)$ is $𝒜^{\otimes n} \otimes ℬ _ {\Theta}$-measurable and nonnegative, so by the Fubini-Tonelli theorem (Bass (2024, Theorem 11.3)), $x \mapsto m(x) = \int _ {\Theta} L _ {n}(x \mid \theta)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta) \in [0, \infty]$ is $𝒜^{\otimes n}$-measurable (Bass (2024, Proposition 11.2)) and satisfies $\int _ {𝒳^{n}} m(x)\thinspace d\mu^{\otimes n}(x) = \int _ {\Theta} (\prod _ {i=1}^{n} \int _ {𝒳} f(x _ {i} \mid \theta)\thinspace d\mu(x _ {i}))\pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = \int _ {\Theta} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = 1$. Hence $m$ is a valid probability density for $X$ with respect to $\mu^{\otimes n}$ (`Theorem 2.3`), $m(x) \lt \infty$ holds $\mu^{\otimes n}$-almost everywhere, and under the marginal law $dP _ {X} = m\thinspace d\mu^{\otimes n}$ we have $P _ {X}(\lbrace x \in 𝒳^{n} : m(x) = 0\rbrace) = \int _ {\lbrace m=0\rbrace} m\thinspace d\mu^{\otimes n} = 0$, proving $0 \lt m(X) \lt \infty$ $P _ {X}$-almost surely (and consequently $P _ {\theta}^{\otimes n}$-almost surely for $\Pi$-almost every $\theta \in \Theta$).

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 28-38, 42-58; manuscript p. 317-318.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
