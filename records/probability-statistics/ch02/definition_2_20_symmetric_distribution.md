[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.20 symmetric distribution)

**Depends on:** Definition 2.7, Definition 2.9

**Statement.**
We say that a distribution of a random variable is **symmetric** about 0 if the distribution function satisfies

$$
    F(x)=1-F(-x) .
$$

If $X$ has a density $f(x), X$ is symmetric about 0 if

$$
    f(x)=f(-x) .
$$

**Note (addendum).** The criterion F(x) = 1 − F(−x) holds at every x only for a distribution with no point masses. A symmetric distribution with atoms fails it at the atoms: for X = 1 or −1 with probability 1/2 each, F(1) = 1 while 1 − F(−1) = 1/2. For a general distribution, symmetry about 0 means that X and −X have the same distribution, that is F(x) = 1 − F(−x) + P[X = −x] for every x.

**Note (addendum).** Mathematical completion: Complementing the existing addendum on CDF symmetry ($F(x) = 1 - F(-x) + ℙ[X = -x] = 1 - F((-x)-)$ for all $x \in ℝ$, i.e., $-X \stackrel{d}{=} X$), for an absolutely continuous random variable $X$ with density $f$, symmetry of the distribution about ${0}$ is equivalent to $f(x) = f(-x)$ for *Lebesgue-almost every* $x \in ℝ$: changing $f$ on a Lebesgue-null set—such as a single point $x _ {0} \ne 0$—breaks pointwise $f(x) = f(-x)$ without changing $ℙ _ {X}$, while if $f(x) = f(-x)$ $\lambda$-a.e. then $F _ {-X}(x) = ℙ[X \ge -x] = \int _ {-x}^{\infty}f(u)\thinspace du = \int _ {-\infty}^{x}f(-t)\thinspace dt = \int _ {-\infty}^{x}f(t)\thinspace dt = F _ {X}(x)$ for all $x \in ℝ$ (and conversely $F _ {-X} = F _ {X}$ implies $\int _ {-\infty}^{x}(f(-t) - f(t))\thinspace dt = 0$ for all $x$, whence $f(-x) = f(x)$ $\lambda$-a.e. by Bass (2024, Corollary 8.3)).

**Note.** Section 2.20 Symmetric Distributions. Source passage: Ch_02/Ch_02.md, lines 988-998; manuscript p. 45.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
