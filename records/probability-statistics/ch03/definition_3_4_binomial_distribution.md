[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.4 binomial distribution)

**Depends on:** Definition (3.2 Bernoulli distribution)

**Statement.**
A **Binomial** random variable has support $\lbrace0,1, \ldots, n\rbrace$ and probability mass function

$$
    \begin{aligned}
    \pi(x \mid n, p) & =\binom{n}{x} p^{x}(1-p)^{n-x}, \quad x=0,1, \ldots, n \cr
    0 & \lt p\lt1 .
    \end{aligned}
$$

The binomial random variable equals the outcome of $n$ independent Bernoulli trials.
If you flip a coin $n$ times, the number of heads has a binomial distribution.

**Note (addendum).** Mathematical completion: Requires an integer trial count $n \in \lbrace1, 2, \dots\rbrace$ (extending to $n = 0$ and $p \in [0, 1]$ under $0^{0} = 1$), with $\pi(x \mid n, p) = 0$ for $x \notin \lbrace0, 1, \dots, n\rbrace$ (Johnson, Kemp, and Kotz (2005, Chapter 3)). Nonnegativity $\pi(x \mid n, p) \gt 0$ holds on $\lbrace0, \dots, n\rbrace$ since $\binom{n}{x} \ge 1$ and $0 \lt p \lt 1$, and normalization $\sum _ {x=0}^{n} \binom{n}{x} p^{x}(1-p)^{n-x} = (p + (1-p))^{n} = 1^{n} = 1$ follows from Theorem 1.11. More precisely, $X$ equals the sum $X = \sum _ {i=1}^{n} B _ {i}$ of $n$ mutually independent $\mathop{\mathrm{Bernoulli}}\nolimits(p)$ trials (`Definition (3.2 Bernoulli distribution)`): each binary vector $(b _ {1}, \dots, b _ {n}) \in \lbrace0, 1\rbrace^{n}$ with $\sum _ {i=1}^{n} b _ {i} = x$ has probability $\prod _ {i=1}^{n} p^{b _ {i}}(1-p)^{1-b _ {i}} = p^{x}(1-p)^{n-x}$ by independence, and summing over the $\binom{n}{x}$ such vectors gives $ℙ[X = x] = \binom{n}{x} p^{x}(1-p)^{n-x}$ (whereas sampling $n$ units without replacement from a finite dichotomous population yields the hypergeometric distribution).

**Note.** Section 3.4 Binomial Distribution. Source passage: Ch_03/Ch_03.md, lines 65-75; manuscript p. 57.

**Note (references).** (1) Johnson, Norman L., Adrienne W. Kemp, and Samuel Kotz (2005): *Univariate Discrete Distributions*, Third Edition, Wiley. · [DOI 10.1002/0471715816](https://doi.org/10.1002/0471715816)
