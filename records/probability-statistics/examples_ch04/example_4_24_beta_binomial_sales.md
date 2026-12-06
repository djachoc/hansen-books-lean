[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.24 beta-binomial sales)

**Depends on:** Definition (4.24 hierarchical distribution)

**Statement.**
**Beta-Binomial**. Returning to the retail sales model, again assume that sales given customers is binomial, but now consider the case that the probability $p$ of a sale is heterogeneous. This can be modeled by treating $p$ as random. A simple model appropriate for a probability is $p \sim \mathop{\mathrm{beta}}\nolimits(\alpha, \beta)$. The hierarchical model is

$$
    \begin{aligned}
    & X \mid N \sim \mathop{\mathrm{binomial}}\nolimits(N, p) \cr
    & p \sim \mathop{\mathrm{beta}}\nolimits(\alpha, \beta) .
    \end{aligned}
$$

The marginal distribution of $X$ is

$$
    \begin{aligned}
    ℙ[X=x] & =\int _ {0}^{1}\binom{N}{x} p^{x}(1-p)^{N-x} \frac{p^{\alpha-1}(1-p)^{\beta-1}}{B(\alpha, \beta)} d p \cr
    & =\frac{B(x+\alpha, N-x+\beta)}{B(\alpha, \beta)}\binom{N}{x}
    \end{aligned}
$$

for $x=0, \ldots, N$. This is different from the binomial, and is known as the **beta-binomial** distribution. It is more dispersed than the binomial distribution. The beta-binomial is used occassionally in economics.

**Note (printed slip).** The displayed hierarchy prints X &#124; N ~ binomial(N, p) with p ~ beta(α, β); since p is the random parameter (with N fixed), read X &#124; p ~ binomial(N, p) (or X &#124; N, p ~ binomial(N, p)), as used in the marginal integral.

**Note (addendum).** Mathematical completion: Complementing the printed conditioning slip, assume $N \in \lbrace1, 2, \ldots\rbrace$ and ${\alpha \gt 0, \beta \gt 0}$ (`Definition (3.20 beta distribution and beta function)`, so $x + \alpha \gt 0$ and $N - x + \beta \gt 0$ for all $x \in \lbrace0, \ldots, N\rbrace$). To prove the asserted overdispersion relative to $\mathop{\mathrm{binomial}}\nolimits(N, \bar{p})$ at the matched mean $\bar{p} := 𝔼[p] = \frac{\alpha}{\alpha + \beta}$ (where $\mathop{\mathrm{var}}\nolimits[p] = \frac{\alpha\beta}{(\alpha + \beta)^{2}(\alpha + \beta + 1)} \gt 0$ by `Result (3.20 beta moments)`), `Theorem 4.13` gives $𝔼[X] = 𝔼[𝔼[X \mid p]] = 𝔼[Np] = N\bar{p}$ (`Result (3.4 binomial moments)`), and `Theorem 4.14` gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[Np(1 - p)] + \mathop{\mathrm{var}}\nolimits[Np] = N(\bar{p}(1 - \bar{p}) - \mathop{\mathrm{var}}\nolimits[p]) + N^{2}\mathop{\mathrm{var}}\nolimits[p] = N\bar{p}(1 - \bar{p}) + N(N - 1)\mathop{\mathrm{var}}\nolimits[p] = N\bar{p}(1 - \bar{p})\frac{\alpha + \beta + N}{\alpha + \beta + 1}$; thus $X$ is strictly more dispersed than $\mathop{\mathrm{binomial}}\nolimits(N, \bar{p})$ for every $N \ge 2$ (whereas for $N = 1$, $X \sim \mathop{\mathrm{Bernoulli}}\nolimits(\bar{p})$ has identical variance $\bar{p}(1 - \bar{p}){}$).

**Note.** Sections 3.4 and 3.20 define the binomial and beta laws and the beta normalizing constant. Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1460-1478; manuscript p. 106-107.
