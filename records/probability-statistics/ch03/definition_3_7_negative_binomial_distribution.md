[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.7 negative binomial distribution)

**Depends on:** none

**Statement.**
A limitation of the Poisson model for count data is that the single parameter $\lambda$ controls both the mean and variance. An alternative is the **Negative Binomial**.

$$
    \begin{aligned}
    \pi(x \mid r, p) & =\binom{x+r-1}{x} p^{x}(1-p)^{r}, \quad x=0,1,2 \ldots, \cr
    0 & \lt p\lt1 \cr
    r & \gt0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $r \gt 0$ may be any positive real number (not merely an integer), the coefficient $\binom{x+r-1}{x}$ for $x \in ℕ _ {0}$ is defined via the rising factorial / gamma function (Definition A.20 and part 2 of Theorem A.28) as $\binom{x+r-1}{x} := \frac{\prod _ {j=0}^{x-1}(r+j)}{x!} = \frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)}$ (equal to ${1}$ at $x = 0$, with $\pi(x \mid r, p) = 0$ for $x \notin ℕ _ {0}$; Johnson, Kemp, and Kotz (2005, Chapter 5)). For $r \gt 0$ and $0 \lt p \lt 1$, $\pi(x \mid r, p) \gt 0$ on $ℕ _ {0}$ and normalization $\sum _ {x=0}^{\infty} \frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)} p^{x}(1-p)^{r} = (1-p)^{-r}(1-p)^{r} = 1$ follows either from Newton's binomial series $(1-p)^{-r} = \sum _ {x=0}^{\infty} \frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)}p^{x}$ on $\vert p\vert \lt 1$, or probabilistically as a Poisson–Gamma mixture: if $\Lambda \sim \mathop{\mathrm{gamma}}\nolimits(r, \frac{1-p}{p})$ (`Definition (3.17 gamma distribution)`) and $X \mid \Lambda \sim \mathop{\mathrm{Poisson}}\nolimits(\Lambda)$ (`Definition (3.6 Poisson distribution)`), part 3 of Theorem A.28 gives $ℙ[X = x] = \int _ {0}^{\infty} \frac{e^{-\lambda}\lambda^{x}}{x!}\frac{((1-p)/p)^{r}}{\Gamma(r)}\lambda^{r-1}e^{-\lambda(1-p)/p}\thinspace d\lambda = \frac{((1-p)/p)^{r}}{x!\thinspace\Gamma(r)}\int _ {0}^{\infty} \lambda^{(x+r)-1}e^{-\lambda/p}\thinspace d\lambda = \frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)}p^{x}(1-p)^{r}$, and summing over $x \in ℕ _ {0}$ via Tonelli's Theorem (Bass (2024, Theorem 11.3); equivalently `Theorem A.25` applied to the increasing partial sums) yields ${1}$, directly underlying companion `hansen_2022_econometrics :: Definition (26.11 negative binomial regression model)`. Note the parameterization convention: for integer $r \ge 1$, $X \in \lbrace0, 1, 2, \dots\rbrace$ counts $\text{probability-}p$ events before the $r$-th $\text{probability-}(1-p)$ event; at $r = 1$ this gives the geometric distribution $\pi(x \mid 1, p) = p^{x}(1-p)$ on ${\lbrace0, 1, 2, \dots\rbrace}$ (whereas the trial-number geometric convention $Y = X + 1$ on ${\lbrace1, 2, \dots\rbrace}$ has PMF $p^{y-1}(1-p)$, mean ${1}/(1-p)$, and the same variance $p/(1-p)^{2}$).

**Note.** Section 3.7 Negative Binomial Distribution. Source passage: Ch_03/Ch_03.md, lines 156-164; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Adrienne W. Kemp, and Samuel Kotz (2005): *Univariate Discrete Distributions*, Third Edition, Wiley. · [DOI 10.1002/0471715816](https://doi.org/10.1002/0471715816)
