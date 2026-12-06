[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.2 mean and log wages)

**Depends on:** Definition (2.2 expectation)

**Statement.**
The expectation is a convenient measure of central tendency because it is a linear operator and arises naturally in many economic models. A disadvantage of the expectation is that it is not robust ${ }^{3}$ especially in the presence of substantial skewness or thick tails, both which are features of the wage distribution as can be seen in Figure 2.1(a). Another way of viewing this is that $64 {\char"25}$ of workers earn less than the mean wage of &#8203;\$23.90, suggesting that it is incorrect to describe the mean &#8203;\$23.90 as a "typical" wage rate.

In this context it is useful to transform the data by taking the natural logarithm ${ }^{4}$. Figure 2.1(b) shows the density of log hourly wages $\log(\mathit{wage})$ for the same population. The density of log wages is less skewed and fat-tailed than the density of the level of wages, so its mean

$$
    𝔼[\log (\mathit{wage})]=2.95
$$

is a better (more robust) measure ${ }^{5}$ of central tendency of the distribution. For this reason, wage regressions typically use log wages as a dependent variable rather than the level of wages.

${ }^{3}$ The expectation is sensitive to pertubations in the tails of the distribution.

${ }^{4}$ Throughout the text, we will use $\log (y)$ or $\log y$ to denote the natural logarithm of $y$.

${ }^{5}$ More precisely, the geometric mean $\exp (𝔼[\log W])={\char"24} 19.11$ is a robust measure of central tendency.

**Note (addendum).** Mathematical completion: In Footnote 5, $\exp(2.95) = 19.10595\ldots \approx {\char"24}19.11$, and the strict inequality $\exp(𝔼[\log(\mathit{wage})]) = {\char"24}19.11 \lt {\char"24}23.90 = 𝔼[\mathit{wage}]$ is a necessary consequence of `Result (Jensen's Inequality B.27)` applied to strictly convex $g(u) = e^{u}$ for any non-degenerate positive random variable $\mathit{wage} \gt 0$ with $𝔼[\mathit{wage}] \lt \infty$ and $𝔼\vert\log(\mathit{wage})\vert \lt \infty$. Moreover, logarithmic transformation exponentially compresses upper tails: if $\mathit{wage} \gt 0$ satisfies $𝔼[\mathit{wage}^{\delta}] \lt \infty$ and $𝔼[\mathit{wage}^{-\delta}] \lt \infty$ for any ${\delta \gt 0}$ (even with infinite variance $𝔼[\mathit{wage}^{2}] = \infty$, as in Pareto tails with index $\alpha \in (0, 2]$), then $𝔼[\vert\log(\mathit{wage})\vert^{r}] \lt \infty$ for every $r \in (0, \infty)$.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 60-68, 2160-2164; manuscript p. 13-14.
