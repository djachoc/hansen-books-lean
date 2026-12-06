[Econometrics: records](../README.md) / [`examples_ch05`](README.md)

### Example (5.10 uninformative confidence interval)

**Depends on:** Definition (5.10 confidence interval and coverage probability)

**Statement.**
There is not a unique method to construct confidence intervals. For example, one simple (yet silly) interval is

$$
    \widehat{C}=\left\lbrace\begin{array}{cc}
    ℝ & \text { with probability } 1-\alpha \cr
    \lbrace\widehat{\beta}\rbrace & \text { with probability } \alpha .
    \end{array}\right.
$$

If $\widehat{\beta}$ has a continuous distribution, then by construction $ℙ[\beta \in \widehat{C}]=1-\alpha$, so this confidence interval has perfect coverage. However, $\widehat{C}$ is uninformative about $\widehat{\beta}$ and is therefore not useful.

**Note (printed slip).** The last sentence prints $\text{“}\widehat{C}$ is uninformative about $\widehat{\beta}$”. Read “uninformative about $\beta$”, the coefficient the interval is meant to cover.

**Note (addendum).** Mathematical completion: Formalizing (5.10)'s randomized construction on a probability space $(\Omega, ℱ, ℙ)$ introduces an auxiliary randomization variable $W \sim \mathrm{Bernoulli}(1 - \alpha)$ ($\alpha \in [0, 1]$) with $\widehat{C} = ℝ$ on $\lbrace W = 1\rbrace$ and $\widehat{C} = \lbrace\widehat{\beta}\rbrace$ on $\lbrace W = 0\rbrace$. Partitioning over $\lbrace W = 1\rbrace$ and $\lbrace W = 0\rbrace$ gives $ℙ[\beta \in \widehat{C}] = ℙ[W = 1] + ℙ[W = 0,\thinspace \widehat{\beta} = \beta]$; when $\widehat{\beta}$ has a continuous (atomless) distribution so $ℙ[\widehat{\beta} = \beta] = 0$, $0 \le ℙ[W = 0,\thinspace \widehat{\beta} = \beta] \le ℙ[\widehat{\beta} = \beta] = 0$ yields $ℙ[\beta \in \widehat{C}] = 1 - \alpha$ identically (even without requiring $W \perp \widehat{\beta}$, whereas if $ℙ[\widehat{\beta} = \beta] \gt 0$ and $W \perp \widehat{\beta}$, coverage is $(1 - \alpha) + \alpha ℙ[\widehat{\beta} = \beta] \gt 1 - \alpha$), while its expected Lebesgue length is $(1 - \alpha)\cdot(+\infty) + \alpha\cdot 0 = +\infty$ for every $\alpha \in [0, 1)$.

**Note.** Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 437-446; manuscript p. 148.
