[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.13 local misspecification)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
An alternative approach to the asymptotic distribution theory under misspecification uses the concept of local alternatives. It is a technical device which might seem a bit artificial but it is a powerful method to derive useful distributional approximations in a wide variety of contexts. The idea is to index the true coefficient $\beta _ {n}$ by $n$ via the relationship

$$
    𝑹^{\prime} \beta _ {n}=𝒄+\delta n^{-1 / 2} . \qquad (8.41)
$$

for some $\delta \in ℝ^{q}$. Equation (8.41) specifies that $\beta _ {n}$ violates (8.1) and thus the constraint is misspecified. However, the constraint is "close" to correct as the difference $𝑹^{\prime} \beta _ {n}-𝒄=\delta n^{-1 / 2}$ is "small" in the sense that it decreases with the sample size $n$. We call (8.41) **local misspecification**.

The asymptotic theory is derived as $n \rightarrow \infty$ under the sequence of probability distributions with the coefficients $\beta _ {n}$. The way to think about this is that the true value of the parameter is $\beta _ {n}$ and it is "close" to satisfying (8.1). The reason why the deviation is proportional to $n^{-1 / 2}$ is because this is the only choice under which the localizing parameter $\delta$ appears in the asymptotic distribution but does not dominate it. The best way to see this is to work through the asymptotic approximation.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: In `StatLean` measure-theoretic terms, local misspecification specifies a triangular array of probability models $\lbrace ℙ _ {n}\rbrace _ {n \ge 1}$ under which row $n$ consists of observations $(Y _ {n i}, X _ {n i}) _ {i=1}^{n}$ satisfying $Y _ {ni} = X _ {ni}^{\prime}\beta _ {n} + e _ {ni}$, $𝔼 _ {n}[X _ {n i}e _ {n i}] = 0$, and $𝑹^{\prime}\beta _ {n} = 𝒄 + \delta n^{-1/2}$ ($\delta \in ℝ^{q}$ fixed, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, e.g. $\beta _ {n} = \beta _ {0} + 𝑹(𝑹^{\prime}𝑹)^{-1}\delta n^{-1/2} \to \beta _ {0}$). For a general Pitman drift $𝑹^{\prime}\beta _ {n} - 𝒄 = \delta n^{-\alpha}$ (${\delta \ne 0}$): if $\alpha \gt 1/2$, $\sqrt{n}(𝑹^{\prime}\beta _ {n} - 𝒄) \to 0$ so asymptotic bias vanishes at $\sqrt{n}$ scale; if $0 \le \alpha \lt 1/2$, $\Vert\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta _ {n})\Vert \asymp n^{1/2 - \alpha} \to \infty$ so bias dominates sampling noise; only $\alpha = 1/2$ yields a finite nonzero asymptotic bias alongside $O _ {p}(1)$ normal sampling variation.

**Note.** Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 873-881; manuscript p. 214.
