[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.8 linear estimator)

**Depends on:** none

**Statement.**
Their versions of the Theorem restricted attention to **linear** estimators of $\beta$, which are estimators that can be written as $\widetilde{\beta}=𝑨^{\prime} 𝒀$, where $𝑨=𝑨(𝑿)$ is an $m \times n$ function of the regressors $𝑿$. Linearity in this context means "linear in $𝒀$ ".

**Note (printed slip).** The text describes A = A(X) as an m × n function of the regressors. For the product A′Y to be defined with Y an n × 1 vector, A must be n × m, where m is the number of coefficients (written k elsewhere in the chapter): compare the n × r matrix A in (4.9) and the condition A′X = I_k used in the derivation that follows.

**Note (addendum).** Mathematical completion: With $𝒀 \in ℝ^{n}$ and $\beta \in ℝ^{k}$, $𝑨 = 𝑨(𝑿)$ has dimension $n \times k$ (see printed-slip note) and must be $\sigma(𝑿)$-measurable (not depending on $𝒀$ or unknown parameters). Broadening the class to estimators that are **affine** in $𝒀$, $\widetilde{\beta} = 𝒂(𝑿) + 𝑨(𝑿)'𝒀$ with $\sigma(𝑿)$-measurable $𝒂(𝑿) \in ℝ^{k}$, adds no new unbiased estimators: requiring $𝔼[\widetilde{\beta} \mid 𝑿] = 𝒂(𝑿) + 𝑨(𝑿)'𝑿\beta = \beta$ for all $\beta \in ℝ^{k}$ at $\beta = 𝟎$ forces $𝒂(𝑿) = 𝟎$, and testing $\beta = 𝒆 _ {1}, \dots, 𝒆 _ {k}$ forces $𝑨(𝑿)'𝑿 = 𝑰 _ {k}$.

**Note.** Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 377-377; manuscript p. 105.
