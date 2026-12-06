[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.6

**Depends on:** Definition (5.5 normal regression model), Theorem 5.2, Theorem 5.3

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Conditional normal law of OLS residuals and conditional independence from the coefficient estimator.

**Statement.**
**Theorem 5.6** In the normal regression model, $\widehat{𝒆} \mid 𝑿 \sim \mathrm{N}\left(0, \sigma^{2} 𝑴\right)$ and is independent of $\widehat{\beta}$.

**Referenced equations:**

$$
    \widehat{𝒆}=𝑴 𝒀=𝑴(𝑿 \beta+𝒆)=𝑴 𝒆 \qquad (3.24)
$$

$$
    𝑴 𝑿=\left(𝑰 _ {n}-𝑷\right) 𝑿=𝑿-𝑷 𝑿=𝑿-𝑿=0 . \qquad (3.21)
$$

**Proof.**
Consider the OLS residual vector. Recall from (3.24) that $\widehat{𝒆}=𝑴 𝒆$ where $𝑴=𝑰 _ {n}-𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$. This shows that $\widehat{𝒆}$ is linear in $𝒆$. So conditional on $𝑿$

$$
    \widehat{𝒆}=𝑴 𝒆 \mid 𝑿 \sim \mathrm{N}\left(0, \sigma^{2} 𝑴 𝑴\right)=\mathrm{N}\left(0, \sigma^{2} 𝑴\right)
$$

the final equality because $𝑴$ is idempotent (see Section 3.12). This shows that the residual vector has an exact normal distribution.

Furthermore, it is useful to find the joint distribution of $\widehat{\beta}$ and $\widehat{𝒆}$. This is easiest done by writing the two as a stacked linear function of the error $𝒆$. Indeed,

$$
    \binom{\widehat{\beta}-\beta}{\widehat{𝒆}}=\binom{\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆}{𝑴 𝒆}=\binom{\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}}{𝑴} 𝒆
$$

which is a linear function of $𝒆$. The vector has a joint normal distribution with covariance matrix

$$
    \left(\begin{array}{cc}
    \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} & 0 \cr
    0 & \sigma^{2} 𝑴
    \end{array}\right) .
$$

The off-diagonal block is zero because $𝑿^{\prime} 𝑴=0$ from (3.21). Since this is zero it follows that $\widehat{\beta}$ and $\widehat{𝒆}$ are statistically independent (Theorem 5.3.2).

**Note (addendum).** The independence asserted is conditional on $𝑿$: the derivation shows that, given $𝑿$, $\widehat{\beta}$ and $\widehat{𝒆}$ are jointly normal with zero covariance. With random regressors the two need not be independent unconditionally; Exercises 5.6 and 5.7 state the corresponding claims as “conditional on $𝑿$”.

**Note (addendum).** Mathematical completion: Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \ge k \ge 1$, $\sigma^{2} \ge 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$. Two points are essential for Lean 4 formalization: (1) *Singular normal law and characteristic-function independence*: Whenever $k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑴) = n - k \lt n$ (`Result (3.12 annihilator properties and trace)`), so $\sigma^{2}𝑴$ is **singular** ($\det(\sigma^{2}𝑴) = 0$) and $\widehat{𝒆} \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑴)$ is a singular multivariate normal supported on the $(n - k)$-dimensional subspace $\ker(𝑿') \subset ℝ^{n}$ with no Lebesgue density on $ℝ^{n}$. Consequently, conditional independence $\widehat{\beta} \perp \widehat{𝒆} \mid 𝑿$ cannot be proved by inverting $\sigma^{2}𝑴$ in a joint density; instead, conditional on $𝑿$, $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta}, \widehat{𝒆} \mid 𝑿) = \sigma^{2}(𝑿'𝑿)^{-1}𝑿'𝑴 = 𝟎$ implies that the joint conditional characteristic function of $(\widehat{\beta} - \beta, \widehat{𝒆})$ factors as $\exp\bigl(-\frac{\sigma^{2}}{2}t'(𝑿'𝑿)^{-1}t\bigr)\exp\bigl(-\frac{\sigma^{2}}{2}s'𝑴s\bigr)$ for all $(t, s) \in ℝ^{k} \times ℝ^{n}$, yielding $\widehat{\beta} \perp \widehat{𝒆} \mid 𝑿$ by the singular-covariance version of `hansen_2022_probabilitystatistics :: Theorem 5.13`. (2) *Counterexample to unconditional independence*: With random $𝑿$, $\widehat{\beta}$ and $\widehat{𝒆}$ fail to be unconditionally independent—for $n = 2, k = 1$, $\sigma^{2} = 1$, $X _ {1} = 1$ deterministic, and $X _ {2} \in \lbrace0, 10\rbrace$ with probability ${1}/2$ each, on $\lbrace X _ {2} = 0\rbrace$ we have $\widehat{e} _ {1} = Y _ {1} - \widehat{\beta} = 0$ identically with $\widehat{\beta} - \beta \sim \mathrm{N}(0, 1)$, whereas on $\lbrace X _ {2} = 10\rbrace$ we have $ℙ(\widehat{e} _ {1} = 0 \mid X _ {2} = 10) = 0$, so $ℙ(\widehat{e} _ {1} = 0) = 1/2$ yet $ℙ(\vert\widehat{\beta} - \beta\vert \gt 1 \mid \widehat{e} _ {1} = 0) \ne ℙ(\vert\widehat{\beta} - \beta\vert \gt 1)$.

**Note.** Section 5.7 writes the coefficients and residuals as a single linear transformation, then computes the off-diagonal block. Section 3.12 gives idempotence of the annihilator M. The proof supplies its formula. Section 5.7 Distribution of OLS Residual Vector. Source passage: Ch_05/Ch_05.md, lines 344-344; proof lines 319-342; manuscript p. 146.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L478-L520). Also: [`theorem_5_6`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L358-L476)
