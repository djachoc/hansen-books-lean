[Econometrics: records](../README.md) / [`ch05`](README.md)

### Result (5.6 conditional distribution of an OLS coefficient)

**Depends on:** Theorem 5.2, Theorem 5.4

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Exact conditional marginal normal law for an individual coefficient.

**Statement.**
Letting $\beta _ {j}$ and $\widehat{\beta} _ {j}$ denote the $j^{t h}$ elements of $\beta$ and $\widehat{\beta}$, we have

$$
    \widehat{\beta} _ {j} \mid 𝑿 \sim \mathrm{N}\left(\beta _ {j}, \sigma^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}\right) . \qquad (5.7)
$$

**Proof.**
Theorems 5.2 and 5.4 imply that any affine function of the OLS estimator is also normally distributed including individual components.

**Note (addendum).** Mathematical completion: Under the hypotheses of `Theorem 5.4` ($ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $j \in \lbrace1, \dots, k\rbrace$), let $𝒔 _ {j} \in ℝ^{k}$ denote the $j$-th standard basis vector; applying `Theorem 5.2` (`hansen_2022_probabilitystatistics :: Theorem 5.15`) conditional on $𝑿$ with $1 \times k$ linear map $𝑩 = 𝒔 _ {j}'$ and $a = 0$ gives $\widehat{\beta} _ {j} = 𝒔 _ {j}'\widehat{\beta} \mid 𝑿 \sim \mathrm{N}(𝒔 _ {j}'\beta, \sigma^{2}𝒔 _ {j}'(𝑿'𝑿)^{-1}𝒔 _ {j}) = \mathrm{N}(\beta _ {j}, \sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj})$, where $[(𝑿'𝑿)^{-1}] _ {jj} \gt 0$ on $\lbrace 𝑿'𝑿 \gt 0\rbrace$ whenever $\sigma^{2} \gt 0$.

**Note.** The preceding sentence applies the affine transformation rule to the vector law. Section 5.6 Distribution of OLS Coefficient Vector. Source passage: Ch_05/Ch_05.md, lines 307-311; proof lines 306-306; manuscript p. 145.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L894-L917). Also: [`result_5_6_conditional_distribution_ols_coefficient_condDistrib`](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L919-L948)
