[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.4

**Depends on:** Definition (5.5 normal regression model), Theorem 5.2

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Exact conditional normal distribution of the OLS coefficient vector.

**Statement.**
**Theorem 5.4** In the normal regression model,

$$
    \widehat{\beta} \mid 𝑿 \sim \mathrm{N}\left(\beta, \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\right) .
$$

**Proof.**
The normality assumption $e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$ combined with independence of the observations has the multivariate implication

$$
    𝒆 \mid 𝑿 \sim \mathrm{N}\left(0, 𝑰 _ {n} \sigma^{2}\right) .
$$

That is, the error vector $𝒆$ is independent of $𝑿$ and is normally distributed.

Recall that the OLS estimator satisfies

$$
    \widehat{\beta}-\beta=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆
$$

which is a linear function of $𝒆$. Since linear functions of normals are also normal (Theorem 5.2) this implies that conditional on $𝑿$,

$$
    \begin{aligned}
    \widehat{\beta}-\beta & \mid 𝑿 \sim\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} \mathrm{N}\left(0, 𝑰 _ {n} \sigma^{2}\right) \cr
    & \sim \mathrm{N}\left(0, \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \cr
    & =\mathrm{N}\left(0, \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\right) .
    \end{aligned}
$$

This shows that under the assumption of normal errors the OLS estimator has an exact normal distribution.

**Note (addendum).** Mathematical completion: Exact `Mathlib` / `StatLean` hypotheses require mutually independent pairs $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ ($n \ge k \ge 1$) satisfying `Definition (5.5 normal regression model)` with $\sigma^{2} \ge 0$ ($\sigma^{2} \gt 0$ for a nondegenerate Lebesgue density on $ℝ^{k}$), evaluated conditionally on the event $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (assuming $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, i.e. $𝑿'𝑿 \gt 0$ a.s.; if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, $(𝑿'𝑿)^{-1}$ does not exist). Mutual independence of $(e _ {1}, X _ {1}), \dots, (e _ {n}, X _ {n})$ together with $e _ {i} \perp X _ {i}$ and $e _ {i} \sim \mathrm{N}(0, \sigma^{2})$ implies $𝔼[\exp(it'𝒆)\prod _ {i=1}^{n}\mathbb{1} _ {B _ {i}}(X _ {i})] = \exp(-\frac{1}{2}\sigma^{2}t't)\prod _ {i=1}^{n}ℙ(X _ {i} \in B _ {i})$ for all $t \in ℝ^{n}$ and Borel $B _ {i} \in ℬ(ℝ^{k})$, so $𝒆 \sim \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$ is independent of $𝑿$; conditioning on $𝑿 = 𝒙$ with $𝒙'𝒙 \gt 0$ fixes $𝑨(𝒙) = (𝒙'𝒙)^{-1}𝒙'$ and yields $\widehat{\beta} \mid 𝑿 = 𝒙 \sim \mathrm{N}(\beta, \sigma^{2}(𝒙'𝒙)^{-1})$ by `Theorem 5.2` (`hansen_2022_probabilitystatistics :: Theorem 5.15`). Crucially, when $𝑿$ is random, the *unconditional* distribution of $\widehat{\beta} = \beta + \sigma(𝑿'𝑿)^{-1/2}𝑼$ ($𝑼 \sim \mathrm{N}(𝟎, 𝑰 _ {k})$ independent of $𝑿$) is a scale mixture of normals and is generally **non-normal** (for jointly normal $(Y, X)$ in `Theorem 5.5`, $𝔼\Vert\widehat{\beta}\Vert^{r} = +\infty$ for $r \ge n - k + 1$, whereas every normal law has finite moments of all orders by `Theorem 5.1`).

**Note.** The end of Section 5.6 on folio 144 and the opening sentence on folio 145 transform the normal error vector. The stacked design and OLS coefficient are the matrix notation of Chapter 3. Section 5.6 Distribution of OLS Coefficient Vector. Source passage: Ch_05/Ch_05.md, lines 300-304; proof lines 274-298; manuscript p. 145.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L863-L892). Also: [`theorem_5_4`](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L736-L773)
