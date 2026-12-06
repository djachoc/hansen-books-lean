[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.7 bootstrap estimator of variance)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
Given the bootstrap draws we can estimate features of the bootstrap distribution. The **bootstrap estimator of variance** of an estimator $\widehat{\theta}$ is the sample variance across the bootstrap draws $\widehat{\theta}^{\ast}(b)$. It equals

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {boot }} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(\widehat{\theta}^{\ast}(b)-\bar{\theta}^{\ast}\right)\left(\widehat{\theta}^{\ast}(b)-\bar{\theta}^{\ast}\right)^{\prime}  \qquad (10.7)\cr
    \bar{\theta}^{\ast} & =\frac{1}{B} \sum _ {b=1}^{B} \widehat{\theta}^{\ast}(b) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Equation (10.7) is well-defined and symmetric positive semidefinite for any $B \ge 2$ whenever $\widehat{\theta} _ b^\ast \in ℝ^q$ is finite on every drawn replication $b = 1, \dots, B$. One must distinguish this Monte Carlo estimator $\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{boot}}$ (which has conditional expectation $𝔼^\ast[\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{boot}} \mid 𝒳 _ n] = \mathop{\mathrm{var}}\nolimits^\ast(\widehat{\theta}^\ast \mid 𝒳 _ n)$ over the $B$ independent replications when $𝔼^\ast[\Vert\widehat{\theta}^\ast\Vert^2 \mid 𝒳 _ n] \lt \infty$) from the ideal conditional bootstrap variance $\mathop{\mathrm{var}}\nolimits^\ast(\widehat{\theta}^\ast \mid 𝒳 _ n)$: conditional on $𝒳 _ n$, if $𝔼^\ast[\Vert\widehat{\theta}^\ast\Vert^4 \mid 𝒳 _ n] \lt \infty$, the classical sample-variance formula yields $\mathop{\mathrm{var}}\nolimits^\ast(\widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}} \mid 𝒳 _ n) = \frac{1}{B}\negthinspace\left(\mu _ 4^\ast - \frac{B-3}{B-1}(\sigma^{\ast2})^2\right) = O(B^{-1})$ in the scalar case, whereas distributional convergence $a _ n(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \xi$ does *not* by itself imply $a _ n^2 \mathop{\mathrm{var}}\nolimits^\ast(\widehat{\theta}^\ast \mid 𝒳 _ n) \xrightarrow{p} \mathop{\mathrm{var}}\nolimits(\xi)$ without conditional uniform square integrability (Ghosh, Parr, Singh, and Babu (1984, Theorem 1)).

**Note.** Section 10.7 Bootstrap Variance and Standard Errors. Source passage: Ch_10/Ch_10.md, lines 322-329; manuscript p. 265.

**Note (references).** (1) Ghosh, Malay, William C. Parr, Kesar Singh, and G. Jogesh Babu (1984): “A note on bootstrapping the sample median,” *The Annals of Statistics*, 12, 1130-1135. · [DOI 10.1214/aos/1176346731](https://doi.org/10.1214/aos/1176346731)
