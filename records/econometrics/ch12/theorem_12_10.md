[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.10

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator), Definition (12.26 homoskedastic Wald and F statistics for generated regressors)

**Regime.** exact normal regression v &#124; X, Z ~ N(0, sigma^2) with A_hat = A(X, Z) and W_hat = (W_1, W_hat_2) under H_0: beta_2 = 0

**Delivers.** exact finite-sample null distributions for two-step t and F statistics testing beta_2 = 0

**Statement.**
**Theorem 12.10** Take model (12.48) with $\widehat{𝑨}=𝑨(𝑿, 𝒁), v \mid X, Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$ and $\widehat{W}=\left(W _ {1}, \widehat{W} _ {2}\right)$. Under $ℍ _ {0}: \beta _ {2}=0$, t-statistics have exact N $(0,1)$ distributions, and the $F$ statistic (12.53) has an exact $F _ {q, n-k}$ distribution where $q=\mathop{\mathrm{dim}}\nolimits\left(\beta _ {2}\right)$ and $k=\mathop{\mathrm{dim}}\nolimits(\beta)$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =W^{\prime} \beta+v  \qquad (12.48)\cr
    W & =𝑨^{\prime} Z \cr
    𝔼[Z v] & =0 .
    \end{aligned}
$$

$$
    F=W / q \qquad (12.53)
$$

**Proof.** Not proved in source.

**Note (addendum).** Under $v \mid X, Z \sim \mathrm{N}(0, \sigma^2)$ with unknown $\sigma^2$ estimated from two-step OLS residuals, exact null $t$-statistics conditional on $(X, Z)$ follow the Student $t _ {n-k}$ distribution rather than $\mathrm{N}(0, 1)$. Likewise, an exact $F _ {q, n-k}$ distribution requires the homoskedastic statistic $F = W^0 / q$ constructed with the degrees-of-freedom-adjusted error variance estimator $(n - k)^{-1}\sum _ {i=1}^n \widehat{v} _ i^2$, whereas (12.53) prints $F = W / q$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 12.10): State exact `Mathlib` hypotheses (Pagan (1984, Theorem 2)): let $n \gt k \ge q \ge 1$, assume $𝒗 = (v _ {1}, \dots, v _ {n})^{\prime}$ satisfies $𝒗 \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$ with $\sigma^{2} \gt 0$, assume $\widehat{𝑨} = 𝑨(𝑿, 𝒁)$ and $𝑾 _ {1}$ are $(𝑿, 𝒁)$-measurable so that the $n \times k$ design matrix $\widehat{𝑾} := [𝑾 _ {1}, \widehat{𝑾} _ {2}]$ (with $\widehat{𝑾} _ {2} = 𝒁\widehat{𝑨} _ {2}$) is completely $(𝑿, 𝒁)$-measurable, and assume $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑾}) = k$ $ℙ$-a.s. Complete conditional-Gaussian proof: Under $ℍ _ {0} : \beta _ {2} = 0$, the data-generating equation $𝒀 = 𝑾 _ {1}\beta _ {1} + 𝑾 _ {2}\beta _ {2} + 𝒗$ reduces to $𝒀 = 𝑾 _ {1}\beta _ {1} + 𝒗 = \widehat{𝑾}\beta + 𝒗$ because $\beta = (\beta _ {1}^{\prime}, 0 _ {q}^{\prime})^{\prime}$ multiplies $\widehat{𝑾} _ {2}$ by ${0}$! Condition on $(𝑿, 𝒁)$ on the $\text{probability-}{1}$ event $\lbrace\mathop{\mathrm{rank}}\nolimits(\widehat{𝑾}) = k\rbrace$, where $\widehat{𝑾}^{\prime}\widehat{𝑾} \gt 0$ is deterministic: (1) By `Theorem 5.4` (and `Theorem 5.2`), $\widehat{\beta} - \beta = (\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\widehat{𝑾}^{\prime}𝒗 \mid (𝑿, 𝒁) \sim \mathrm{N}\big(0, \sigma^{2}(\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\big)$, so under $\beta _ {2} = 0$, $\widehat{\beta} _ {2} \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑫 _ {22})$ where $𝑫 _ {22} := [(\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}] _ {22} \gt 0$, hence $\widehat{\beta} _ {2}^{\prime}𝑫 _ {22}^{-1}\widehat{\beta} _ {2}/\sigma^{2} \mid (𝑿, 𝒁) \sim \chi _ {q}^{2}$ (`Theorem 5.3`). (2) The residual vector $\widehat{𝒗} = 𝒀 - \widehat{𝑾}\widehat{\beta} = (𝑰 _ {n} - 𝑷 _ {\widehat{𝑾}})𝒗$ satisfies $\widehat{𝑾}^{\prime}\widehat{𝒗} = 0$; since $(\widehat{\beta} - \beta, \widehat{𝒗})$ are jointly Gaussian given $(𝑿, 𝒁)$ with zero cross-covariance $\sigma^{2}(\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\widehat{𝑾}^{\prime}(𝑰 _ {n} - 𝑷 _ {\widehat{𝑾}}) = 0$, $\widehat{\beta} _ {2}$ and $s^{2} := (n - k)^{-1}\widehat{𝒗}^{\prime}\widehat{𝒗}$ are conditionally independent given $(𝑿, 𝒁)$, and because $𝑰 _ {n} - 𝑷 _ {\widehat{𝑾}}$ is symmetric idempotent of rank $n - k$, $(n - k)s^{2}/\sigma^{2} \mid (𝑿, 𝒁) \sim \chi _ {n - k}^{2}$ (`Theorem 5.3`, `Theorem 5.4`). (3) By definition of the Student $t$ and Snedecor $F$ distributions (`Theorem 5.6`; `hansen_2022_probabilitystatistics :: Theorem 5.20`; `hansen_2022_probabilitystatistics :: Theorem 5.21`), conditional on $(𝑿, 𝒁)$, each coordinate $t$-ratio $t _ {j} := \widehat{\beta} _ {2,j}/(s\sqrt{[𝑫 _ {22}] _ {jj}})$ follows the exact Student $t _ {n - k}$ distribution (it is exact $\mathrm{N}(0, 1)$ only when $\sigma^{2}$ is *known* rather than estimated by $s^{2}$, as noted in the addendum above!), and the homoskedastic $F$ statistic $F = W^{0}/q = (\widehat{\beta} _ {2}^{\prime}𝑫 _ {22}^{-1}\widehat{\beta} _ {2}/q)/s^{2}$ follows the exact $F _ {q, n - k}$ distribution. Finally, because neither $t _ {n - k}$ nor $F _ {q, n - k}$ depends on $(𝑿, 𝒁)$, for every Borel set $B \subseteq ℝ$, the Law of Iterated Expectations (`Theorem 2.1`) gives $ℙ(F \in B) = 𝔼[ℙ(F \in B \mid 𝑿, 𝒁)] = ℙ(F _ {q, n - k} \in B)$, establishing the exact *unconditional* null distributions.

**Note.** Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1643-1643; manuscript p. 366.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L1381-L1684)
