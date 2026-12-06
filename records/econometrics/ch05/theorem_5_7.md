[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.7

**Depends on:** Definition (5.5 normal regression model), Theorem 5.6, Theorem 5.3, Exercise 5.2

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Positive residual degrees of freedom.

**Delivers.** Exact scaled chi-square law for the unbiased residual variance and independence from the coefficient estimator.

**Statement.**
**Theorem 5.7** In the normal regression model,

$$
    \frac{(n-k) s^{2}}{\sigma^{2}} \sim \chi _ {n-k}^{2}
$$

and is independent of $\widehat{\beta}$.

**Referenced equations:**

$$
    s^{2}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (4.31)
$$

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆}=n^{-1} 𝒆^{\prime} 𝑴 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑴 𝒆 \qquad (3.28)
$$

$$
    𝑨=𝑯\left[\begin{array}{cc}
    𝑰 _ {r} & 0 \cr
    0 & 0 _ {k-r}
    \end{array}\right] 𝑯^{\prime} \qquad (\text{A.4})
$$

**Proof.**
Next, consider the variance estimator $s^{2}$ from (4.31). Using (3.28) it satisfies $(n-k) s^{2}=\widehat{𝒆}^{\prime} \widehat{𝒆}=𝒆^{\prime} 𝑴 𝒆$. The spectral decomposition of $𝑴$ (equation (A.4)) is $𝑴=𝑯 \Lambda 𝑯^{\prime}$ where $𝑯^{\prime} 𝑯=𝑰 _ {n}$ and $\Lambda$ is diagonal with the eigenvalues of $𝑴$ on the diagonal. Since $𝑴$ is idempotent with rank $n-k$ (see Section 3.12) it has $n-k$ eigenvalues equalling 1 and $k$ eigenvalues equalling 0, so

$$
    \Lambda=\left[\begin{array}{cc}
    𝑰 _ {n-k} & 𝟎 \cr
    𝟎 & 𝟎 _ {k}
    \end{array}\right] .
$$

Let $𝒖=𝑯^{\prime} 𝒆 \sim \mathrm{N}\left(𝟎, 𝑰 _ {n} \sigma^{2}\right)$ (see Exercise 5.2) and partition $𝒖=\left(𝒖 _ {1}^{\prime}, 𝒖 _ {2}^{\prime}\right)^{\prime}$ where $𝒖 _ {1} \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {n-k} \sigma^{2}\right)$. Then

$$
    \begin{aligned}
    (n-k) s^{2} & =𝒆^{\prime} 𝑴 𝒆 \cr
    & =𝒆^{\prime} 𝑯\left[\begin{array}{cc}
    𝑰 _ {n-k} & 𝟎 \cr
    𝟎 & 𝟎
    \end{array}\right] 𝑯^{\prime} 𝒆 \cr
    & =𝒖^{\prime}\left[\begin{array}{cc}
    𝑰 _ {n-k} & 𝟎 \cr
    𝟎 & 𝟎
    \end{array}\right] 𝒖 \cr
    & =𝒖 _ {1}^{\prime} 𝒖 _ {1} \cr
    & \sim \sigma^{2} \chi _ {n-k}^{2} .
    \end{aligned}
$$

We see that in the normal regression model the exact distribution of $s^{2}$ is a scaled chi-square.

Since $\widehat{𝒆}$ is independent of $\widehat{\beta}$ it follows that $s^{2}$ is independent of $\widehat{\beta}$ as well.

**Note (addendum).** Mathematical completion: Requires mutually independent observations in `Definition (5.5 normal regression model)` with $n \gt k \ge 1$, $\sigma^{2} \gt 0$ (at $\sigma^{2} = 0$, $(n - k)s^{2}/\sigma^{2} = 0/0$ is undefined), and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$. First, to make the conditional proof self-contained without relying on unverified `Exercise 5.2`: conditional on $𝑿$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $𝑴 = 𝑰 _ {n} - 𝑿(𝑿'𝑿)^{-1}𝑿'$ is real symmetric and idempotent ($𝑴' = 𝑴$, $𝑴^{2} = 𝑴$) with $\mathop{\mathrm{tr}}\nolimits(𝑴) = n - k$, so by the real spectral theorem (Horn and Johnson (2012, Theorem 4.1.5); `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`) there exists an orthogonal matrix $𝑯 = 𝑯(𝑿)$ ($𝑯'𝑯 = 𝑰 _ {n}$) with $𝑴 = 𝑯\mathop{\mathrm{diag}}\nolimits(𝑰 _ {n-k}, 𝟎 _ {k})𝑯'$. Because $𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$, `Theorem 5.2` (`hansen_2022_probabilitystatistics :: Theorem 5.15`) gives $𝒖 = 𝑯'𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑯'𝑰 _ {n}𝑯) = \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$, whence $\sigma^{-1}𝒖 _ {1} \mid 𝑿 \sim \mathrm{N}(𝟎, 𝑰 _ {n-k})$ and item 4 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.18`) yields $Q := (n - k)s^{2}/\sigma^{2} = \sigma^{-2}𝒖 _ {1}'𝒖 _ {1} \mid 𝑿 \sim \chi _ {n-k}^{2}$. Second, *both* conclusions of `Theorem 5.7` hold **unconditionally** as well as conditionally on $𝑿$ even when $𝑿$ is stochastic: because the conditional law $\chi _ {n-k}^{2}$ does not depend on $𝑿$ and $s^{2} = (n - k)^{-1}\Vert\widehat{𝒆}\Vert^{2} \perp \widehat{\beta} \mid 𝑿$ by `Theorem 5.6`, for all Borel sets $B _ {1} \in ℬ(ℝ)$ and $B _ {2} \in ℬ(ℝ^{k} \times ℝ^{n \times k})$ the law of iterated expectations gives $ℙ(Q \in B _ {1},\thinspace (\widehat{\beta}, 𝑿) \in B _ {2}) = 𝔼[ℙ(Q \in B _ {1} \mid 𝑿)\thinspace ℙ((\widehat{\beta}, 𝑿) \in B _ {2} \mid 𝑿)] = \mu _ {\chi _ {n-k}^{2}}(B _ {1})\thinspace ℙ((\widehat{\beta}, 𝑿) \in B _ {2})$. Setting $B _ {2} = ℝ^{k} \times ℝ^{n \times k}$ proves $Q \sim \chi _ {n-k}^{2}$ unconditionally, and substituting back proves $s^{2} \perp (\widehat{\beta}, 𝑿)$ (hence $s^{2} \perp \widehat{\beta}$) unconditionally!

**Note.** The spectral decomposition precedes the box. The final sentence uses independence from the residual vector. The orthogonal transformation step uses Exercise 5.2, marked UNVERIFIED. The variance estimator comes from (4.31). Section 5.8 Distribution of Variance Estimator. Source passage: Ch_05/Ch_05.md, lines 381-387; proof lines 350-379; manuscript p. 146.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L522-L677)
