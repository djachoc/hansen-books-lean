[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.12 information criterion class)

**Depends on:** Definition (28.2 likelihood BIC and AIC)

**Statement.**
A broad class of model selection methods satisfy this definition of consistency. To see this consider the class of information criteria

$$
    \mathrm{IC}=-2 \ell _ {n}(\widehat{\theta})+c(n, K) .
$$

This includes AIC $(c=2 K)$, BIC $(c=K \log (n))$, and testing-based selection $(c$ equals a fixed quantile of the $\chi _ {K}^{2}$ distribution).

**Referenced equations:**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

**Note (addendum).** Mathematical completion: Here $c : ℕ \times ℕ \to ℝ$ is a deterministic penalty sequence depending on sample size $n$ and parameter dimension $K$. Note a structural subtlety regarding "testing-based selection ($c$ equals a fixed quantile of the $\chi _ {K}^{2}$ distribution)": pairwise likelihood-ratio testing at fixed level $\alpha \in (0, 1)$ between nested models $ℳ _ {1} \subset ℳ _ {2}$ uses threshold $q _ {1-\alpha}(\chi _ {K _ {2} - K _ {1}}^{2})$, which coincides with minimizing an additive criterion $-2\ell _ {n}(\widehat{\theta} _ {K}) + c(n, K)$ across three or more dimensions only if $c(n, K)$ is affine in $K$ (since $q _ {1-\alpha}(\chi _ {r _ {1} + r _ {2}}^{2}) \ne q _ {1-\alpha}(\chi _ {r _ {1}}^{2}) + q _ {1-\alpha}(\chi _ {r _ {2}}^{2})$ in general); nevertheless, setting $c(n, K) = q _ {1-\alpha}(\chi _ {K}^{2})$ directly defines a valid member of this IC class satisfying $c(n, K) = O(1)$ as $n \to \infty$.

**Note.** Defines the general penalized log-likelihood class $\mathrm{IC}=-2\ell _ n(\widehat{\theta})+c(n,K)$ encompassing AIC, BIC, and fixed-level likelihood-ratio testing. Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 562-568; manuscript p. 883-884.
