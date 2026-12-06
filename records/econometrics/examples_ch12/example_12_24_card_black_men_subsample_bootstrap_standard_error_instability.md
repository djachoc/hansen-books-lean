[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.24 Card Black men subsample bootstrap standard error instability)

**Depends on:** Example (Section 12.6 College Proximity), Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)

**Statement.**
To illustrate let us return to the basic Card IV wage regression from column 2 of Table 12.1 which uses college as an instrument for education. We estimate this equation for the subsample of Black men which has $n=703$ observations, and focus on the coefficient for the return to education. The coefficient estimate is reported in Table 12.3, along with asymptotic, jackknife, and two bootstrap standard errors each calculated with 10,000 bootstrap replications.

Table 12.3: Instrumental Variable Return to Education for Black Men
| Estimate | 0.11 |
| :--- | :--- |
| Asymptotic s.e. | (0.11) |
| Jackknife s.e. | (0.11) |
| Bootstrap s.e. (standard) | (1.42) |
| Bootstrap s.e. (repeat) | (4.79) |


The bootstrap standard errors are an order of magnitude larger than the asymptotic standard errors, and vary substantially across the bootstrap runs despite using 10,000 bootstrap replications. This indicates moment failure and unreliability of the bootstrap standard errors.

**Note (addendum).** Mathematical completion: On the $n = 703$ Black men subsample, the model is just-identified ($\ell _ {2} = k _ {2} = 1$, so $\ell _ {2} - k _ {2} = 0 \lt 2$), where `Theorem 12.7` (Kinal (1980, Theorem 1)) shows that under Gaussianity $\widehat{\beta} _ {\mathrm{iv}}$ has *neither* a finite variance *nor* even a finite mean! Moreover, because the subsample first stage is substantially weaker than in the full sample, a non-trivial fraction of the $B = 10{,}000$ bootstrap draws produce near-zero partialled-out sample covariances $\widetilde{𝒛} _ {2}^{\ast\prime}𝒙 _ {2}^{\ast} \approx 0$ and gigantic outlier draws $\widehat{\beta} _ {\mathrm{iv}}^{\ast(b)}$ (`Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)`). Because the squared Cauchy-like bootstrap draws follow an infinite-mean Pareto(${1}/2$)-type tail, Khinchin's WLLN (`Theorem 6.1`) fails for $B^{-1}\sum _ {b=1}^{B}(\widehat{\beta} _ {\mathrm{iv}}^{\ast(b)} - \bar{\beta} _ {\mathrm{iv}}^{\ast})^{2}$ as $B \to \infty$, explaining why two independent $10{,}000$-draw runs yield wildly discrepant bootstrap standard errors (${1.42}$ versus ${4.79}$) compared to the analytical (${0.11}$) and delete-1 jackknife (${0.11}$) standard errors.

**Note.** Reports Table 12.3 showing severe instability of 10,000-replication bootstrap standard errors (1.42 and 4.79 versus 0.11 asymptotic s.e.) for just-identified IV on the $n = 703$ Black men subsample. Section 12.24 The Peril of Bootstrap 2SLS Standard Errors. Source passage: Ch_12/Ch_12.md, lines 1513-1524; manuscript p. 363.

**Note (references).** (1) Kinal, Terrence W. (1980): “The existence of moments of k-class estimators,” *Econometrica*, 48, 241-249. · [DOI 10.2307/1912027](https://doi.org/10.2307/1912027)
