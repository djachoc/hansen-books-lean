[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.10

**Depends on:** Definition 11.2, Definition (11.17 bias-corrected sample covariance matrix)

**Regime.** Independent observations Y_i ~ N(mu, Sigma), i = 1, ..., n (n >= 2).

**Delivers.** Exact central Wishart distribution Sigma_hat ~ W_m(n - 1, (n - 1)^{-1} Sigma) of the bias-corrected sample covariance matrix.

**Statement.**
**Theorem 11.10** If $Y _ {i} \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ are independent then $\widehat{\Sigma} \sim W _ {m}\left(n-1, \frac{1}{n-1} \Sigma\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (hypotheses and omitted Helmert-transformation proof): Assume $n \ge 2$ and $Y _ {1}, \dots, Y _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N} _ {m}(\mu, \Sigma)$ with $\mu \in ℝ^{m}$ and ${\Sigma \ge 0}$, where $W _ {m}$ denotes the central Wishart distribution of `Definition 11.2` with $\bar{\mu} = 0$ (normality and independence are both essential: for i.i.d. Rademacher $Y _ {i} \in \lbrace\pm 1\rbrace$ at $m = 1$, $\widehat{\Sigma}$ is discrete rather than Gamma/chi-square, and for the normal but dependent sample $Y _ {1} = \dots = Y _ {n} \sim \mathrm{N} _ {m}(\mu, \Sigma)$ with ${\Sigma \ne 0}$, $\widehat{\Sigma} = 0$ although $W _ {m}(n - 1, \frac{1}{n-1}\Sigma)$ has mean ${\Sigma \ne 0}$). *Proof* (also establishing $\bar{Y} \perp \widehat{\Sigma}$, used in `Theorem 11.12`; cf. Gupta and Nagar (1999, Theorem 3.3.6)): Choose an orthogonal matrix $𝑯 = [n^{-1/2}𝟏 _ {n}, 𝑯 _ {2}] \in O(n)$, where $𝑯 _ {2} \in ℝ^{n \times (n-1)}$ satisfies $𝑯 _ {2}^{\prime}𝟏 _ {n} = 0$, $𝑯 _ {2}^{\prime}𝑯 _ {2} = 𝑰 _ {n-1}$, and $𝑯 _ {2}𝑯 _ {2}^{\prime} = 𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime}$. Stack $𝒀 = [Y _ {1}, \dots, Y _ {n}]^{\prime} \sim \mathrm{N} _ {n,m}(𝟏 _ {n}\mu^{\prime}, 𝑰 _ {n} \otimes \Sigma)$ and set $𝒁 := 𝑯^{\prime}(𝒀 - 𝟏 _ {n}\mu^{\prime}) = \bigl[\substack{Z _ {0}^{\prime}\cr 𝒁 _ {2}}\bigr]$, where $Z _ {0} = \sqrt{n}(\bar{Y} - \mu) \in ℝ^{m}$ and $𝒁 _ {2} = 𝑯 _ {2}^{\prime}(𝒀 - 𝟏 _ {n}\mu^{\prime}) = 𝑯 _ {2}^{\prime}𝒀 \in ℝ^{(n-1) \times m}$ (since $𝑯 _ {2}^{\prime}𝟏 _ {n} = 0$). By `Theorem A.7` parts 2, 4, and 9 ($\mathop{\mathrm{vec}}\nolimits(𝒁^{\prime}) = (𝑯^{\prime} \otimes 𝑰 _ {m})\mathop{\mathrm{vec}}\nolimits((𝒀 - 𝟏 _ {n}\mu^{\prime})^{\prime}){}$) and `Theorem 5.2`, $\mathop{\mathrm{vec}}\nolimits(𝒁^{\prime}) \sim \mathrm{N} _ {nm}(0, (𝑯^{\prime}𝑯) \otimes \Sigma) = \mathrm{N} _ {nm}(0, 𝑰 _ {n} \otimes \Sigma)$. By `Theorem 5.3`, $Z _ {0}$ and the $n - 1$ rows of $𝒁 _ {2}$ are mutually independent $\mathrm{N} _ {m}(0, \Sigma)$ vectors, so $\bar{Y} \perp 𝒁 _ {2}$ and $𝒁 _ {2} \sim \mathrm{N} _ {n-1,m}(0, 𝑰 _ {n-1} \otimes \Sigma)$ has zero mean. Finally, $(n - 1)\widehat{\Sigma} = 𝒀^{\prime}(𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime})𝒀 = 𝒀^{\prime}𝑯 _ {2}𝑯 _ {2}^{\prime}𝒀 = 𝒁 _ {2}^{\prime}𝒁 _ {2}$, so setting $\widetilde{𝒁} _ {2} := (n - 1)^{-1/2}𝒁 _ {2} \sim \mathrm{N} _ {n-1,m}(0, 𝑰 _ {n-1} \otimes \frac{1}{n-1}\Sigma)$ gives $\widehat{\Sigma} = \widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2} \sim W _ {m}(n - 1, \frac{1}{n-1}\Sigma)$ by `Definition 11.2`, independent of $\bar{Y}$.

**Note.** Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1111-1111; manuscript p. 329.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L5461-L5794)
