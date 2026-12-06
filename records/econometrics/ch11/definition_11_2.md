[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition 11.2

**Depends on:** Definition (11.17 multivariate matrix normal distribution)

**Statement.**
**Definition 11.2** If $n \times m 𝒀 \sim \mathrm{\nobreakspace N}\left(\bar{\mu}, 𝑰 _ {n} \otimes \Sigma\right)$ then $W=𝒀^{\prime} 𝒀$ is distributed **Wishart** with $n$ degress of freedom and covariance matrix $\boldsymbol{\Sigma}$, and is written as $W \sim$ $W _ {m}(n, \Sigma)$.

**Note (addendum).** Definition 11.2 allows an arbitrary mean matrix $\bar{\mu}$, under which $W=𝒀^{\prime}𝒀$ has a noncentral Wishart distribution rather than the central Wishart distribution $W _ {m}(n,\Sigma)$. Central Wishart properties used immediately afterward ($W _ {1}(n,\sigma^{2})=\sigma^{2}\chi _ {n}^{2}$ and Theorem 11.11) require $\bar{\mu}=0$, i.e., $𝒀\sim\mathrm{N}\left(0,𝑰 _ {n}\otimes\Sigma\right)$.

**Note (addendum).** Mathematical completion: In `StatLean` / `Mathlib` and standard multivariate theory (Gupta and Nagar (1999, Definition 3.2.1)), $W _ {m}(n, \Sigma)$ ($n \ge 1$, ${\Sigma \ge 0}$) denotes the **central** Wishart distribution defined for zero-mean $𝒀 \sim \mathrm{N} _ {n,m}(0, 𝑰 _ {n} \otimes \Sigma)$ ($\bar{\mu} = 0$), with characteristic function $𝔼[\exp(\mathrm{i}\mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Theta}W))] = \det(𝑰 _ {m} - 2\mathrm{i}\boldsymbol{\Theta}\Sigma)^{-n/2}$ ($\boldsymbol{\Theta} \in 𝒮^{m}$), expectation $𝔼[W] = n\Sigma$, and positive scalar scaling $cW \sim W _ {m}(n, c\Sigma)$ ($c \gt 0$). Moreover, when $\bar{\mu} = 0$ and ${\Sigma \gt 0}$, $W = 𝒀^{\prime}𝒀 \ge 0$ has $\mathop{\mathrm{rank}}\nolimits(W) = \min(n, m)$ almost surely: thus $W \gt 0$ (invertible, admitting a Lebesgue Wishart density on $𝒮 _ {++}^{m}$) if and only if $n \ge m$, whereas for $n \lt m$, $\det(W) = 0$ identically (Gupta and Nagar (1999, Theorem 3.2.1)).

**Note.** In the univariate case m = 1 (with zero mean), W ~ W_1(n, sigma^2) is distributed as sigma^2 chi_n^2. Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1101-1101; manuscript p. 329.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5
