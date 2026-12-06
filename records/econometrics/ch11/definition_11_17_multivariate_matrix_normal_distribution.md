[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.17 multivariate matrix normal distribution)

**Depends on:** none

**Statement.**
Some interesting sampling results hold for matrix-valued normal variates. Let $𝒀$ be an $n \times m$ matrix whose rows are independent and distributed $\mathrm{N}(\mu, \Sigma)$. We say that $𝒀$ is **multivariate matrix normal**, and write $𝒀 \sim \mathrm{N}\left(\bar{\mu}, 𝑰 _ {n} \otimes \Sigma\right)$, where $\bar{\mu}$ is $n \times m$ with each row equal to $\mu^{\prime}$. The notation is due to the fact that $\mathop{\mathrm{vec}}\nolimits\left((𝒀-\mu)^{\prime}\right) \sim \mathrm{N}\left(0, 𝑰 _ {n} \otimes \Sigma\right)$.

**Note (printed slip).** The vectorized mean-zero normal expression is printed as $\mathop{\mathrm{vec}}\nolimits\left((𝒀-\mu)^{\prime}\right)\sim\mathrm{N}\left(0,𝑰 _ {n}\otimes\Sigma\right)$; since $𝒀$ is $n\times m$ and $\mu$ is $m\times 1$, read $\mathop{\mathrm{vec}}\nolimits\left((𝒀-\bar{\mu})^{\prime}\right)\sim\mathrm{N}\left(0,𝑰 _ {n}\otimes\Sigma\right)$.

**Note (addendum).** Mathematical completion: Let $\mu \in ℝ^{m}$ and $\Sigma \in ℝ^{m \times m}$ be symmetric positive semidefinite (${\Sigma \ge 0}$), with $\bar{\mu} = 𝟏 _ {n}\mu^{\prime} \in ℝ^{n \times m}$. Stacking the transposed rows gives $\mathop{\mathrm{vec}}\nolimits((𝒀 - \bar{\mu})^{\prime}) = ((Y _ {1} - \mu)^{\prime}, \dots, (Y _ {n} - \mu)^{\prime})^{\prime} \sim \mathrm{N} _ {nm}(0, 𝑰 _ {n} \otimes \Sigma)$ (per the printed-slip correction $\bar{\mu}$ for $\mu$), whereas stacking columns of $𝒀 - \bar{\mu}$ yields $\mathop{\mathrm{vec}}\nolimits(𝒀 - \bar{\mu}) \sim \mathrm{N} _ {nm}(0, \Sigma \otimes 𝑰 _ {n})$ (Gupta and Nagar (1999, Theorem 2.2.1)). When ${\Sigma \gt 0}$, $𝒀$ has Lebesgue density $(2\pi)^{-nm/2}(\det\Sigma)^{-n/2}\exp\bigl(-\frac{1}{2}\mathop{\mathrm{tr}}\nolimits(\Sigma^{-1}(𝒀 - \bar{\mu})^{\prime}(𝒀 - \bar{\mu}))\bigr)$ on $ℝ^{n \times m}$.

**Note.** Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1099-1099; manuscript p. 328-329.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5
