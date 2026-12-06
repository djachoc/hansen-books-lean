[Econometrics: records](../README.md) / [`ch06`](README.md)

### Result (6.4 singular covariance in the CLT)

**Depends on:** Theorem 6.3

**Regime.** i.i.d. random vectors with finite second moment, inherited: Theorem 6.3.

**Delivers.** The multivariate normal limit permits a singular covariance matrix.

**Statement.**
The central limit theorem shows that the distribution of the sample mean is approximately normal in large samples. For some applications it may be useful to notice that Theorem 6.3 does not impose any restrictions on $𝑽$ other than that the elements are finite. Therefore this result allows for the possibility of singular $𝑽$.

**Proof.** Not proved in source. The single-paragraph remark observes that Theorem 6.3 imposes only finite covariance elements and therefore permits singular V.

**Note (addendum).** Mathematical completion (measure-theoretic formulation and proof for singular $𝑽$): Under $𝔼\Vert Y\Vert^{2} \lt \infty$ (equivalently $\mu \in ℝ^{k}$ and finite diagonal variances $𝑽 _ {jj} \lt \infty$, since $𝔼\Vert Y\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(𝑽) + \Vert\mu\Vert^{2}$ and $\vert 𝑽 _ {ab}\vert \le (𝑽 _ {aa}𝑽 _ {bb})^{1/2}$), $𝑽 = 𝔼[(Y - \mu)(Y - \mu)^{\prime}]$ is automatically symmetric and positive semidefinite ($𝑽 \ge 0$), though $\mathop{\mathrm{rank}}\nolimits(𝑽) = r \lt k$ ($\det 𝑽 = 0$) is permitted. When $r \lt k$, $\mathrm{N}(0, 𝑽)$ has no Lebesgue density on $ℝ^{k}$; instead, taking the spectral decomposition $𝑽 = 𝑸\boldsymbol{\Lambda}𝑸^{\prime}$ ($𝑸 \in O(k)$, $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {r}, 0, \dots, 0){}$) and symmetric square root $𝑽^{1/2} = 𝑸\boldsymbol{\Lambda}^{1/2}𝑸^{\prime}$, $Z \sim \mathrm{N}(0, 𝑽)$ is defined as the law of $𝑽^{1/2}\varepsilon$ with $\varepsilon \sim \mathrm{N}(0, 𝑰 _ {k})$—equivalently, the unique Borel probability law on $ℝ^{k}$ with characteristic function $\varphi _ {Z}(s) = \exp(-\frac{1}{2}s^{\prime}𝑽s)$ ($s \in ℝ^{k}$), supported on the $r$-dimensional subspace $\mathop{\mathrm{col}}\nolimits(𝑽) = (\ker 𝑽)^{\perp} \subsetneq ℝ^{k}$ (degenerating to the Dirac mass $\delta _ {0}$ at $0 \in ℝ^{k}$ when $r = 0$). In the proof of `Theorem 6.3`, for every unit vector $\lambda \in ℝ^{k}$, $U _ {i} = \lambda^{\prime}(Y _ {i} - \mu)$ has variance $\sigma _ {\lambda}^{2} = \lambda^{\prime}𝑽\lambda \ge 0$: if $\lambda \notin \ker(𝑽)$, $\sigma _ {\lambda}^{2} \gt 0$ gives $n^{-1/2}\sum _ {i=1}^{n} U _ {i} \xrightarrow{d} \mathrm{N}(0, \sigma _ {\lambda}^{2}) \stackrel{d}{=} \lambda^{\prime}Z$; if $\lambda \in \ker(𝑽)$, $𝔼[U _ {i}^{2}] = 0$ implies $U _ {i} = 0$ a.s., so $n^{-1/2}\sum _ {i=1}^{n} U _ {i} = 0 \xrightarrow{d} \delta _ {0} \stackrel{d}{=} \lambda^{\prime}Z$. Hence `hansen_2022_probabilitystatistics :: Theorem 8.4` yields $\sqrt{n}(\bar{Y} - \mu) \xrightarrow{d} \mathrm{N}(0, 𝑽)$ without nonsingularity of $𝑽$ (whereas standardizing by $𝑽^{-1/2}$ or forming $n(\bar{Y} - \mu)^{\prime}𝑽^{-1}(\bar{Y} - \mu) \xrightarrow{d} \chi _ {k}^{2}$ requires $𝑽 \gt 0$; cf. `hansen_2022_probabilitystatistics :: Theorem 8.5`).

**Note.** The sentence immediately before the conclusion identifies the restriction on the covariance matrix. Section 6.4 Central Limit Theorem. Source passage: Ch_06/Ch_06.md, lines 51-51; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L160-L176)
