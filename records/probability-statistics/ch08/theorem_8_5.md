[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.5

**Depends on:** Theorem 8.3, Theorem 8.4

**Regime.** i.i.d. random vectors with finite second norm moment.

**Delivers.** Multivariate normal limit for the centered and scaled sample mean with covariance Σ.

**Statement.**
**Theorem 8.5 Multivariate Lindeberg-Lévy Central Limit Theorem** If $X _ {i} \in ℝ^{k}$ are i.i.d. and $𝔼\Vert X\Vert^{2}\lt\infty$ then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)
$$

where $\mu=𝔼[X]$ and $\Sigma=𝔼\left[(X-\mu)(X-\mu)^{\prime}\right]$.

**Proof.**
Set $\lambda \in ℝ^{k}$ with $\lambda^{\prime} \lambda=1$ and define $U _ {i}=\lambda^{\prime}\left(X _ {i}-\mu\right)$. The $U _ {i}$ are i.i.d. with $𝔼\left[U^{2}\right]=$ $\lambda^{\prime} \Sigma \lambda\lt\infty$. By Theorem 8.3,

$$
    \lambda^{\prime} \sqrt{n}\left(\bar{X} _ {n}-\mu\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \lambda^{\prime} \Sigma \lambda\right) .
$$

Notice that if $Z \sim \mathrm{\nobreakspace N}(0, \Sigma)$ then $\lambda^{\prime} Z \sim \mathrm{\nobreakspace N}\left(0, \lambda^{\prime} \Sigma \lambda\right)$. Thus

$$
    \lambda^{\prime} \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\longrightarrow} \lambda^{\prime} Z .
$$

Since this holds for all $\lambda$, the conditions of Theorem 8.4 are satisfied and we deduce that

$$
    \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\longrightarrow} Z \sim \mathrm{\nobreakspace N}(0, \Sigma)
$$

as stated.

**Note (addendum).** Mathematical completion: Here $\Vert x\Vert = (x^{\prime}x)^{1/2}$ on $ℝ^k$ ($k \ge 1$; cf. `hansen_2022_econometrics :: Theorem 6.3` and van der Vaart (1998, Example 2.18)). Since $\vert X _ j\vert \le \Vert X\Vert$ and $\vert(X _ j - \mu _ j)(X _ \ell - \mu _ \ell)\vert \le \Vert X - \mu\Vert^2$ with $𝔼\Vert X\Vert \le (𝔼\Vert X\Vert^2)^{1/2} \lt \infty$ and $𝔼\Vert X - \mu\Vert^2 = 𝔼\Vert X\Vert^2 - \Vert\mu\Vert^2 \lt \infty$ by Cauchy–Schwarz, $𝔼\Vert X\Vert^2 \lt \infty$ ensures that $\mu = 𝔼[X] \in ℝ^k$ and every entry of $\boldsymbol{\Sigma} = 𝔼[(X - \mu)(X - \mu)^{\prime}] \in ℝ^{k \times k}$ are finite, with $\boldsymbol{\Sigma}$ symmetric positive semidefinite ($\boldsymbol{\Sigma} \ge 0$, since $\lambda^{\prime}\boldsymbol{\Sigma}\lambda = 𝔼[(\lambda^{\prime}(X - \mu))^2] \ge 0$). Crucially, $\boldsymbol{\Sigma}$ need not be strictly positive definite ($\det\boldsymbol{\Sigma} = 0$ is permitted; see `hansen_2022_econometrics :: Result (6.4 singular covariance in the CLT)`): when $\mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Sigma}) = r \lt k$, $\mathrm{N}(0, \boldsymbol{\Sigma})$ admits no Lebesgue density on $ℝ^k$ (`Theorem 5.11` does not apply) and is defined constructively via `Definition 5.5` (and Bass (2024, Definition (jointly normal)), van der Vaart (1998, Example 2.14)) as the law of $\boldsymbol{\Sigma}^{1/2}\varepsilon$ with $\varepsilon \sim \mathrm{N}(0, 𝑰 _ k)$ and spectral square root $\boldsymbol{\Sigma}^{1/2} = 𝑸\boldsymbol{\Lambda}^{1/2}𝑸^{\prime}$—equivalently via $\varphi _ Z(s) = \exp(-\frac{1}{2}s^{\prime}\boldsymbol{\Sigma}s)$ ($s \in ℝ^k$)—supported on the $r$-dimensional subspace $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Sigma}) = (\ker\boldsymbol{\Sigma})^{\perp} \subsetneq ℝ^k$. Under `Definition 5.5` and `Theorem 5.15`, $\lambda^{\prime}Z \sim \mathrm{N}(0, \lambda^{\prime}\boldsymbol{\Sigma}\lambda)$ holds for every $\lambda \in ℝ^k$: if $\lambda \notin \ker(\boldsymbol{\Sigma})$, $\lambda^{\prime}\boldsymbol{\Sigma}\lambda \gt 0$; if $\lambda \in \ker(\boldsymbol{\Sigma})$, $𝔼[U _ i^2] = \lambda^{\prime}\boldsymbol{\Sigma}\lambda = 0$ forces $U _ i = 0$ a.s. and $n^{-1/2}\sum _ {i=1}^n U _ i = 0 \xrightarrow{d} \delta _ 0 = \mathrm{N}(0, 0) \stackrel{d}{=} \lambda^{\prime}Z$. By contrast, forming the standardized limit $\boldsymbol{\Sigma}^{-1/2}\sqrt{n}(\bar{X} _ n - \mu) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ k)$ (cf. Davidson (1994, Theorem 25.6)) or $n(\bar{X} _ n - \mu)^{\prime}\boldsymbol{\Sigma}^{-1}(\bar{X} _ n - \mu) \xrightarrow{d} \chi _ k^2$ additionally requires strict positive definiteness $\boldsymbol{\Sigma} \gt 0$ ($\det\boldsymbol{\Sigma} \gt 0$).

**Note.** Section 8.8 Multivariate Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 191-197; proof lines 452-470; manuscript p. 170.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L91-L109)
