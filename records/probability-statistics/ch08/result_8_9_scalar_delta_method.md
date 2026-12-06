[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Result (8.9 scalar delta method)

**Depends on:** Theorem 8.8

**Regime.** Scalar parameter and scalar transformation with a normal input limit, inherited: Theorem 8.8.

**Delivers.** Scalar transformed normal limit with variance equal to the squared derivative times V.

**Statement.**
When $\theta$ and $h$ are scalar the expression (8.6) can be written as

$$
    \sqrt{n}(h(\widehat{\theta})-h(\theta)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0,\left(h^{\prime}(\theta)\right)^{2} V\right) .
$$

**Referenced equations:**

$$
    \sqrt{n}(h(\widehat{\theta})-h(\theta)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑯^{\prime} 𝑽 𝑯\right) . \qquad (8.6)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of scalar specialization): Let $\ell = k = 1$, $\theta \in U \subseteq ℝ$ ($U$ open), $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \xi \sim \mathrm{N}(0, V)$ with $V \ge 0$, and $h : U \to ℝ$ be differentiable at $\theta$ (van der Vaart (1998, Theorem 3.1); cf. `hansen_2022_econometrics :: Theorem 6.8`). In `Theorem 8.8`, the ${1 \times 1}$ derivative matrix is $𝑯 = h^{\prime}(\theta)$ and the ${1 \times 1}$ covariance is $𝑽 = V$, so $𝑯^{\prime}𝑽𝑯 = (h^{\prime}(\theta))^2 V$ and (8.6) specializes immediately to $\sqrt{n}(h(\widehat{\theta}) - h(\theta)) \xrightarrow{d} h^{\prime}(\theta)\xi \sim \mathrm{N}(0, (h^{\prime}(\theta))^2 V)$ (`Definition 5.2` and `Theorem 5.15`). This Gaussian limit is non-degenerate if and only if $V \gt 0$ and $h^{\prime}(\theta) \ne 0$; when $h^{\prime}(\theta) = 0$, $\sqrt{n}(h(\widehat{\theta}) - h(\theta)) \xrightarrow{p} 0$, and if $h$ is twice differentiable at $\theta$ (`Theorem A.15`) with $h^{\prime\prime}(\theta) \ne 0$, then $n(h(\widehat{\theta}) - h(\theta)) = \frac{1}{2}h^{\prime\prime}(\theta)[\sqrt{n}(\widehat{\theta} - \theta)]^2 + o _ p(1) \xrightarrow{d} \frac{1}{2}h^{\prime\prime}(\theta)\xi^2 \stackrel{d}{=} \frac{1}{2}h^{\prime\prime}(\theta)V\chi _ 1^2$ (cf. van der Vaart (1998, Example 3.7) and `Exercise 8.9`).

**Note.** The text gives this formula as the scalar specialization of (8.6). Section 8.9 Delta Method. Source passage: Ch_08/Ch_08.md, lines 240-244; manuscript p. 171.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L175-L216)
