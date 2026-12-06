[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.2

**Depends on:** Definition (5.3 multivariate normal distribution), hansen_2022_probabilitystatistics :: Theorem 5.15

**Regime.** Multivariate normal input and a fixed affine transformation, possibly singular covariance.

**Delivers.** Distribution of an affine image of a normal vector.

**Statement.**
**Theorem 5.2** If $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ and $Y=𝒂+𝑩 X$, then $Y \sim \mathrm{\nobreakspace N}\left(𝒂+𝑩 \mu, 𝑩 \Sigma 𝑩^{\prime}\right)$.

**Proof.** Not proved in source. The chapter introduction says: “For detail and mathematical proofs see Chapter 5 of Probability and Statistics for Economists.”

**Note (addendum).** Mathematical completion (omitted proof of Theorem 5.2): Assume $X \in ℝ^{k}$ with $\mu \in ℝ^{k}$ and symmetric ${\Sigma \ge 0}$ (possibly singular), deterministic $𝒂 \in ℝ^{q}$, and deterministic $𝑩 \in ℝ^{q \times k}$ ($k, q \ge 1$; determinism—or independence from $X$ conditional on a sigma-field—is essential, since taking $B = \mathop{\mathrm{sgn}}\nolimits(X)$ for $X \sim \mathrm{N}(0, 1)$ yields $\vert X\vert$, which is half-normal). By `Definition (5.3 multivariate normal distribution)` (`hansen_2022_probabilitystatistics :: Definition 5.5`), $X \stackrel{d}{=} \mu + 𝑪Z$ for $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ and $𝑪𝑪' = \Sigma$; substituting gives $Y \stackrel{d}{=} (𝒂 + 𝑩\mu) + (𝑩𝑪)Z$, which is multivariate normal with mean $𝒂 + 𝑩\mu$ and covariance $(𝑩𝑪)(𝑩𝑪)' = 𝑩\Sigma 𝑩' \ge 0$ (equivalently via MGFs, $𝔼[\exp(t'Y)] = \exp(t'𝒂)𝔼[\exp((𝑩't)'X)] = \exp(t'(𝒂 + 𝑩\mu) + \frac{1}{2}t'𝑩\Sigma 𝑩't)$ for all $t \in ℝ^{q}$, `hansen_2022_probabilitystatistics :: Theorem 5.15`).

**Note.** Section 5.3 Multivariate Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 102-102; manuscript p. 141.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L100-L109)
