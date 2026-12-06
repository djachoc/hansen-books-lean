[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.15

**Depends on:** Definition 5.5, Theorem 5.14

**Regime.** Multivariate normal X and a deterministic affine transformation. No additional moment condition is stated.

**Delivers.** Normal distribution of the affine image with its mean vector and covariance matrix.

**Statement.**
**Theorem 5.15** If $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ then $Y=𝒂+𝑩 X \sim \mathrm{\nobreakspace N}\left(𝒂+𝑩 \mu, 𝑩 \Sigma 𝑩^{\prime}\right)$.

**Proof.**
The MGF of $Y$ is

$$
    \begin{aligned}
    𝔼\left(\exp \left(t^{\prime} Y\right)\right) & =𝔼\left[\exp \left(t^{\prime}(𝒂+𝑩 X)\right)\right] \cr
    & =\exp \left(t^{\prime} 𝒂\right) 𝔼\left[\exp \left(t^{\prime} 𝑩 X\right)\right] \cr
    & =\exp \left(t^{\prime} 𝒂\right) 𝔼\left[\exp \left(t^{\prime} 𝑩 \mu+\frac{1}{2} t^{\prime} 𝑩 \Sigma 𝑩^{\prime} t\right)\right] \cr
    & =\exp \left(t^{\prime}(𝒂+𝑩 \mu)+\frac{1}{2} t^{\prime} 𝑩 \Sigma 𝑩^{\prime} t\right)
    \end{aligned}
$$

which is the MGF of $\mathrm{N}\left(𝒂+𝑩 \mu, 𝑩 \Sigma 𝑩^{\prime}\right)$.

**Note (addendum).** Mathematical completion: Assume $X \in ℝ^{m}$ with $\mu \in ℝ^{m}$ and symmetric ${\Sigma \ge 0}$ (possibly singular), deterministic $𝒂 \in ℝ^{r}$, and deterministic $𝑩 \in ℝ^{r \times m}$ ($r, m \ge 1$; determinism of $(𝒂, 𝑩)$—or independence from $X$ conditional on a $\sigma$-field as in `hansen_2022_econometrics :: Theorem 5.4`—is indispensable, since $𝑩 = \mathop{\mathrm{sgn}}\nolimits(X)$ for $X \sim \mathrm{N}(0, 1)$ gives $\vert X\vert$, which is half-normal). In the third line of the proof's display, applying `Theorem 5.14` to $X$ at vector $𝑩't \in ℝ^{m}$ already evaluates $𝔼[\exp((𝑩't)'X)] = \exp(t'𝑩\mu + \frac{1}{2}t'𝑩\Sigma 𝑩't)$, so the outer $𝔼[\cdot]$ on that deterministic quantity is redundant; equality of MGFs (and characteristic functions) for all $t \in ℝ^{r}$ characterizes the Borel law on $ℝ^{r}$ (`Result (2.23 MGF characterizes the distribution)`; Gupta and Nagar (1999, Theorem 2.3.10); Gupta and Nagar (1999, Theorem 2.4.2)), or directly from `Definition 5.5`, writing $X = \mu + 𝑪Z$ with $\Sigma = 𝑪𝑪'$ gives $Y = (𝒂 + 𝑩\mu) + (𝑩𝑪)Z$ with $(𝑩𝑪)(𝑩𝑪)' = 𝑩\Sigma 𝑩' \ge 0$ (`hansen_2022_econometrics :: Theorem 5.2`). Taking $𝒂 = 𝟎$ and coordinate-selection $𝑩 = [𝑰 _ {r}, 𝟎]$ recovers marginal normality of every subvector (Gupta and Nagar (1999, Theorem 2.3.11); Gupta and Nagar (1999, Theorem 2.4.3)), while $Y$ admits a Lebesgue density on $ℝ^{r}$ (`Theorem 5.11`) if and only if $𝑩\Sigma 𝑩' \gt 0$ (when ${\Sigma \gt 0}$, if and only if $\mathop{\mathrm{rank}}\nolimits(𝑩) = r \le m$ by Horn and Johnson (2012, Observation 7.1.8)).

**Note.** Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 248-248; proof lines 525-536; manuscript p. 118.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L269-L282). Also: [`theorem_5_15_hasLaw`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L284-L294)
