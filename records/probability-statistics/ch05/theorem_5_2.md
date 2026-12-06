[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.2

**Depends on:** Definition 5.2, Definition 5.1

**Regime.** Univariate normal with positive scale. No additional moment condition is stated.

**Delivers.** Density of a location-scale normal variable.

**Statement.**
**Theorem 5.2** If $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ and ${\sigma\gt0}$ then $X$ has the density

$$
    f\left(x \mid \mu, \sigma^{2}\right)=\frac{1}{\sqrt{2 \pi \sigma^{2}}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma^{2}}\right) \quad x \in ℝ .
$$

**Proof.**
This density is obtained by the change-of-variables formula.

**Note (addendum).** Mathematical completion: Strict positivity ${\sigma \gt 0}$ is necessary because at $\sigma = 0$, $X = \mu$ almost surely has Dirac law $\delta _ {\mu}$ and admits no Lebesgue density (`hansen_2022_econometrics :: Definition (5.2 univariate normal distribution)`). To supply the explicit change-of-variables derivation (`Theorem 2.4`): for ${\sigma \gt 0}$, $g(z) = \mu + \sigma z$ is a strictly increasing $C^{\infty}$ bijection of $ℝ$ onto $ℝ$ with inverse $g^{-1}(x) = (x - \mu)/\sigma$ and Jacobian $\vert(g^{-1})'(x)\vert = 1/\sigma$, so $f(x \mid \mu, \sigma^{2}) = \phi(g^{-1}(x))\vert(g^{-1})'(x)\vert = \frac{1}{\sigma}\phi\bigl(\frac{x - \mu}{\sigma}\bigr) = \frac{1}{\sqrt{2\pi\sigma^{2}}}\exp\bigl(-\frac{(x - \mu)^{2}}{2\sigma^{2}}\bigr)$ for all $x \in ℝ$, with CDF $F _ {X}(x) = \Phi((x - \mu)/\sigma)$, while `Theorem 5.5` gives $𝔼[X] = \mu + \sigma 𝔼[Z] = \mu$ and $\mathop{\mathrm{var}}\nolimits[X] = \sigma^{2}\mathop{\mathrm{var}}\nolimits[Z] = \sigma^{2}$ for all ${\sigma \ge 0}$.

**Note.** The sentence immediately after the density identifies the change-of-variables argument. Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 36-40; proof lines 42-42; manuscript p. 113.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L99-L116). Also: [`theorem_5_2_gaussianReal`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L118-L128)
