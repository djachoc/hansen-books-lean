[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.12

**Depends on:** Definition 5.5, Theorem 5.10, Theorem 4.22

**Regime.** Multivariate normal vector obtained by an affine transformation of a standard normal vector. No additional moment condition is stated.

**Delivers.** Mean vector and covariance matrix of a multivariate normal.

**Statement.**
**Theorem 5.12** The mean and covariance martix of $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ are $𝔼[X]=\mu$ and $\mathop{\mathrm{var}}\nolimits[X]=\Sigma$.

**Proof.**
The proof of this follows from the definition $X=\mu+𝑩 Z$ and Theorem 4.22.

**Note (addendum).** Mathematical completion: Holds for all $\mu \in ℝ^{q}$ and all symmetric positive semidefinite ${\Sigma \ge 0}$ without requiring $\Sigma$ to be invertible (`hansen_2022_econometrics :: Theorem 5.3`). Writing $X = \mu + 𝑩Z$ with $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ and $\Sigma = 𝑩𝑩'$ (`Definition 5.5`), `Theorem 5.10` gives $𝔼\Vert Z\Vert^{2} = m \lt \infty$, $𝔼[Z] = 0$, and $\mathop{\mathrm{var}}\nolimits[Z] = 𝑰 _ {m}$ (so $𝔼\Vert X\Vert^{2} \le 2\Vert\mu\Vert^{2} + 2\mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$); applying `Theorem 4.22` to the linear map $𝑩Z$ gives $𝔼[𝑩Z] = 0$ and $\mathop{\mathrm{var}}\nolimits[𝑩Z] = 𝑩𝑰 _ {m}𝑩' = \Sigma$, and shifting by the deterministic vector $\mu$ yields $𝔼[X] = \mu + 𝔼[𝑩Z] = \mu$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[(X - \mu)(X - \mu)'] = \mathop{\mathrm{var}}\nolimits[𝑩Z] = \Sigma$.

**Note.** The following sentence identifies the affine representation and invokes the rule for transformed moments. Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 230-230; proof lines 232-232; manuscript p. 118.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L217-L224)
