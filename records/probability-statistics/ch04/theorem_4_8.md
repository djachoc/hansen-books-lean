[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.8

**Depends on:** Definition 4.11, Definition (4.12 uncorrelated random variables)

**Regime.** Independent random variables with finite variances.

**Delivers.** Zero covariance.

**Statement.**
**Theorem 4.8** If $X$ and $Y$ are independent with finite variances, then $X$ and $Y$ are uncorrelated.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof, moment caveat, and Gaussian converse counterexample): (1) *Proof*: Finite variances imply $𝔼\vert X\vert \le \frac{1}{2}(1 + 𝔼[X^{2}]) \lt \infty$ and $𝔼\vert Y\vert \le \frac{1}{2}(1 + 𝔼[Y^{2}]) \lt \infty$ (in fact finite first absolute moments $𝔼\vert X\vert \lt \infty$ and $𝔼\vert Y\vert \lt \infty$ already suffice; Davidson (1994, Theorem 9.17)). Applying `Theorem 4.5` with the Borel identity maps $g(x) = x$ and $h(y) = y$ yields $𝔼[X Y] = 𝔼[X]𝔼[Y]$, so `Definition 4.12` gives $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝔼[XY] - 𝔼[X]𝔼[Y] = 0$ (and $\mathop{\mathrm{corr}}\nolimits(X, Y) = 0$ whenever $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$). (2) *Moment necessity*: If $X$ and $Y$ lack finite first moments—e.g., independent $X, Y \sim \mathop{\mathrm{Cauchy}}\nolimits(0, 1)$ (`Result (3.13 Cauchy integer moments)`)—then $𝔼\vert X\vert = 𝔼\vert Y\vert = \infty$, so $\mathop{\mathrm{cov}}\nolimits(X, Y)$ does not exist. (3) *Failure of the converse even for smooth Gaussian transformations*: Beyond `Example (4.12 uncorrelated dependent pair)`, let $X \sim \mathrm{N}(0, 1)$ and $Y = X^{2}$ (`hansen_2022_econometrics :: Definition (2.8 mean independence)`): all moments are finite with $𝔼[X] = 𝔼[X^{3}] = 0$ (`Result (3.12 normal moments)`, `Theorem 2.16`), so $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝔼[X^{3}] - 𝔼[X]𝔼[X^{2}] = 0$ and $\mathop{\mathrm{corr}}\nolimits(X, Y) = 0$, yet $Y = X^{2}$ is deterministically dependent on $X$ (e.g., $ℙ[\vert X\vert \le 1/2, Y \gt 1] = 0 \ne ℙ[\vert X\vert \le 1/2]ℙ[X^{2} \gt 1] \gt 0$).

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 647-647; manuscript p. 92.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L150-L167). Also: [`theorem_4_8`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L143-L148)
