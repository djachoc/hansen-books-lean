[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.10

**Depends on:** Definition 5.4

**Regime.** Standard multivariate normal vector of dimension m. No additional moment condition is stated.

**Delivers.** Zero mean vector and identity covariance matrix.

**Statement.**
**Theorem 5.10** The mean and covariance martix of $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {m}\right)$ are $𝔼[Z]=0$ and $\mathop{\mathrm{var}}\nolimits[Z]=𝑰 _ {m}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $𝔼[Z] = 0$ and $\mathop{\mathrm{var}}\nolimits[Z] = 𝑰 _ {m}$): Let $m \ge 1$ and $Z = (Z _ {1}, \dots, Z _ {m})' \sim \mathrm{N}(0, 𝑰 _ {m})$. By `Definition 5.4` and `Result (5.7 product density of independent standard normals)`, the joint density of $Z$ factors on $ℝ^{m}$ as $\prod _ {i=1}^{m}\phi(x _ {i})$, so integrating out the remaining $m - 1$ coordinates via Tonelli's theorem (Bass (2024, Theorem 11.3); `Theorem A.23`) and `Theorem 5.1` shows that $Z _ {1}, \dots, Z _ {m}$ are mutually independent $\mathrm{N}(0, 1)$ random variables (`hansen_2022_econometrics :: Definition (5.3 multivariate standard normal distribution)`). By `Theorem 5.5`, each coordinate satisfies $𝔼[Z _ {i}^{2}] = 1 \lt \infty$ (hence $𝔼\Vert Z\Vert^{2} = m \lt \infty$), $𝔼[Z _ {i}] = 0$, and $\mathop{\mathrm{var}}\nolimits[Z _ {i}] = 1$, giving $𝔼[Z] = (𝔼[Z _ {1}], \dots, 𝔼[Z _ {m}])' = 0$; for $i \ne j$, mutual independence and Fubini's theorem (`Theorem A.23`) yield $\mathop{\mathrm{cov}}\nolimits(Z _ {i}, Z _ {j}) = 𝔼[Z _ {i}Z _ {j}] - 𝔼[Z _ {i}]𝔼[Z _ {j}] = 𝔼[Z _ {i}]𝔼[Z _ {j}] = 0$, so $\mathop{\mathrm{var}}\nolimits[Z] = 𝑰 _ {m}$.

**Note.** Section 5.7 Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 216-216; manuscript p. 117.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L94-L104). Also: [`theorem_5_10_stdGaussian`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L106-L111)
