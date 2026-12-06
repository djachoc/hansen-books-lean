[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.8

**Depends on:** Definition 11.1

**Regime.** k x 1 random vector X with finite covariance matrix Sigma = var[X].

**Delivers.** Identification of the j-th principal component weight vector h_j as the eigenvector of Sigma associated with its j-th ordered eigenvalue lambda_j.

**Statement.**
**Theorem 11.8** The principal components of $X$ are $U _ {j}=h _ {j}^{\prime} X$, where $h _ {j}$ is the eigenvector of $\Sigma$ associated with the $j^{t h}$ ordered eigenvalue $\lambda _ {j}$ of $\Sigma$.

**Proof.**
The principal components of $X$ are linear combinations $h^{\prime} X$ ranked by contribution to variance. By the properties of quadratic forms (Section A.15) the weight vectors $h _ {j}$ are the eigenvectors of $\Sigma=\mathop{\mathrm{var}}\nolimits[X]$.

**Note (addendum).** Mathematical completion (complete inductive spectral proof): Assume $𝔼\Vert X\Vert^{2} \lt \infty$ so $\Sigma := \mathop{\mathrm{var}}\nolimits[X] \in ℝ^{k \times k}$ is finite, real symmetric, and positive semidefinite with ordered eigenvalues $\lambda _ {1} \ge \lambda _ {2} \ge \dots \ge \lambda _ {k} \ge 0$ (`Theorem A.3`). *Proof* (cf. Horn and Johnson (2012, Theorem 4.2.2) and Magnus and Neudecker (2019, Theorem 17.2)): Proceed by induction on $j \in \lbrace1, \dots, k\rbrace$. Suppose orthonormal vectors $h _ {1}, \dots, h _ {j-1}$ have been chosen with $\Sigma h _ {\ell} = \lambda _ {\ell}h _ {\ell}$ for $1 \le \ell \lt j$ (vacuous at $j = 1$). Because $\Sigma$ is symmetric, the $(k - j + 1)$-dimensional orthogonal complement $𝒱 _ {j} := \mathop{\mathrm{span}}\nolimits\lbrace h _ {1}, \dots, h _ {j-1}\rbrace^{\perp}$ is $\Sigma$-invariant ($v \in 𝒱 _ {j} \implies h _ {\ell}^{\prime}(\Sigma v) = (\Sigma h _ {\ell})^{\prime}v = \lambda _ {\ell}h _ {\ell}^{\prime}v = 0$ for $\ell \lt j$), so applying `Theorem A.3` to $\Sigma\vert _ {𝒱 _ {j}}$ extends $\lbrace h _ {1}, \dots, h _ {j-1}\rbrace$ by an orthonormal eigenbasis $\lbrace q _ {j}, \dots, q _ {k}\rbrace$ of $𝒱 _ {j}$ satisfying $\Sigma q _ {\ell} = \lambda _ {\ell}q _ {\ell}$ ($j \le \ell \le k$). Every feasible $h \in ℝ^{k}$ with $h^{\prime}h = 1$ and $h^{\prime}h _ {1} = \dots = h^{\prime}h _ {j-1} = 0$ expands uniquely as $h = \sum _ {\ell=j}^{k}c _ {\ell}q _ {\ell}$ with $\sum _ {\ell=j}^{k}c _ {\ell}^{2} = 1$, giving $\mathop{\mathrm{var}}\nolimits[h^{\prime}X] = h^{\prime}\Sigma h = \sum _ {\ell=j}^{k}\lambda _ {\ell}c _ {\ell}^{2} \le \lambda _ {j}\sum _ {\ell=j}^{k}c _ {\ell}^{2} = \lambda _ {j}$, with equality attained at $h _ {j} = q _ {j}$ (and uniquely up to sign $\pm q _ {j}$ if and only if $\lambda _ {j} \gt \lambda _ {j+1}$ when $j \lt k$).

**Note.** The paragraph immediately preceding Theorem 11.8 deduces the eigenvector characterization from the extrema of quadratic forms in Appendix A.15. Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 803-803; proof lines 801-801; manuscript p. 321.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1448-L1562). Also: [`theorem_11_8_eq_case_unique_sign`](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1564-L1649)
