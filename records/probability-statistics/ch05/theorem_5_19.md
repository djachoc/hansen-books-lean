[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.19

**Depends on:** Definition 5.5, Theorem 5.15, Theorem 5.18

**Regime.** Mean-zero normal vector with positive definite r by r covariance matrix A. No additional moment condition is stated.

**Delivers.** Central chi-square law for the covariance-standardized quadratic form.

**Statement.**
**Theorem 5.19** If $X \sim \mathrm{\nobreakspace N}(0, 𝑨)$ with $𝑨\gt0, r \times r$, then $X^{\prime} 𝑨^{-1} X \sim \chi _ {r}^{2}$.

**Proof.**
The fact that $𝑨\gt0$ means that we can write $𝑨=𝑪 𝑪^{\prime}$ where $𝑪$ is non-singular (see Section A.11). Then $𝑨^{-1}=𝑪^{-1 \prime} 𝑪^{-1}$ and by Theorem 5.15

$$
    Z=𝑪^{-1} X \sim \mathrm{\nobreakspace N}\left(0, 𝑪^{-1} 𝑨 𝑪^{-1 \prime}\right)=\mathrm{N}\left(0, 𝑪^{-1} 𝑪 𝑪^{\prime} 𝑪^{-1 \prime}\right)=\mathrm{N}\left(0, 𝑰 _ {r}\right) .
$$

Thus by Theorem 5.18

$$
    X^{\prime} 𝑨^{-1} X=X^{\prime} 𝑪^{-1 \prime} 𝑪^{-1} X=Z^{\prime} Z \sim \chi _ {r}^{2}\left(\mu^{\ast \prime} \mu^{\ast}\right) .
$$

Since

$$
    \mu^{\ast \prime} \mu^{\ast}=\mu^{\prime} 𝑪^{-1 \prime} 𝑪^{-1} \mu=\mu^{\prime} 𝑨^{-1} \mu=\lambda,
$$

this equals $\chi _ {r}^{2}(\lambda)$ as claimed.

**Note (printed slip).** The last display of the proof prints $Z^{\prime}Z \sim \chi _ {r}^{2}(\mu^{\ast\prime}\mu^{\ast})$, and the proof closes with “Since $\mu^{\ast\prime}\mu^{\ast}=\mu^{\prime}𝑪^{-1\prime}𝑪^{-1}\mu=\mu^{\prime}𝑨^{-1}\mu=\lambda$, this equals $\chi _ {r}^{2}(\lambda)$ as claimed”. These lines repeat the end of the proof of Theorem 5.23. Here $X$ has mean zero, and $\mu$, $\mu^{\ast}$ and $\lambda$ are not defined. Read $X^{\prime}𝑨^{-1}X=Z^{\prime}Z \sim \chi _ {r}^{2}$, which follows from Theorem 5.18 because $Z \sim \mathrm{N}(0,𝑰 _ {r})$; the proof ends there.

**Note (addendum).** Mathematical completion: Requires integer $r \ge 1$ and symmetric positive definite $𝑨 \in ℝ^{r \times r}$ ($𝑨' = 𝑨$, $𝑨 \gt 0$), which by Horn and Johnson (2012, Theorem 7.2.6) and Horn and Johnson (2012, Corollary 7.1.7) guarantees a nonsingular square factor $𝑪 = 𝑨^{1/2}$ satisfying $𝑨 = 𝑪𝑪'$ and $𝑨^{-1} = (𝑪')^{-1}𝑪^{-1} \gt 0$. With the copy-paste slip from `Theorem 5.23` at the end of the printed proof corrected, $Z = 𝑪^{-1}X \sim \mathrm{N}(𝟎, 𝑰 _ {r})$ and `Theorem 5.18` directly yield $X'𝑨^{-1}X = Z'Z \sim \chi _ {r}^{2}$ (`hansen_2022_econometrics :: Theorem 5.3`). Three foundational extensions of `Theorem 5.18`–`Theorem 5.19` govern normal regression inference (`hansen_2022_econometrics :: Theorem 5.7`, `hansen_2022_econometrics :: Theorem 5.13`): (1) *Symmetric idempotent quadratic-form characterization* (Gupta and Nagar (1999, Corollary 7.8.1.1); Lütkepohl (2005, Proposition B.3)): For $Z \sim \mathrm{N}(𝟎, 𝑰 _ {m})$ and symmetric $𝑷 \in ℝ^{m \times m}$, $Z'𝑷Z \sim \chi _ {r}^{2}$ ($r \ge 1$) **if and only if** $𝑷^{2} = 𝑷$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits(𝑷) = r$ (Magnus and Neudecker (2019, Theorem 1.21); `hansen_2022_econometrics :: Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`). Indeed, by the real spectral theorem (Horn and Johnson (2012, Theorem 4.1.5)), $𝑷 = 𝑸\mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {m})𝑸'$ with $𝑸'𝑸 = 𝑰 _ {m}$, so $U = 𝑸'Z \sim \mathrm{N}(𝟎, 𝑰 _ {m})$ (`Theorem 5.15`) gives $Z'𝑷Z = \sum _ {j=1}^{m}\lambda _ {j}U _ {j}^{2}$ with MGF $\prod _ {j=1}^{m}(1 - 2\lambda _ {j}t)^{-1/2}$ for $\vert t\vert$ small; if $𝑷^{2} = 𝑷$ of trace $r$, its eigenvalues are $r$ ones and $m - r$ zeros so $Z'𝑷Z = \sum _ {j=1}^{r}U _ {j}^{2} \sim \chi _ {r}^{2}$ by `Theorem 5.18`, whereas conversely $\prod _ {j=1}^{m}(1 - 2\lambda _ {j}t) = (1 - 2t)^{r}$ forces $r$ eigenvalues $\lambda _ {j} = 1$ and $m - r$ eigenvalues $\lambda _ {j} = 0$, hence $𝑷^{2} = 𝑷$ (for $X \sim \mathrm{N}(𝟎, \boldsymbol{\Sigma})$ with $\boldsymbol{\Sigma} \ge 0$, $X'𝑴X \sim \chi _ {r}^{2} \iff \boldsymbol{\Sigma}^{1/2}𝑴\boldsymbol{\Sigma}^{1/2}$ is idempotent of trace $r$; in particular $X'\boldsymbol{\Sigma}^{+}X \sim \chi _ {\mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Sigma})}^{2}$ by Magnus and Neudecker (2019, Theorem 2.5)). (2) *Linear-quadratic and Craig–Sakamoto independence* (Gupta and Nagar (1999, Corollary 7.8.5.1); Gupta and Nagar (1999, Theorem 7.8.5)): For $Z \sim \mathrm{N}(𝟎, 𝑰 _ {m})$, $𝑩 \in ℝ^{p \times m}$, and symmetric $𝑴, 𝑵 \in ℝ^{m \times m}$, $𝑩Z \perp Z'𝑴Z \iff 𝑩𝑴 = 𝟎$, and $Z'𝑴Z \perp Z'𝑵Z \iff 𝑴𝑵 = 𝟎$ (under $X \sim \mathrm{N}(𝟎, \boldsymbol{\Sigma})$ with $\boldsymbol{\Sigma} \gt 0$: $𝑩\boldsymbol{\Sigma}𝑴 = 𝟎$ and $𝑴\boldsymbol{\Sigma}𝑵 = 𝟎$). Sufficiency follows because $𝑩𝑴 = 𝟎$ (resp. $𝑴𝑵 = 𝟎$) gives $\mathop{\mathrm{cov}}\nolimits(𝑩Z, 𝑴Z) = 𝑩𝑴 = 𝟎$ (resp. $\mathop{\mathrm{cov}}\nolimits(𝑴Z, 𝑵Z) = 𝑴𝑵 = 𝟎$), hence $𝑩Z \perp 𝑴Z$ (resp. $𝑴Z \perp 𝑵Z$) by `Theorem 5.13`, and writing $𝑴 = 𝑸 _ {1}\boldsymbol{\Lambda} _ {1}𝑸 _ {1}'$ ($\boldsymbol{\Lambda} _ {1}$ invertible diagonal of nonzero eigenvalues) expresses $Z'𝑴Z = (𝑴Z)'𝑸 _ {1}\boldsymbol{\Lambda} _ {1}^{-1}𝑸 _ {1}'(𝑴Z)$ as a measurable function of $𝑴Z$; conversely, if $𝑩Z \perp Z'𝑴Z$, then for every $v \in ℝ^{p}$ and $b = 𝑩'v$, factoring the joint MGF $𝔼[\exp(sb'Z + tZ'𝑴Z)] = \det(𝑰 _ {m} - 2t𝑴)^{-1/2}\exp\bigl(\frac{1}{2}s^{2}b'(𝑰 _ {m} - 2t𝑴)^{-1}b\bigr) = \exp(\frac{1}{2}s^{2}b'b)\det(𝑰 _ {m} - 2t𝑴)^{-1/2}$ near $(0, 0)$ forces $b'(𝑰 _ {m} - 2t𝑴)^{-1}b \equiv b'b$, whose second $t$-derivative at ${0}$ gives $4\Vert 𝑴b\Vert^{2} = 0$, i.e. $𝑩𝑴 = 𝟎$ (and for $𝑴, 𝑵 \ge 0$, factoring $\det(𝑰 _ {m} - 2s𝑴 - 2t𝑵) = \det(𝑰 _ {m} - 2s𝑴)\det(𝑰 _ {m} - 2t𝑵)$ and extracting the $s t$ coefficient of $-\frac{1}{2}\log\det$ gives $2\mathop{\mathrm{tr}}\nolimits(𝑴𝑵) = 2\Vert 𝑴^{1/2}𝑵^{1/2}\Vert _ {F}^{2} = 0$, so $𝑴𝑵 = 𝟎$, extended to general symmetric $𝑴, 𝑵$ in Gupta and Nagar (1999, Theorem 7.8.5)). (3) *Cochran's theorem* (Gupta and Nagar (1999, Theorem 7.8.7)): For symmetric $𝑴 _ {1}, \dots, 𝑴 _ {k} \in ℝ^{m \times m}$ with $\sum _ {j=1}^{k}𝑴 _ {j} = 𝑰 _ {m}$, the quadratic forms $Z'𝑴 _ {j}Z \sim \chi _ {r _ {j}}^{2}$ are mutually independent if and only if $\sum _ {j=1}^{k}\mathop{\mathrm{rank}}\nolimits(𝑴 _ {j}) = m$ (equivalently $𝑴 _ {j}^{2} = 𝑴 _ {j}$ and $𝑴 _ {i}𝑴 _ {j} = 𝟎$ for all $i \ne j$).

**Note.** The proof cites Section A.11 for the factorization of A. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 307-307; proof lines 577-595; manuscript p. 119.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (5) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L64-L71). Also: [`theorem_5_19_hasLaw`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L73-L84)
