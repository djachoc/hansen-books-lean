[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.21

**Depends on:** Definition 4.21, Definition 4.12

**Regime.** Any m by m covariance matrix of a random vector. No further condition stated.

**Delivers.** Symmetry and positive semidefiniteness of the covariance matrix.

**Statement.**
**Theorem 4.21** **Properties of the covariance matrix**. Any $m \times m$ covariance matrix $\Sigma$ satisfies:

1. Symmetric: $\Sigma=\Sigma^{\prime}$.
2. Positive semi-definite: For any $m \times 1 a \neq 0, a^{\prime} \Sigma a \geq 0$.

**Proof.**
Symmetry holds because $\mathop{\mathrm{cov}}\nolimits\left(X _ {i}, X _ {j}\right)=\mathop{\mathrm{cov}}\nolimits\left(X _ {j}, X _ {i}\right)$. For positive semi-definiteness,

$$
    \begin{aligned}
    a^{\prime} \Sigma a & =a^{\prime} 𝔼\left[(X-𝔼[X])(X-𝔼[X])^{\prime}\right] a \cr
    & =𝔼\left[a^{\prime}(X-𝔼[X])(X-𝔼[X])^{\prime} a\right] \cr
    & =𝔼\left[\left(a^{\prime}(X-𝔼[X])\right)^{2}\right] \cr
    & =𝔼\left[Z^{2}\right]
    \end{aligned}
$$

where $Z=a^{\prime}(X-𝔼[X])$. Since $Z^{2} \geq 0, 𝔼\left[Z^{2}\right] \geq 0$ and $a^{\prime} \Sigma a \geq 0$.

**Note (addendum).** Mathematical completion (finite second moment, PSD nullspace characterization, and Schur-complement link to linear projection): Assumes $𝔼[\Vert X\Vert^{2}] \lt \infty$ so $\Sigma = \mathop{\mathrm{var}}\nolimits[X] \in ℝ^{m \times m}$ is finite (`Matrix.PosSemidef` in `Mathlib`; Horn and Johnson (2012, Example 7.0.2), Magnus and Neudecker (2019, Theorem 12.1), `Definition (A.11 positive semi-definite matrix)`). Pulling $a^{\prime}$ and $a$ inside the expectation in the second line uses finite-sum linearity $a^{\prime}𝔼[M]a = \sum _ {i=1}^{m}\sum _ {j=1}^{m} a _ {i}a _ {j}𝔼[M _ {ij}] = 𝔼[a^{\prime}Ma]$ for $M = (X - 𝔼[X])(X - 𝔼[X])^{\prime}$, showing $a^{\prime}\Sigma a = \mathop{\mathrm{var}}\nolimits[a^{\prime}X] \ge 0$ (including at $a = 0$). Moreover, by Horn and Johnson (2012, Observation 7.1.6), for $a \in ℝ^{m}$, $\Sigma a = 0 \iff a^{\prime}\Sigma a = 𝔼[(a^{\prime}(X - 𝔼[X]))^{2}] = 0 \iff a^{\prime}X = a^{\prime}𝔼[X]$ $ℙ$-almost surely (`Result (2.16 variance and degeneracy)`); hence $\Sigma$ is singular ($\det\Sigma = 0$) if and only if $X$ lies $ℙ$-almost surely in a proper affine hyperplane $\lbrace x \in ℝ^{m} : a^{\prime}x = c\rbrace$ for some $a \ne 0$, and $\Sigma$ is strictly positive definite ($\Sigma \succ 𝟎$, `Matrix.PosDef` in `Mathlib`) if and only if no non-zero linear combination $a^{\prime}X$ is $ℙ$-almost surely constant. In companion econometric regression (`hansen_2022_econometrics :: Assumption 2.1` and `hansen_2022_econometrics :: Theorem 2.10`), for the intercept-augmented regressor $\tilde{X} := (X^{\prime}, 1)^{\prime} \in ℝ^{m+1}$, $\Sigma = 𝔼[XX^{\prime}] - 𝔼[X]𝔼[X]^{\prime}$ is the Schur complement of $[1] \succ 0$ in $𝔼[\tilde{X}\tilde{X}^{\prime}] = \bigl[\substack{𝔼[XX^{\prime}]\cr 𝔼[X]^{\prime}}\mkern4mu \substack{𝔼[X]\cr 1}\bigr]$, so Horn and Johnson (2012, Theorem 7.7.7) proves $𝔼[\tilde{X}\tilde{X}^{\prime}] \succ 𝟎 \iff \mathop{\mathrm{var}}\nolimits[X] \succ 𝟎$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1213-1216; proof lines 1218-1229; manuscript p. 102.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L81-L105)
