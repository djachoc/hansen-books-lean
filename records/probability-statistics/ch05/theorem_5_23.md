[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.23

**Depends on:** Definition 5.5, Theorem 5.15, Theorem 5.22

**Regime.** Normal vector with mean μ and positive definite r by r covariance A. No additional moment condition is stated.

**Delivers.** Noncentral chi-square law and noncentrality parameter for the covariance-standardized quadratic form.

**Statement.**
**Theorem 5.23** If $X \sim \mathrm{\nobreakspace N}(\mu, 𝑨)$ with $𝑨\gt0, r \times r$, then $X^{\prime} 𝑨^{-1} X \sim \chi _ {r}^{2}(\lambda)$ where $\lambda=\mu^{\prime} 𝑨^{-1} \mu$.

**Proof.**
The fact that $𝑨\gt0$ means that we can write $𝑨=𝑪 𝑪^{\prime}$ where $𝑪$ is non-singular (see Section A.11). Then $𝑨^{-1}=𝑪^{-1 \prime} 𝑪^{-1}$ and by Theorem 5.15

$$
    Y=𝑪^{-1} X \sim \mathrm{\nobreakspace N}\left(𝑪^{-1} \mu, 𝑪^{-1} 𝑨 𝑪^{-1 \prime}\right)=\mathrm{N}\left(𝑪^{-1} \mu, 𝑪^{-1} 𝑪 𝑪^{\prime} 𝑪^{-1 \prime}\right)=\mathrm{N}\left(\mu^{\ast}, 𝑰 _ {r}\right)
$$

where $\mu^{\ast}=𝑪^{-1} \mu$. Thus by Theorem 5.22

$$
    X^{\prime} 𝑨^{-1} X=X^{\prime} 𝑪^{-1 \prime} 𝑪^{-1} X=Y^{\prime} Y \sim \chi _ {r}^{2}\left(\mu^{\ast \prime} \mu^{\ast}\right) .
$$

Since

$$
    \mu^{\ast \prime} \mu^{\ast}=\mu^{\prime} 𝑪^{-1 \prime} 𝑪^{-1} \mu=\mu^{\prime} 𝑨^{-1} \mu=\lambda,
$$

this equals $\chi _ {r}^{2}(\lambda)$ as claimed.

**Note (addendum).** Mathematical completion: Requires integer $r \ge 1$ and symmetric positive definite $𝑨 \in ℝ^{r \times r}$ ($𝑨' = 𝑨$, $𝑨 \gt 0$), ensuring by Horn and Johnson (2012, Theorem 7.2.6) and Horn and Johnson (2012, Corollary 7.1.7) a nonsingular square factor $𝑪 = 𝑨^{1/2}$ with $𝑨 = 𝑪𝑪'$ and $𝑨^{-1} = (𝑪')^{-1}𝑪^{-1} \gt 0$, so $\lambda = \mu'𝑨^{-1}\mu = \Vert 𝑪^{-1}\mu\Vert^{2} \ge 0$ (`hansen_2022_econometrics :: Theorem 5.3`, reducing to `Theorem 5.19` when $\mu = 𝟎$). More generally (Gupta and Nagar (1999, Theorem 7.8.1); Gupta and Nagar (1999, Corollary 7.8.1.1)), if $Z \sim \mathrm{N}(\boldsymbol{\mu}, 𝑰 _ {m})$ and $𝑷 \in ℝ^{m \times m}$ is symmetric, then $Z'𝑷Z \sim \chi _ {k}^{2}(\delta)$ ($k \ge 1$) **if and only if** $𝑷^{2} = 𝑷$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits(𝑷) = k$, with noncentrality parameter $\delta = \boldsymbol{\mu}'𝑷\boldsymbol{\mu} = \Vert 𝑷\boldsymbol{\mu}\Vert^{2} \ge 0$: for sufficiency, orthogonal diagonalization $𝑷 = 𝑸\mathop{\mathrm{diag}}\nolimits(𝑰 _ {k}, 𝟎)𝑸'$ (Horn and Johnson (2012, Theorem 4.1.5)) maps $Z$ to $U = 𝑸'Z \sim \mathrm{N}(𝑸'\boldsymbol{\mu}, 𝑰 _ {m})$ (`Theorem 5.15`) whose leading $k$-subvector $U _ {(1)} = 𝑸 _ {1}'Z \sim \mathrm{N}(𝑸 _ {1}'\boldsymbol{\mu}, 𝑰 _ {k})$ satisfies $Z'𝑷Z = U _ {(1)}'U _ {(1)} \sim \chi _ {k}^{2}(\boldsymbol{\mu}'𝑸 _ {1}𝑸 _ {1}'\boldsymbol{\mu}) = \chi _ {k}^{2}(\boldsymbol{\mu}'𝑷\boldsymbol{\mu})$ by `Theorem 5.22` (and for $X \sim \mathrm{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with $\boldsymbol{\Sigma} \gt 0$ and symmetric $𝑴$, $X'𝑴X \sim \chi _ {k}^{2}(\boldsymbol{\mu}'𝑴\boldsymbol{\mu}) \iff 𝑴\boldsymbol{\Sigma}𝑴 = 𝑴$ and $\mathop{\mathrm{tr}}\nolimits(𝑴\boldsymbol{\Sigma}) = k$; cf. `hansen_2022_econometrics :: Theorem 28.16`).

**Note.** Section A.11 is cited for factoring a positive definite matrix. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 315-315; proof lines 687-705; manuscript p. 119.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L183-L198)
