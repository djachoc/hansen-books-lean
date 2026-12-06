[Probability and Statistics: records](../README.md) / [`ch05`](../ch05.md) / part 2 of 3

### Result (5.7 product density of independent standard normals)

**Depends on:** Definition 5.1

**Regime.** Independent, identically distributed standard normal coordinates. No additional moment condition is stated.

**Delivers.** Product form and quadratic-form expression for the joint density.

**Statement.**

$$
    \begin{aligned}
    f\left(x _ {1}, \ldots, x _ {m}\right) & =f\left(x _ {1}\right) f\left(x _ {2}\right) \cdots f\left(x _ {m}\right) \cr
    & =\prod _ {i=1}^{m} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x _ {i}^{2}}{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{1}{2} \sum _ {i=1}^{m} \mkern0mu x _ {i}^{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right) .
    \end{aligned}
$$

**Proof.**
Let $\left\lbrace Z _ {1}, Z _ {2}, \ldots, Z _ {m}\right\rbrace$ be i.i.d. $\mathrm{N}(0,1)$. Since the $Z _ {i}$ are mutually independent the joint density is the product of the marginal densities, equalling

$$
    \begin{aligned}
    f\left(x _ {1}, \ldots, x _ {m}\right) & =f\left(x _ {1}\right) f\left(x _ {2}\right) \cdots f\left(x _ {m}\right) \cr
    & =\prod _ {i=1}^{m} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x _ {i}^{2}}{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{1}{2} \sum _ {i=1}^{m} \mkern0mu x _ {i}^{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right) .
    \end{aligned}
$$

This is called the multivariate standard normal density.

**Note (addendum).** Mathematical completion: Assumes integer dimension $m \ge 1$ and $x = (x _ {1}, \dots, x _ {m})' \in ℝ^{m}$; in the first line of the display each marginal density $f(x _ {i})$ is $\phi(x _ {i})$ from `Definition 5.1`. By mutual independence of $Z _ {1}, \dots, Z _ {m}$ and Tonelli's theorem on $ℝ^{m}$ (Bass (2024, Theorem 11.3); `Theorem A.23`), the joint law $\bigotimes _ {i=1}^{m}ℙ _ {Z _ {i}}$ is absolutely continuous with respect to $m$-dimensional Lebesgue measure with Radon–Nikodym density $\prod _ {i=1}^{m}\phi(x _ {i}) = (2\pi)^{-m/2}\exp(-x'x/2)$, which integrates to $\prod _ {i=1}^{m}\bigl(\int _ {-\infty}^{\infty}\phi(x _ {i})\thinspace dx _ {i}\bigr) = 1$ by `Theorem 5.1` (`hansen_2022_econometrics :: Definition (5.3 multivariate standard normal distribution)`).

**Note.** The section derives the displayed identity from independence and calls the resulting function the multivariate standard normal density. The proof range includes the complete multiplication. Section 5.7 Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 199-206; proof lines 197-208; manuscript p. 117.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L40-L71). Also: [`stdGaussian_eq_withDensity_euclidean`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L73-L92)

---

### Definition 5.4

**Depends on:** Definition 5.1

**Statement.**
**Definition 5.4** An $m$-vector $Z$ has the **multivariate standard normal distribution**, written $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {m}\right)$, if it has density:

$$
    f(x)=\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right) .
$$

**Note (addendum).** Mathematical completion: Requires integer dimension $m \ge 1$ and $x \in ℝ^{m}$ (`hansen_2022_econometrics :: Definition (5.3 multivariate standard normal distribution)`). Because $(2\pi)^{-m/2}\exp(-x'x/2) = \prod _ {i=1}^{m}\phi(x _ {i})$ for all $x = (x _ {1}, \dots, x _ {m})' \in ℝ^{m}$ (`Result (5.7 product density of independent standard normals)`), Tonelli's theorem (Bass (2024, Theorem 11.3)) and `Theorem 5.1` imply that $Z = (Z _ {1}, \dots, Z _ {m})' \sim \mathrm{N}(0, 𝑰 _ {m})$ if and only if its coordinates $Z _ {1}, \dots, Z _ {m}$ are mutually independent $\mathrm{N}(0, 1)$ random variables; moreover, since $x'x = \Vert x\Vert^{2}$ is invariant under the orthogonal group $O(m)$, $𝑸Z \sim \mathrm{N}(0, 𝑰 _ {m})$ for every orthogonal matrix $𝑸 \in ℝ^{m \times m}$.

**Note.** Section 5.7 Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 210-214; manuscript p. 117.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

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

---

### Definition 5.5

**Depends on:** Definition 5.4

**Statement.**
**Definition 5.5** If $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {m}\right)$ and $X=\mu+𝑩 Z$ for $q \times m 𝑩$ then $X$ has the **multivariate normal distribution**, written $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$, with a $q \times 1$ mean vector $\mu$ and $q \times q$ covariance matrix $\Sigma=𝑩 𝑩^{\prime}$.

**Note (addendum).** Mathematical completion: Denoting the law by $\mathrm{N}(\mu, \Sigma)$ in terms of $(\mu, \Sigma)$ alone (`hansen_2022_econometrics :: Definition (5.3 multivariate normal distribution)`) requires verifying that if $Z _ {1} \sim \mathrm{N}(0, 𝑰 _ {m _ {1}})$, $Z _ {2} \sim \mathrm{N}(0, 𝑰 _ {m _ {2}})$, and $𝑩 _ {1}𝑩 _ {1}' = 𝑩 _ {2}𝑩 _ {2}' = \Sigma \in ℝ^{q \times q}$ ($q, m _ {1}, m _ {2} \ge 1$), then $\mu + 𝑩 _ {1}Z _ {1}$ and $\mu + 𝑩 _ {2}Z _ {2}$ induce the exact same Borel probability measure on $(ℝ^{q}, ℬ(ℝ^{q}))$: for every $t \in ℝ^{q}$ and $X = \mu + 𝑩Z$, coordinate independence of $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ and Bass (2024, Proposition 16.5) yield the characteristic function $\varphi _ {X}(t) = 𝔼[\exp(it'X)] = \exp(it'\mu)\prod _ {j=1}^{m}𝔼[\exp(i(𝑩't) _ {j}Z _ {j})] = \exp(it'\mu - \frac{1}{2}t'𝑩𝑩't) = \exp(it'\mu - \frac{1}{2}t'\Sigma t)$ (Gupta and Nagar (1999, Theorem 2.3.2); Gupta and Nagar (1999, Theorem 2.4.1)) and MGF $\exp(t'\mu + \frac{1}{2}t'\Sigma t)$ (`Theorem 5.14`), which depend solely on $(\mu, \Sigma)$ and uniquely determine the probability measure on $ℝ^{q}$. Moreover, $\Sigma = 𝑩𝑩'$ is always symmetric positive semidefinite ($\Sigma' = \Sigma$, $v'\Sigma v = \Vert 𝑩'v\Vert^{2} \ge 0$), and conversely by Horn and Johnson (2012, Theorem 7.2.6) and Horn and Johnson (2012, Theorem 7.2.7) every symmetric ${\Sigma \ge 0}$ in $ℝ^{q \times q}$ admits a unique symmetric positive semidefinite square root $𝑪 = \Sigma^{1/2} \in ℝ^{q \times q}$ satisfying $\Sigma = 𝑪𝑪'$ (`hansen_2022_econometrics :: Definition (A.13 matrix square root)`), so $\mathrm{N}(\mu, \Sigma)$ is defined for all $\mu \in ℝ^{q}$ and all symmetric ${\Sigma \ge 0}$. When $\mathop{\mathrm{rank}}\nolimits(\Sigma) = q$ (${\Sigma \gt 0}$ by Horn and Johnson (2012, Corollary 7.1.7)), $\mathrm{N}(\mu, \Sigma)$ has a smooth Lebesgue density on $ℝ^{q}$ (`Theorem 5.11`); when $\mathop{\mathrm{rank}}\nolimits(\Sigma) = r \lt q$ (singular normal, Gupta and Nagar (1999, Definition 2.4.1), as for the OLS residual vector $\widehat{𝒆} \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑴)$ in `hansen_2022_econometrics :: Theorem 5.6`), $\mathrm{N}(\mu, \Sigma)$ is supported on the $r$-dimensional affine subspace $\mu + \mathop{\mathrm{col}}\nolimits(\Sigma)$ of $q$-dimensional Lebesgue measure zero and has no density with respect to Lebesgue measure on $ℝ^{q}$.

**Note.** Section 5.7 Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 218-218; manuscript p. 118.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Theorem 5.11

**Depends on:** Definition 5.5, Definition 5.4

**Regime.** Multivariate normal vector with invertible covariance matrix. No additional moment condition is stated.

**Delivers.** Joint density expressed through the covariance determinant and inverse.

**Statement.**
**Theorem 5.11** If $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ where $\Sigma$ is invertible then $X$ has PDF

$$
    f(x)=\frac{1}{(2 \pi)^{m / 2}(\mathop{\mathrm{det}}\nolimits \Sigma)^{1 / 2}} \exp \left(-\frac{(x-\mu)^{\prime} \Sigma^{-1}(x-\mu)}{2}\right) .
$$

**Proof.**
The density for $X$ is found by the change-of-variables $X=\mu+𝑩 Z$ which has Jacobian $(\mathop{\mathrm{det}}\nolimits \Sigma)^{-1 / 2}$.

**Note (addendum).** Mathematical completion: Let $q \ge 1$ denote the dimension of $X \in ℝ^{q}$ from `Definition 5.5` (printed as $m$ in the prefactor $(2\pi)^{m/2}$, which should read $(2\pi)^{q/2}$; cf. `hansen_2022_econometrics :: Definition (5.3 multivariate normal distribution)`). Because $\Sigma = 𝑩𝑩' \ge 0$ is symmetric positive semidefinite, invertibility of $\Sigma$ is equivalent to strict positive definiteness ${\Sigma \gt 0}$ (${\det \Sigma \gt 0}$, $\Sigma^{-1} \gt 0$) and full row rank $\mathop{\mathrm{rank}}\nolimits(𝑩) = q \le m$ by Horn and Johnson (2012, Corollary 7.1.7) and Horn and Johnson (2012, Observation 7.1.8). Note that when $q \lt m$, $𝑩 \in ℝ^{q \times m}$ in `Definition 5.5` is rectangular rather than square, so one cannot apply the diffeomorphism Jacobian formula directly to $z \mapsto \mu + 𝑩z$; instead, let $𝑪 = \Sigma^{1/2} \in ℝ^{q \times q}$ be the nonsingular symmetric square root with $\Sigma = 𝑪𝑪'$ (Horn and Johnson (2012, Theorem 7.2.6)), so $\det \Sigma = (\det 𝑪)^{2}$ and $\vert\det 𝑪\vert^{-1} = (\det \Sigma)^{-1/2}$. Then $𝑹 _ {1} := 𝑪^{-1}𝑩 \in ℝ^{q \times m}$ has orthonormal rows ($𝑹 _ {1}𝑹 _ {1}' = 𝑰 _ {q}$); completing $𝑹 _ {1}$ to an orthogonal matrix $𝑹 = [𝑹 _ {1}', 𝑹 _ {2}']' \in ℝ^{m \times m}$ ($\vert\det 𝑹\vert = 1$) maps $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ to $𝑹Z \sim \mathrm{N}(0, 𝑰 _ {m})$, so $\widetilde{Z} := 𝑹 _ {1}Z \sim \mathrm{N}(0, 𝑰 _ {q})$ and $X = \mu + 𝑪\widetilde{Z}$, after which the $C^{\infty}$ diffeomorphism $\tilde{z} \mapsto \mu + 𝑪\tilde{z}$ on $ℝ^{q}$ with inverse $\tilde{z} = 𝑪^{-1}(x - \mu)$ and Jacobian $\vert\det 𝑪^{-1}\vert = (\det \Sigma)^{-1/2}$ yields $f(x) = (2\pi)^{-q/2}(\det \Sigma)^{-1/2}\exp\bigl(-\frac{1}{2}(x - \mu)'\Sigma^{-1}(x - \mu)\bigr)$ (Gupta and Nagar (1999, Theorem 2.2.1)).

**Note.** The sentence immediately following the formula gives the change of variables and its Jacobian. In the density $m$ is the dimension of $X$. Definition 5.5 calls that dimension $q$ and uses $m$ for the dimension of $Z$; the two agree when $𝑩$ is square, which is the case assumed by the change-of-variables argument given for the theorem. If $q\lt m$ the constant is $(2\pi)^{q/2}$. Section 5.7 Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 220-224; proof lines 226-226; manuscript p. 118.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L113-L215)

---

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

---

### Theorem 5.13

**Depends on:** Definition 5.5, Theorem 5.11

**Regime.** Jointly normal subvectors with zero cross-covariance. No additional moment condition is stated.

**Delivers.** Independence of the subvectors.

**Statement.**
**Theorem 5.13** If $(X, Y)$ are multivariate normal with $\mathop{\mathrm{cov}}\nolimits(X, Y)=0$ then $X$ and $Y$ are independent.

**Proof.**
The fact that $\mathop{\mathrm{cov}}\nolimits(X, Y)=0$ means that $\Sigma$ is block diagonal

$$
    \Sigma=\left[\begin{array}{cc}
    \Sigma _ {X} & 0 \cr
    0 & \Sigma _ {Y}
    \end{array}\right] .
$$

This means that $\Sigma^{-1}=\mathop{\mathrm{diag}}\nolimits\left\lbrace\Sigma _ {X}^{-1}, \Sigma _ {Y}^{-1}\right\rbrace$ and $\mathop{\mathrm{det}}\nolimits(\Sigma)=\mathop{\mathrm{det}}\nolimits\left(\Sigma _ {X}\right) \mathop{\mathrm{det}}\nolimits\left(\Sigma _ {Y}\right)$. Hence

$$
    \begin{aligned}
    f(x, y) & =\frac{1}{(2 \pi)^{m / 2}\left(\mathop{\mathrm{det}}\nolimits\left(\Sigma _ {X}\right) \mathop{\mathrm{det}}\nolimits\left(\Sigma _ {Y}\right)\right)^{1 / 2}} \exp \left(-\frac{\left(x-\mu _ {X}, y-\mu _ {Y}\right)^{\prime} \mathop{\mathrm{diag}}\nolimits\left\lbrace\Sigma _ {X}^{-1}, \Sigma _ {Y}^{-1}\right\rbrace\left(x-\mu _ {X}, y-\mu _ {Y}\right)}{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m _ {x} / 2}\left(\mathop{\mathrm{det}}\nolimits\left(\Sigma _ {X}\right)\right)^{1 / 2}} \exp \left(-\frac{\left(x-\mu _ {X}\right)^{\prime} \Sigma _ {X}^{-1}\left(x-\mu _ {Y}\right)}{2}\right) \cr
    & \times \frac{1}{(2 \pi)^{m _ {y} / 2}\left(\mathop{\mathrm{det}}\nolimits\left(\Sigma _ {Y}\right)\right)^{1 / 2}} \exp \left(-\frac{\left(y-\mu _ {Y}\right)^{\prime} \Sigma _ {Y}^{-1}\left(y-\mu _ {Y}\right)}{2}\right)
    \end{aligned}
$$

which is the product of two multivariate normal densities. Since the joint PDF factors, the random vectors $X$ and $Y$ are independent.

**Note (printed slip).** The second line of the display for $f(x,y)$ in the proof prints the quadratic form as $(x-\mu _ {X})^{\prime}\Sigma _ {X}^{-1}(x-\mu _ {Y})$. Read $(x-\mu _ {X})^{\prime}\Sigma _ {X}^{-1}(x-\mu _ {X})$.

**Note (addendum).** Mathematical completion: In the second line of the printed proof display, $(x - \mu _ {X})'\Sigma _ {X}^{-1}(x - \mu _ {Y})$ is a typo for $(x - \mu _ {X})'\Sigma _ {X}^{-1}(x - \mu _ {X})$. Beyond that typo, two critical points are needed for Lean-4 formalization (`hansen_2022_econometrics :: Theorem 5.3`): (1) *General positive semidefinite case (singular* $\Sigma _ {X}$ *or* $\Sigma _ {Y}$): The printed proof inverts $\Sigma _ {X}$ and $\Sigma _ {Y}$, implicitly assuming $\Sigma _ {X} \gt 0$ and $\Sigma _ {Y} \gt 0$, yet the theorem holds for *all* jointly multivariate normal $(X', Y')' \in ℝ^{m _ {x} + m _ {y}}$ with $\Sigma _ {X} \ge 0$, $\Sigma _ {Y} \ge 0$, and $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝟎$—and `Theorem 5.16` (e.g., when $Y = X$), `Result (6.19 independence of residuals and sample mean)`, and `hansen_2022_econometrics :: Theorem 5.6` ($\widehat{\beta} \perp \widehat{𝒆} \mid 𝑿$ where $\mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿] = \sigma^{2}𝑴$ has rank $n - k \lt n$) invoke `Theorem 5.13` precisely when a covariance block is singular! For general $\Sigma = \mathop{\mathrm{diag}}\nolimits(\Sigma _ {X}, \Sigma _ {Y}) \ge 0$, at every $(t, s) \in ℝ^{m _ {x}} \times ℝ^{m _ {y}}$ the joint characteristic function (Gupta and Nagar (1999, Theorem 2.3.14); Gupta and Nagar (1999, Theorem 2.4.1)) and MGF (`Theorem 5.14`) factor as $\varphi _ {X,Y}(t, s) = \exp\bigl(it'\mu _ {X} + is'\mu _ {Y} - \frac{1}{2}(t'\Sigma _ {X}t + s'\Sigma _ {Y}s)\bigr) = \varphi _ {X}(t)\varphi _ {Y}(s)$, so $ℙ _ {X,Y} = ℙ _ {X} \otimes ℙ _ {Y}$ by Fourier uniqueness on $ℝ^{m _ {x}+m _ {y}}$ (conversely, $X \perp Y \implies \mathop{\mathrm{cov}}\nolimits(X, Y) = 𝟎$ by Fubini's theorem, `Theorem A.23`). (2) *Joint vs. marginal normality*: Joint normality of $(X', Y')'$ is indispensable; marginal normality $X \sim \mathrm{N}(0, 1)$ and $Y \sim \mathrm{N}(0, 1)$ with $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ fails to imply independence, as shown by taking $X \sim \mathrm{N}(0, 1)$, an independent Rademacher sign $W \in \lbrace-1, +1\rbrace$ with $ℙ(W = \pm 1) = 1/2$, and $Y = WX \sim \mathrm{N}(0, 1)$, where $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝔼[W]𝔼[X^{2}] = 0$ yet $\vert Y\vert = \vert X\vert$ almost surely.

**Note.** Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 236-236; proof lines 504-523; manuscript p. 118.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L226-L234). Also: [`theorem_5_13_euclidean`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L236-L251)

---

### Theorem 5.14

**Depends on:** Definition 5.5, Exercise 5.12

**Regime.** Multivariate normal vector X and conformable vector t. No additional moment condition is stated.

**Delivers.** Moment generating function of a multivariate normal vector.

**Statement.**
**Theorem 5.14** The moment generating function of $m \times 1 X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ is $M(t)=𝔼\left[\exp \left(t^{\prime} X\right)\right]=\exp \left[t^{\prime} \mu+\frac{1}{2} t^{\prime} \Sigma t\right]$ where $t$ is $m \times 1$.

**Proof.** Not proved in source. The book says: "For the proof see Exercise 5.12."

**Note (addendum).** Mathematical completion (omitted proof of $M(t) = \exp[t'\mu + \frac{1}{2}t'\Sigma t]$): Valid for every $t \in ℝ^{m}$, $\mu \in ℝ^{m}$, and symmetric positive semidefinite ${\Sigma \ge 0}$, whether invertible or singular (Gupta and Nagar (1999, Theorem 2.3.2); Gupta and Nagar (1999, Theorem 2.4.1); `hansen_2022_econometrics :: Definition (5.3 multivariate normal distribution)`). By `Definition 5.5` (with $m \ge 1$ here denoting the dimension of $X$), $X \stackrel{d}{=} \mu + 𝑩Z$ for some $Z = (Z _ {1}, \dots, Z _ {k})' \sim \mathrm{N}(0, 𝑰 _ {k})$ and $𝑩 \in ℝ^{m \times k}$ satisfying $\Sigma = 𝑩𝑩'$. By `Definition 5.4` and `Result (5.7 product density of independent standard normals)`, $Z _ {1}, \dots, Z _ {k}$ are mutually independent $\mathrm{N}(0, 1)$ random variables. Setting $s = 𝑩't = (s _ {1}, \dots, s _ {k})' \in ℝ^{k}$ gives $t'X = t'\mu + \sum _ {j=1}^{k}s _ {j}Z _ {j}$ and $\sum _ {j=1}^{k}s _ {j}^{2} = s's = t'𝑩𝑩't = t'\Sigma t$; using mutual independence of $\exp(s _ {1}Z _ {1}), \dots, \exp(s _ {k}Z _ {k})$ (`Theorem 4.6`) and `Theorem 5.3` ($𝔼[\exp(s _ {j}Z _ {j})] = \exp(s _ {j}^{2}/2){}$) yields $M(t) = \exp(t'\mu)\prod _ {j=1}^{k}𝔼[\exp(s _ {j}Z _ {j})] = \exp\bigl(t'\mu + \frac{1}{2}\sum _ {j=1}^{k}s _ {j}^{2}\bigr) = \exp\bigl(t'\mu + \frac{1}{2}t'\Sigma t\bigr) \lt \infty$ (and identically $𝔼[\exp(it'X)] = \exp(it'\mu - \frac{1}{2}t'\Sigma t)$ via Bass (2024, Proposition 16.5)).

**Note.** The book defers the proof to Exercise 5.12, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 242-242; manuscript p. 118.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L253-L260)

---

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

---

### Theorem 5.16

**Depends on:** Definition 5.5, Theorem 5.15, Theorem 5.13

**Regime.** Jointly normal blocks with positive definite marginal covariance matrices. No additional moment condition is stated.

**Delivers.** Both conditional normal distributions, including their means and covariances.

**Statement.**
**Theorem 5.16** If $(Y, X)$ are multivariate normal

$$
    \binom{Y}{X} \sim \mathrm{\nobreakspace N}\left(\binom{\mu _ {Y}}{\mu _ {X}},\left(\begin{array}{cc}
    \Sigma _ {Y Y} & \Sigma _ {Y X} \cr
    \Sigma _ {X Y} & \Sigma _ {X X}
    \end{array}\right)\right)
$$

with $\Sigma _ {Y Y}\gt0$ and $\Sigma _ {X X}\gt0$ then the conditional distributions are

$$
    \begin{aligned}
    & Y \mid X \sim \mathrm{\nobreakspace N}\left(\mu _ {Y}+\Sigma _ {Y X} \Sigma _ {X X}^{-1}\left(X-\mu _ {X}\right), \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y}\right) \cr
    & X \mid Y \sim \mathrm{\nobreakspace N}\left(\mu _ {X}+\Sigma _ {X Y} \Sigma _ {Y Y}^{-1}\left(Y-\mu _ {Y}\right), \Sigma _ {X X}-\Sigma _ {X Y} \Sigma _ {Y Y}^{-1} \Sigma _ {Y X}\right) .
    \end{aligned}
$$

**Proof.**
By Theorem 5.15 and matrix multiplication

$$
    \left[\begin{array}{cc}
    𝑰 & -\Sigma _ {Y X} \Sigma _ {X X}^{-1} \cr
    0 & 𝑰
    \end{array}\right]\binom{Y}{X} \sim \mathrm{\nobreakspace N}\left(\binom{\mu _ {Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \mu _ {X}}{\mu _ {X}},\left(\begin{array}{cc}
    \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y} & 0 \cr
    0 & \Sigma _ {X X}
    \end{array}\right)\right) .
$$

The zero covariance shows that $Y-\Sigma _ {Y X} \Sigma _ {X X}^{-1} X$ is independent of $X$ and distributed

$$
    \mathrm{N}\left(\mu _ {Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \mu _ {X}, \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y}\right) .
$$

This implies

$$
    Y \mid X \sim \mathrm{\nobreakspace N}\left(\mu _ {Y}+\Sigma _ {Y X} \Sigma _ {X X}^{-1}\left(X-\mu _ {X}\right), \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y}\right)
$$

as stated. The result for $X \mid Y$ is found by symmetry.

**Note (addendum).** Mathematical completion: Notice first that the conditional law of $Y \mid X$ requires *only* $\Sigma _ {XX} \gt 0$ (not $\Sigma _ {YY} \gt 0$), while $X \mid Y$ requires only $\Sigma _ {YY} \gt 0$ (Lütkepohl (2005, Proposition B.1); `hansen_2022_econometrics :: Theorem 5.3`; `hansen_2022_econometrics :: Result (5.4 joint normality implies a normal linear CEF)`). For the lower block-triangular transformation $𝑳 = \bigl[\substack{𝑰 _ {d _ {Y}}\cr 𝟎}\mkern4mu \substack{-\Sigma _ {YX}\Sigma _ {XX}^{-1}\cr 𝑰 _ {d _ {X}}}\bigr]$ in the proof (with $\Sigma _ {XY} = \Sigma _ {YX}'$), block multiplication gives $𝑳\Sigma 𝑳' = \mathop{\mathrm{diag}}\nolimits(\Sigma _ {YY\cdot X}, \Sigma _ {XX})$ where the Schur complement $\Sigma _ {YY\cdot X} := \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{-1}\Sigma _ {XY} = \mathop{\mathrm{var}}\nolimits[Y - \Sigma _ {YX}\Sigma _ {XX}^{-1}X] \ge 0$ is always symmetric positive semidefinite (Horn and Johnson (2012, Theorem 7.7.9)), and is strictly positive definite ($\Sigma _ {YY\cdot X} \gt 0$, so $Y \mid X$ has a Lebesgue density on $ℝ^{d _ {Y}}$) if and only if the joint covariance ${\Sigma \gt 0}$ (Horn and Johnson (2012, Theorem 7.7.7), since $\det \Sigma = \det(\Sigma _ {XX})\det(\Sigma _ {YY\cdot X}){}$). Under $\Sigma _ {YY} \gt 0$ and $\Sigma _ {XX} \gt 0$ alone, $\Sigma _ {YY\cdot X}$ can be singular (e.g., $Y = X$ gives $\Sigma _ {YY\cdot X} = 𝟎$), so deducing $U := Y - \mu _ {Y} - \Sigma _ {YX}\Sigma _ {XX}^{-1}(X - \mu _ {X}) \perp X$ from $\mathop{\mathrm{cov}}\nolimits(U, X) = 𝟎$ relies on the singular-covariance version of `Theorem 5.13`; by $U \perp X$ and Tonelli's theorem (Bass (2024, Theorem 11.3)), the Markov kernel $\kappa(x, B) := ℙ(\mu _ {Y} + \Sigma _ {YX}\Sigma _ {XX}^{-1}(x - \mu _ {X}) + U \in B)$ ($x \in ℝ^{d _ {X}}$, $B \in ℬ(ℝ^{d _ {Y}}){}$) satisfies $ℙ(X \in A, Y \in B) = \int _ {A}\kappa(x, B)\thinspace ℙ _ {X}(dx)$ for all Borel $A, B$, furnishing a version of the regular conditional distribution $Y \mid X = x$ even when $\Sigma _ {YY\cdot X}$ is singular. More generally, if $\Sigma _ {XX} \ge 0$ itself is **singular**, positive semidefiniteness of $\Sigma$ implies $\mathop{\mathrm{col}}\nolimits(\Sigma _ {XY}) \subset \mathop{\mathrm{col}}\nolimits(\Sigma _ {XX})$ by Horn and Johnson (2012, Observation 7.1.10), so the Moore–Penrose generalized inverse $\Sigma _ {XX}^{+}$ (Magnus and Neudecker (2019, Definition 2.1); Magnus and Neudecker (2019, Theorem 2.5); `hansen_2022_econometrics :: Definition (A.6 Moore-Penrose generalized inverse)`) satisfies $\Sigma _ {XX}\Sigma _ {XX}^{+}\Sigma _ {XY} = \Sigma _ {XY}$ and $\Sigma _ {YX}\Sigma _ {XX}^{+}\Sigma _ {XX} = \Sigma _ {YX}$. Setting $U^{+} := Y - \mu _ {Y} - \Sigma _ {YX}\Sigma _ {XX}^{+}(X - \mu _ {X})$ gives $\mathop{\mathrm{cov}}\nolimits(U^{+}, X) = \Sigma _ {YX} - \Sigma _ {YX}\Sigma _ {XX}^{+}\Sigma _ {XX} = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[U^{+}] = \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{+}\Sigma _ {XY} \ge 0$, whence $U^{+} \perp X$ by `Theorem 5.13` and $Y \mid X \sim \mathrm{N}\bigl(\mu _ {Y} + \Sigma _ {YX}\Sigma _ {XX}^{+}(X - \mu _ {X}),\thinspace \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{+}\Sigma _ {XY}\bigr)$ almost surely (Lütkepohl (2005, Proposition B.1)).

**Note.** Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 252-268; proof lines 538-562; manuscript p. 118.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (5) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L492-L644). Also: [`theorem_5_16_snd`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L754-L772), [`theorem_5_16`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L728-L752)

---

### Theorem 5.17

**Depends on:** Definition 5.5

**Regime.** Conditional normal Y given X has mean X and constant covariance, and X is marginally normal. No additional moment condition is stated.

**Delivers.** Joint normal law and reverse conditional law of X given Y.

**Statement.**
**Theorem 5.17** If

$$
    Y \mid X \sim \mathrm{\nobreakspace N}\left(X, \Sigma _ {Y Y}\right)
$$

and

$$
    X \sim \mathrm{\nobreakspace N}\left(\mu, \Sigma _ {X X}\right)
$$

then

$$
    \binom{Y}{X} \sim \mathrm{\nobreakspace N}\left(\binom{\mu}{\mu},\left(\begin{array}{cc}
    \Sigma _ {Y Y}+\Sigma _ {X X} & \Sigma _ {X X} \cr
    \Sigma _ {X X} & \Sigma _ {X X}
    \end{array}\right)\right)
$$

and

$$
    X \mid Y \sim \mathrm{\nobreakspace N}\left(\Sigma _ {Y Y}\left(\Sigma _ {Y Y}+\Sigma _ {X X}\right)^{-1} \mu+\Sigma _ {X X}\left(\Sigma _ {Y Y}+\Sigma _ {X X}\right)^{-1} Y, \Sigma _ {X X}-\Sigma _ {X X}\left(\Sigma _ {Y Y}+\Sigma _ {X X}\right)^{-1} \Sigma _ {X X}\right) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof and hypotheses): Assume $X, Y, \mu \in ℝ^{d}$ ($d \ge 1$) and $\Sigma _ {YY}, \Sigma _ {XX} \in ℝ^{d \times d}$ are symmetric positive semidefinite ($\Sigma _ {YY} \ge 0$, $\Sigma _ {XX} \ge 0$), with $\Sigma _ {YY} + \Sigma _ {XX} \gt 0$ (invertible, e.g., whenever $\Sigma _ {YY} \gt 0$ or $\Sigma _ {XX} \gt 0$ by Horn and Johnson (2012, Corollary 7.1.7)) required for $(\Sigma _ {YY} + \Sigma _ {XX})^{-1}$ in $X \mid Y$; note also the overload of notation whereby $\Sigma _ {YY}$ here denotes the conditional covariance $\mathop{\mathrm{var}}\nolimits[Y \mid X]$ rather than the marginal covariance $\mathop{\mathrm{var}}\nolimits[Y] = \Sigma _ {YY} + \Sigma _ {XX}$. (1) *Joint distribution*: For any $(t, s) \in ℝ^{d} \times ℝ^{d}$, conditioning on $X$ via the law of iterated expectations (`Theorem 4.13`; Bass (2024, Proposition 21.17); Bass (2024, Proposition 21.20)) and applying `Theorem 5.14` first to $Y \mid X \sim \mathrm{N}(X, \Sigma _ {YY})$ and then to $X \sim \mathrm{N}(\mu, \Sigma _ {XX})$ at $t + s$ gives $𝔼[\exp(t'Y + s'X)]$ ${} = 𝔼[\exp(s'X)𝔼[\exp(t'Y) \mid X]]$ ${} = \exp\bigl(\frac{1}{2}t'\Sigma _ {YY}t\bigr)𝔼[\exp((t + s)'X)]$ ${} = \exp\bigl(t'\mu + s'\mu + \frac{1}{2}[t'(\Sigma _ {YY} + \Sigma _ {XX})t + 2t'\Sigma _ {XX}s + s'\Sigma _ {XX}s]\bigr)$, matching the MGF (`Theorem 5.14`) of the stated joint normal law on $ℝ^{2d}$ (`Result (2.23 MGF characterizes the distribution)`; equivalently, $Y = X + \varepsilon$ with $\varepsilon \sim \mathrm{N}(0, \Sigma _ {YY})$ independent of $X$, and $(Y', X')'$ is linear in $(X', \varepsilon')'$ by `Theorem 5.15`). (2) *Reverse conditional distribution*: Assuming $\Sigma _ {YY} + \Sigma _ {XX} \gt 0$, applying `Theorem 5.16` (Lütkepohl (2005, Proposition B.1)) to $(Y, X)$—conditioning $X$ on $Y$, which requires only invertibility of $\mathop{\mathrm{var}}\nolimits[Y] = \Sigma _ {YY} + \Sigma _ {XX}$—gives $X \mid Y \sim \mathrm{N}\bigl(\mu + \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}(Y - \mu),\thinspace \Sigma _ {XX} - \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}\Sigma _ {XX}\bigr)$, and rewriting $(𝑰 _ {d} - \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1})\mu = [(\Sigma _ {YY} + \Sigma _ {XX}) - \Sigma _ {XX}] (\Sigma _ {YY} + \Sigma _ {XX})^{-1}\mu = \Sigma _ {YY}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}\mu$ yields the stated posterior mean (when $\Sigma _ {XX} \gt 0$ and $\Sigma _ {YY} \gt 0$, `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)` also writes the posterior covariance and mean in precision form as $(\Sigma _ {XX}^{-1} + \Sigma _ {YY}^{-1})^{-1}$ and $(\Sigma _ {XX}^{-1} + \Sigma _ {YY}^{-1})^{-1}(\Sigma _ {XX}^{-1}\mu + \Sigma _ {YY}^{-1}Y)$; if $\Sigma _ {YY} + \Sigma _ {XX} \ge 0$ is singular, replacing $(\Sigma _ {YY} + \Sigma _ {XX})^{-1}$ by $(\Sigma _ {YY} + \Sigma _ {XX})^{+}$ holds almost surely by `Theorem 5.16`).

**Note.** Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 272-297; manuscript p. 118-119.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L774-L862)

---

### Theorem 5.18

**Depends on:** Definition 5.4, Theorem 3.2

**Regime.** Multivariate standard normal vector with r coordinates. No additional moment condition is stated.

**Delivers.** Central chi-square law with r degrees of freedom for the sum of squares.

**Statement.**
**Theorem 5.18** Let $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {r}\right)$ be multivariate standard normal. Then $Z^{\prime} Z \sim \chi _ {r}^{2}$.

**Proof.**
The MGF of $Z^{\prime} Z$ is

$$
    \begin{aligned}
    𝔼\left[\exp \left(t Z^{\prime} Z\right)\right] & =\int _ {ℝ^{r}} \exp \left(t x^{\prime} x\right) \frac{1}{(2 \pi)^{r / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right) d x \cr
    & =\int _ {ℝ^{r}} \frac{1}{(2 \pi)^{r / 2}} \exp \left(-\frac{x^{\prime} x}{2}(1-2 t)\right) d x \cr
    & =(1-2 t)^{-r / 2} \int _ {ℝ^{r}} \frac{1}{(2 \pi)^{r / 2}} \exp \left(-\frac{u^{\prime} u}{2}\right) d u \cr
    & =(1-2 t)^{-r / 2} . \qquad (5.2)
    \end{aligned}
$$

The third equality uses the change of variables $u=(1-2 t)^{1 / 2} x$ and the final equality is the normal probability integral. The MGF (5.2) equals the MGF of $\chi _ {r}^{2}$ from Theorem 3.2. Thus $Z^{\prime} Z \sim \chi _ {r}^{2}$.

**Note (addendum).** Mathematical completion: Assumes integer dimension $r \ge 1$, and the MGF derivation holds specifically on the half-line $t \lt 1/2$ (for $t \ge 1/2$, $1 - 2t \le 0$ and $𝔼[\exp(tZ'Z)] = +\infty$; Gupta and Nagar (1999, Theorem 2.3.13); `hansen_2022_econometrics :: Theorem 5.3`). For every $t \lt 1/2$, $1 - 2t \gt 0$ so $x \mapsto u = (1 - 2t)^{1/2}x$ is a linear $C^{\infty}$ diffeomorphism of $ℝ^{r}$ onto $ℝ^{r}$ with inverse $x = (1 - 2t)^{-1/2}u$ and Jacobian $\vert\det((1 - 2t)^{-1/2}𝑰 _ {r})\vert = (1 - 2t)^{-r/2}$, while $\int _ {ℝ^{r}}(2\pi)^{-r/2}\exp(-u'u/2)\thinspace du = 1$ by `Result (5.7 product density of independent standard normals)` and `Theorem 5.1`. Because $M _ {Z'Z}(t) = (1 - 2t)^{-r/2}$ coincides with the $\chi _ {r}^{2}$ MGF (`Theorem 3.2`) throughout the open neighborhood $(-1/2, 1/2)$ of $t = 0$, `Result (2.23 MGF characterizes the distribution)` yields $Z'Z \sim \chi _ {r}^{2}$. As a key statistical application (`Theorem 6.12`, `Result (6.19 independence of residuals and sample mean)`), for i.i.d. $X _ {1}, \dots, X _ {n} \sim \mathrm{N}(\mu, \sigma^{2})$ ($n \ge 2, \sigma \gt 0$) with $Z _ {i} = (X _ {i} - \mu)/\sigma$, choosing an orthogonal Helmert matrix $𝑯 = [n^{-1/2}𝟏 _ {n},\thinspace 𝑯 _ {2}']' \in ℝ^{n \times n}$ ($𝑯 _ {2}𝟏 _ {n} = 𝟎$, $𝑯 _ {2}𝑯 _ {2}' = 𝑰 _ {n-1}$; Gupta and Nagar (1999, Theorem 3.3.6)) maps $Z \sim \mathrm{N}(𝟎, 𝑰 _ {n})$ to $U = 𝑯Z \sim \mathrm{N}(𝟎, 𝑰 _ {n})$ (`Theorem 5.15`), so $U _ {1} = \sqrt{n}\bar{Z} _ {n} \sim \mathrm{N}(0, 1)$ and $U _ {(2)} = 𝑯 _ {2}Z \sim \mathrm{N}(𝟎, 𝑰 _ {n-1})$ are independent (`Theorem 5.13`) and $(n - 1)s^{2}/\sigma^{2} = Z'(𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}')Z = U _ {(2)}'U _ {(2)} \sim \chi _ {n-1}^{2}$ is independent of $\bar{X} _ {n}$ (with multivariate Wishart counterpart in `hansen_2022_econometrics :: Theorem 11.10`).

**Note.** Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 305-305; proof lines 564-575; manuscript p. 119.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L25-L48). Also: [`theorem_5_18_multivariate`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L50-L62)

---

[Previous part](part_01.md) · [Next part](part_03.md)
