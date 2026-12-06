[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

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
