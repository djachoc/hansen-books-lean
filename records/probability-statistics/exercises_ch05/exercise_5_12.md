[Probability and Statistics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.12

**Depends on:** Definition 5.5, Exercise 5.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.12** Show that the MGF of $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma) \in ℝ^{m}$ is

$$
    M(t)=𝔼\left[\exp \left(t^{\prime} X\right)\right]=\exp \left(t^{\prime} \mu+\frac{1}{2} t^{\prime} \Sigma t\right) .
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Write $X=\mu+\Sigma^{1 / 2} Z$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $m \ge 1$, $\mu \in ℝ^{m}$, symmetric positive semidefinite $\Sigma \in ℝ^{m \times m}$ (${\Sigma \ge 0}$), and $t \in ℝ^{m}$; in the hint, $\Sigma^{1/2}$ denotes the unique symmetric positive semidefinite square root satisfying $(\Sigma^{1/2})' = \Sigma^{1/2} \ge 0$ and $\Sigma^{1/2}\Sigma^{1/2} = \Sigma$ (Horn and Johnson (2012, Theorem 7.2.6); `hansen_2022_econometrics :: Definition (A.13 matrix square root)`) with $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ (or any matrix factor $𝑩$ with $𝑩𝑩' = \Sigma$ as in `Definition 5.5`, without requiring $\Sigma$ to be invertible).

**Note.** Asks for a proof of Theorem 5.14. Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 738-742; manuscript p. 127.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
