[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.21

**Depends on:** Definition 4.20, Definition (4.18 transpose)

**Statement.**
**Definition 4.21** The $m \times m$ **covariance matrix** of $X \in ℝ^{m}$ is

$$
    \mathop{\mathrm{var}}\nolimits[X]=𝔼\left[(X-𝔼[X])(X-𝔼[X])^{\prime}\right] .
$$

and is commonly written as $\mathop{\mathrm{var}}\nolimits[X]=\Sigma$.

**Note (addendum).** Mathematical completion: All $m^{2}$ entries of $\Sigma = \mathop{\mathrm{var}}\nolimits[X]$ exist and are finite if and only if $𝔼[X _ {j}^{2}] \lt \infty$ for all $j = 1, \ldots, m$, equivalently $𝔼[\Vert X\Vert^{2}] = \sum _ {j=1}^{m} 𝔼[X _ {j}^{2}] \lt \infty$ (under which `Theorem 4.11` gives $𝔼\vert(X _ {i} - 𝔼[X _ {i}])(X _ {j} - 𝔼[X _ {j}])\vert \lt \infty$ for every pair $(i, j)$; cf. `hansen_2022_econometrics :: Definition (2.21 covariance matrix)` and Magnus and Neudecker (2019, Definition (Eq. 12.9))). Expanding the outer product by entrywise linearity yields $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[XX^{\prime}] - 𝔼[X]𝔼[X]^{\prime}$ and $\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[X]) = 𝔼[\Vert X - 𝔼[X]\Vert^{2}]$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1192-1198; manuscript p. 102.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
