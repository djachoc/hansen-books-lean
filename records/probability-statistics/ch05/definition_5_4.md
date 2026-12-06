[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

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
