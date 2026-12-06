[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.3 multivariate standard normal distribution)

**Depends on:** Definition (5.2 standard normal distribution)

**Statement.**
We say that the $k$-vector $Z$ has a **multivariate standard normal distribution**, written $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)$, if it has the joint density

$$
    f(x)=\frac{1}{(2 \pi)^{k / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right), \quad x \in ℝ^{k} .
$$

The mean and covariance matrix of $Z$ are 0 and $𝑰 _ {k}$, respectively. The multivariate joint density factors into the product of univariate normal densities, so the elements of $Z$ are mutually independent standard normals.

**Note (addendum).** Mathematical completion: Requires integer dimension $k \ge 1$ and $x = (x _ {1}, \dots, x _ {k})' \in ℝ^{k}$. Because $(2\pi)^{-k/2}\exp(-x'x/2) = \prod _ {j=1}^{k}\phi(x _ {j})$ (`hansen_2022_probabilitystatistics :: Definition 5.4`), Tonelli's theorem gives $\int _ {ℝ^{k}} f(x)\thinspace dx = \bigl(\int _ {-\infty}^{\infty}\phi(u)\thinspace du\bigr)^{k} = 1$, and $Z = (Z _ {1}, \dots, Z _ {k})' \sim \mathrm{N}(0, 𝑰 _ {k})$ if and only if $Z _ {1}, \dots, Z _ {k}$ are mutually independent $\mathrm{N}(0, 1)$ random variables, yielding $𝔼[Z] = 0$ and $\mathop{\mathrm{var}}\nolimits[Z] = 𝑰 _ {k}$ (`hansen_2022_probabilitystatistics :: Theorem 5.10`).

**Note.** Section 5.3 Multivariate Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 84-90; manuscript p. 140.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
