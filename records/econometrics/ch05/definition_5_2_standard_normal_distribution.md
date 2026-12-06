[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.2 standard normal distribution)

**Depends on:** none

**Statement.**
We say that a random variable $Z$ has the **standard normal distribution**, or **Gaussian**, written $Z \sim \mathrm{N}(0,1)$, if it has the density

$$
    \phi(x)=\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x^{2}}{2}\right), \quad-\infty\lt x\lt\infty .
$$

The standard normal density is typically written with the symbol $\phi(x)$ and the corresponding distribution function by $\Phi(x)$.

**Note (addendum).** Mathematical completion: Well-posedness of $\phi$ as a probability density with respect to Lebesgue measure on $(ℝ, ℬ(ℝ))$ requires Borel measurability, nonnegativity, and unit total mass: here $\phi \in C^{\infty}(ℝ)$ satisfies $0 \lt \phi(x) \le (2\pi)^{-1/2}$ for all $x \in ℝ$ and $\int _ {-\infty}^{\infty} \phi(x)\thinspace dx = 1$ (`hansen_2022_probabilitystatistics :: Theorem 5.1`). Consequently, $\Phi(x) = \int _ {-\infty}^{x} \phi(u)\thinspace du$ is a strictly increasing $C^{\infty}$ diffeomorphism $ℝ \to (0, 1)$ with $\Phi'(x) = \phi(x) \gt 0$, $\lim _ {x \to -\infty} \Phi(x) = 0$, $\lim _ {x \to +\infty} \Phi(x) = 1$, and uniquely defined smooth quantile inverse $\Phi^{-1} : (0, 1) \to ℝ$.

**Note.** Section 5.2 The Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 15-21; manuscript p. 138.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
