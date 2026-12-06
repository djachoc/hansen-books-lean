[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.2 expectation)

**Depends on:** Definition (2.2 probability distribution), Definition (2.2 probability density function)

**Statement.**
The **mean** or **expectation** of a random variable $Y$ with discrete support is

$$
    \mu=𝔼[Y]=\sum _ {j=1}^{\infty} \tau _ {j} ℙ\left[Y=\tau _ {j}\right] .
$$

For a continuous random variable with density $f(y)$ the expectation is

$$
    \mu=𝔼[Y]=\int _ {-\infty}^{\infty} y f(y) d y.
$$

Here we have used the common and convenient convention of using the single character $Y$ to denote a random variable, rather than the more cumbersome label *wage*. An alternative notation which includes both discrete and continuous random variables as special cases is to write the integral as $\int _ {-\infty}^{\infty} y d F(y)$.

**Note (addendum).** Mathematical completion: Well-posedness of $\mu = 𝔼[Y] \in ℝ$ (`MeasureTheory.integral` under `MeasureTheory.Integrable` in `Mathlib`; `hansen_2022_probabilitystatistics :: Definition 2.12`) requires finite first absolute moment $𝔼\vert Y\vert \lt \infty$: in the discrete case, $\sum _ {j=1}^{\infty} \vert\tau _ {j}\vert ℙ[Y = \tau _ {j}] \lt \infty$ ensures unconditional convergence independent of index ordering, and in the density case, $\int _ {-\infty}^{\infty} \vert y\vert f(y)\thinspace dy \lt \infty$ ensures both $\int _ {0}^{\infty} yf(y)\thinspace dy \lt \infty$ and $\int _ {-\infty}^{0} \vert y\vert f(y)\thinspace dy \lt \infty$ (without absolute integrability, $Y \sim \mathrm{Cauchy}(0, 1)$ with $f(y) = [\pi(1 + y^{2})]^{-1}$ has symmetric principal value $\lim _ {M \to \infty}\int _ {-M}^{M} yf(y)\thinspace dy = 0$ yet $𝔼\vert Y\vert = \infty$, so $𝔼[Y]$ does not exist). The unifying expression $\int _ {-\infty}^{\infty} y\thinspace dF(y) = \int _ {ℝ} y\thinspace dℙ _ {Y}(y) = \int _ {\Omega} Y\thinspace dℙ$ is the Lebesgue–Stieltjes integral, which simultaneously encompasses discrete, absolutely continuous, mixed (e.g., top-coded wages), and singular distributions.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 46-58; manuscript p. 13.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
