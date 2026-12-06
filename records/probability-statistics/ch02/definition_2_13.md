[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.13

**Depends on:** Definition 2.7, Definition A.18

**Statement.**
**Definition 2.13** For any random variable $X$ with distribution $F(x)$ the **expectation** is

$$
    𝔼[X]=\int _ {-\infty}^{\infty} x d F(x)
$$

if the integral is convergent.

**Note (addendum).** Mathematical completion: Although Section 2.15 names $\int _ {-\infty}^{\infty}g(x)\thinspace dF(x)$ a *Riemann–Stieltjes* integral (Definition A.18), a classical Riemann–Stieltjes integral $\int _ {a}^{b}g(x)\thinspace dF(x)$ fails to exist whenever $g$ and $F$ share a discontinuity point (for example, if $X \equiv 0$ so $F(x) = \mathbb{1} _ {[0, \infty)}(x)$ jumps at ${0}$ and $g(x) = \mathbb{1} _ {[0, \infty)}(x)$, upper Riemann–Stieltjes sums equal ${1}$ while lower sums equal ${0}$). To unify discrete, continuous, singular, and mixed distributions across all Borel transformations $g(X)$ (including discontinuous indicators), $\int _ {-\infty}^{\infty}g(x)\thinspace dF(x)$ must be interpreted in probability theory and Mathlib (`MeasureTheory.integral` and `StieltjesFunction.measure`) as the *Lebesgue–Stieltjes* pushforward integral $\int _ {ℝ}g\thinspace d\mu _ {F} = \int _ {S}g(X(\omega))\thinspace dℙ(\omega)$ against the unique Borel probability measure $\mu _ {F} = ℙ _ {X}$ determined by $F$ (Theorem 2.2; Bass (2024, Proposition 21.3), Davidson (1994, Theorem 9.6), and `hansen_2022_econometrics :: Definition (2.2 expectation)`), with convergence meaning absolute integrability $\int _ {ℝ}\vert g\vert\thinspace d\mu _ {F} \lt \infty$ (which coincides with Riemann–Stieltjes whenever $g$ is continuous, reduces to $\sum _ {j}g(\tau _ {j})\pi _ {j}$ for discrete $X$, and reduces to $\int _ {-\infty}^{\infty}g(x)f(x)\thinspace dx$ when $\mu _ {F}$ has density $f$).

**Note.** Section 2.15 uses Riemann–Stieltjes integration to cover both discrete and continuous random variables. Section 2.15 Unifying Notation. Source passage: Ch_02/Ch_02.md, lines 676-682; manuscript p. 39.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
