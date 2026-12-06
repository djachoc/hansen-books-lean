[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.12

**Depends on:** Definition 2.9, Definition 2.11

**Statement.**
**Definition 2.12** If $X$ has density $f(x)$ then the expected value of $g(X)$ is

$$
    𝔼[g(X)]=\int _ {-\infty}^{\infty} g(x) f(x) d x.
$$

**Note (addendum).** Mathematical completion: Requires $g : ℝ \to ℝ$ to be Borel measurable and *absolutely integrable* against $f$, $𝔼\vert g(X)\vert = \int _ {-\infty}^{\infty}\vert g(x)\vert f(x)\thinspace dx \lt \infty$ (omitted in the printed statement; symmetric principal-value cancellation $\lim _ {T\to\infty}\int _ {-T}^{T}g(x)f(x)\thinspace dx$ when $𝔼\vert g(X)\vert = \infty$ does not define $𝔼[g(X)]$, as in Davidson (1994, Example 9.5)). Moreover, since $Y = g(X)$ may be discrete, continuous, or mixed even when $X$ has a density (e.g., $g(x) = \min(x, c)$ in Section 2.22), Definition 2.12 is the continuous Law of the Unconscious Statistician (`MeasureTheory.integral_map` in Mathlib; Bass (2024, Proposition 21.3), Davidson (1994, Theorem 9.6), and companion `hansen_2022_econometrics :: Definition (2.2 expectation)`), whose consistency with the intrinsic expectation of $Y = g(X)$ (Definition 2.23) follows by the standard measure-theoretic machine: for $g = \mathbb{1} _ {B}$ ($B \in ℬ(ℝ){}$), $𝔼[\mathbb{1} _ {B}(X)] = ℙ[X \in B] = \int _ {ℝ}\mathbb{1} _ {B}(x)f(x)\thinspace dx$; linearity (Bass (2024, Theorem 7.4)) extends this to nonnegative simple functions, the monotone convergence theorem (Theorem A.25; Bass (2024, Theorem 7.1)) extends it to all Borel $g \ge 0$, and decomposing $g = g^{+} - g^{-}$ yields the general integrable case.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 603-607; manuscript p. 38.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
