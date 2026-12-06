[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.11

**Depends on:** Definition 2.9

**Statement.**
**Definition 2.11** If $X$ is continuously distributed with density $f(x)$ its **expectation** is defined as

$$
    𝔼[X]=\int _ {-\infty}^{\infty} x f(x) d x
$$

when the integral is convergent.

**Note (addendum).** Mathematical completion: 'When the integral is convergent' means *Lebesgue integrability*—that is, absolute convergence $𝔼\vert X\vert = \int _ {-\infty}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$ (`MeasureTheory.Integrable` in Mathlib; Definition A.19, Definition 2.23, and companion `hansen_2022_econometrics :: Definition (2.2 expectation)`)—and *not* existence of the symmetric Cauchy principal value $\lim _ {T\to\infty}\int _ {-T}^{T}xf(x)\thinspace dx$ (for Cauchy in `Example (2.14 undefined Cauchy expectation)` and Davidson (1994, Example 9.5), the symmetric principal value is ${0}$ by oddness even though $\int _ {-\infty}^{\infty}\vert x\vert f(x)\thinspace dx = \infty$ and $𝔼[X]$ is undefined). More generally, for *any* nonnegative random variable $X \ge 0$ and $r \gt 0$, writing $X^{r} = \int _ {0}^{\infty}r t^{r-1}\mathbb{1} _ {\lbrace X \gt t\rbrace}\thinspace dt$ and applying Tonelli's theorem on $S \times (0, \infty)$ yields the Fubini tail-integral identity $𝔼[X^{r}] = \int _ {0}^{\infty}r t^{r-1}ℙ[X \gt t]\thinspace dt = \int _ {0}^{\infty}r t^{r-1}(1 - F(t))\thinspace dt \in [0, \infty]$ (Bass (2024, Proposition 21.4) and Davidson (1994, Theorem 9.14)); for signed $X$ with $𝔼\vert X\vert \lt \infty$, decomposing $X = X^{+} - X^{-}$ and noting $ℙ[X^{-} \gt u] = F((-u)-) = F(-u)$ Lebesgue-a.e. gives $𝔼[X] = \int _ {0}^{\infty}(1 - F(t))\thinspace dt - \int _ {-\infty}^{0}F(t)\thinspace dt$ (companion `hansen_2022_econometrics :: Result (Expectation Equality B.26)`).

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 569-575; manuscript p. 37.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
