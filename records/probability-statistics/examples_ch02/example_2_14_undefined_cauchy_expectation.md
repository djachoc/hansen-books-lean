[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.14 undefined Cauchy expectation)

**Depends on:** Definition 2.11

**Statement.**
**Example**: $f(x)=\frac{1}{\pi\left(1+x^{2}\right)}$ for $x \in ℝ$. The expected value is

$$
    \begin{aligned}
    𝔼[X] & =\int _ {-\infty}^{\infty} x f(x) d x \cr
    & =\int _ {0}^{\infty} \frac{x}{\pi\left(1+x^{2}\right)} d x+\int _ {-\infty}^{0} \frac{x}{\pi\left(1+x^{2}\right)} d x \cr
    & =\left.\frac{\log \left(1+x^{2}\right)}{2 \pi}\right\vert _ {0} ^{\infty}-\left.\frac{\log \left(1+x^{2}\right)}{2 \pi}\right\vert _ {0} ^{\infty} \cr
    & =\log (\infty)-\log (\infty)
    \end{aligned}
$$

which is undefined. This is called the Cauchy distribution.

**Note (addendum).** Mathematical completion: Note first that $f(x) = \frac{1}{\pi(1 + x^{2})}$ is a valid PDF by Theorem 2.3 (`Definition (3.13 Cauchy distribution)` and Davidson (1994, Example 8.11)) since $f(x) \gt 0$ and $\int _ {-\infty}^{\infty}\frac{dx}{\pi(1 + x^{2})} = \frac{1}{\pi}[\arctan x] _ {-\infty}^{\infty} = \frac{1}{\pi}(\frac{\pi}{2} - (-\frac{\pi}{2})) = 1$. Although the symmetric Cauchy principal value $\lim _ {T\to\infty}\int _ {-T}^{T}\frac{x}{\pi(1+x^{2})}\thinspace dx = 0$ exists because the integrand is odd, Lebesgue and improper Riemann integrability (Definition 2.11, Definition 2.23, Davidson (1994, Example 9.5), and `hansen_2022_econometrics :: Definition (2.2 expectation)`) require the positive and negative tails to converge *independently* ($I _ {1} = \int _ {0}^{\infty}\frac{x}{\pi(1+x^{2})}\thinspace dx \lt \infty$ and $-I _ {2} = \int _ {-\infty}^{0}\frac{\vert x\vert}{\pi(1+x^{2})}\thinspace dx \lt \infty$), which fails here since $𝔼\vert X\vert = \infty$ (and indeed the sample mean of i.i.d. standard Cauchy draws remains standard Cauchy rather than concentrating at ${0}$).

**Note.** Section 2.14 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 659-670; manuscript p. 39.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
