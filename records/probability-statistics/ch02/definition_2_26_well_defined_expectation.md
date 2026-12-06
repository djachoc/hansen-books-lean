[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.26 well-defined expectation)

**Depends on:** Definition 2.23

**Statement.**
This definition allows for an expectation to be finite, infinite, or undefined. The expectation $𝔼[X]$ is finite if and only if

$$
    𝔼\vert X\vert=\int _ {-\infty}^{\infty}\vert x\vert d F(x)\lt\infty .
$$

In this case it is common to say that $𝔼[X]$ is **well-defined**.

**Note (addendum).** Mathematical completion: Proof of the stated equivalence: since $\vert X\vert = X^{+} + X^{-}$ with $X^{+}, X^{-} \ge 0$, we have $\max(I _ {1}, -I _ {2}) \le I _ {1} + (-I _ {2}) = 𝔼\vert X\vert \le 2\max(I _ {1}, -I _ {2})$; therefore both $I _ {1} \lt \infty$ and $I _ {2} \gt -\infty$ (the exact condition in Definition 2.23 for $𝔼[X] \in ℝ$ to be finite) hold if and only if $𝔼\vert X\vert \lt \infty$ (`MeasureTheory.Integrable X P` in Mathlib; compare `hansen_2022_econometrics :: Definition (2.2 expectation)`). Note on terminology: whereas Hansen uses 'well-defined' to mean finite integrability $𝔼\vert X\vert \lt \infty$, many measure-theory texts say $𝔼[X]$ 'exists' in $[-\infty, \infty]$ whenever $\min(I _ {1}, -I _ {2}) \lt \infty$ and reserve 'integrable' for $𝔼\vert X\vert \lt \infty$.

**Note.** Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1390-1396; manuscript p. 52.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
