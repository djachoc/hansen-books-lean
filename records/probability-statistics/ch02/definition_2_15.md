[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.15

**Depends on:** Definition 2.14, Definition 2.13

**Statement.**
**Definition 2.15** The **variance** of $X$ is $\sigma^{2}=\mathop{\mathrm{var}}\nolimits[X]=𝔼\left[(X-𝔼[X])^{2}\right]$.

**Note (addendum).** Mathematical completion: Writing $(X - 𝔼[X])^{2}$ requires $𝔼[X] \in ℝ$ to be finite ($𝔼\vert X\vert \lt \infty$); if $𝔼[X]$ is infinite or undefined, $𝔼[X^{2}] = \infty$ as well, and one conventionally sets $\mathop{\mathrm{var}}\nolimits[X] = +\infty$ (matching $\inf _ {c \in ℝ}𝔼[(X - c)^{2}] = +\infty$ in companion `hansen_2022_econometrics :: Result (2.11 best constant predictor)`, whereas Mathlib's real-valued `ProbabilityTheory.variance` returns the junk value ${0}$ outside $L^{2}$, alongside `ProbabilityTheory.evariance` in $[0, \infty]$). Moreover, $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ holds if and only if $𝔼[X^{2}] \lt \infty$ (`MeasureTheory.MemLp X 2 P`): if $𝔼[X^{2}] \lt \infty$, Theorem 2.11 gives $𝔼\vert X\vert \le (𝔼[X^{2}])^{1/2} \lt \infty$ and Theorem 2.14 gives $(X - 𝔼[X])^{2} \le 2X^{2} + 2(𝔼[X])^{2} \in L^{1}(ℙ)$; conversely, if $𝔼\vert X\vert \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$, then $X^{2} = ((X - 𝔼[X]) + 𝔼[X])^{2} \le 2(X - 𝔼[X])^{2} + 2(𝔼[X])^{2} \in L^{1}(ℙ)$.

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 694-694; manuscript p. 40.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
