[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.23

**Depends on:** Definition (2.26 positive and negative half-line integrals)

**Statement.**
**Definition 2.23** The **expectation** $𝔼[X]$ of a random variable $X$ is

$$
    𝔼[X]=\left\lbrace\begin{array}{cc}
    I _ {1}+I _ {2} & \text { if both } I _ {1}\lt\infty \text { and } I _ {2}\gt-\infty \cr
    \infty & \text { if } I _ {1}=\infty \text { and } I _ {2}\gt-\infty \cr
    -\infty & \text { if } I _ {1}\lt\infty \text { and } I _ {2}=-\infty \cr
    \text { undefined } & \text { if both } I _ {1}=\infty \text { and } I _ {2}=-\infty .
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: Definition 2.23 is the standard extended Lebesgue expectation $𝔼[X] = 𝔼[X^{+}] - 𝔼[X^{-}] \in [-\infty, \infty]$ whenever $\min(𝔼[X^{+}], 𝔼[X^{-}]) \lt \infty$ (compare companion `hansen_2022_econometrics :: Definition (2.2 expectation)`). For Lean 4 / Mathlib formalization, note a crucial convention difference: Mathlib's real-valued Bochner integral `MeasureTheory.integral` (`∫ ω, X ω ∂P : ℝ`) returns the junk value $0 \in ℝ$ whenever $𝔼\vert X\vert = \infty$ (`¬ MeasureTheory.Integrable X P`), rather than $\pm\infty$ or `undefined`; hence theorems asserting finite identities in Mathlib must explicitly assume `MeasureTheory.Integrable X P`, while extended $[0, \infty]$-valued calculations use `MeasureTheory.lintegral` (`∫⁻ ω, ENNReal.ofReal (X ω) ∂P` and `∫⁻ ω, ENNReal.ofReal (-X ω) ∂P`).

**Note.** Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1379-1388; manuscript p. 52.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
