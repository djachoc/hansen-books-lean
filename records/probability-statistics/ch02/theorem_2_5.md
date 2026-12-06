[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.5

**Depends on:** Definition 2.11, Definition 2.12, Theorem 2.3

**Regime.** Continuously distributed X and constants a and b. The expectation integral converges as in Definition 2.11.

**Delivers.** Linearity of expectation for an affine transformation.

**Statement.**
**Theorem 2.5 Linearity of Expectation**. For any constants $a$ and $b$,

$$
    𝔼[a+b X]=a+b 𝔼[X] .
$$

**Proof.**
Suppose $X$ is continuously distributed. Then

$$
    \begin{aligned}
    𝔼[a+b X] & =\int _ {-\infty}^{\infty}(a+b x) f(x) d x \cr
    & =a \int _ {-\infty}^{\infty} f(x) d x+b \int _ {-\infty}^{\infty} x f(x) d x \cr
    & =a+b 𝔼[X]
    \end{aligned}
$$

since $\int _ {-\infty}^{\infty} f(x) d x=1$ and $\int _ {-\infty}^{\infty} x f(x) d x=𝔼[X]$.

**Note (addendum).** Mathematical completion: Assumes $X$ has finite expectation $𝔼\vert X\vert = \int _ {-\infty}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$ (except in the trivial case $b = 0$, where $𝔼[a + 0\cdot X] = a$ directly). Under $𝔼\vert X\vert \lt \infty$, $\vert a + bx\vert f(x) \le \vert a\vert f(x) + \vert b\vert\thinspace\vert x\vert f(x) \in L^{1}(ℝ)$, ensuring $a + b X$ is integrable and justifying splitting the Lebesgue integral into two convergent integrals (Theorem A.17; Bass (2024, Theorem 7.4)). The same linearity identity holds for *every* integrable random variable $X$ ($𝔼\vert X\vert \lt \infty$, discrete, absolutely continuous, singular, or mixed) via linearity of the Bochner/Lebesgue integral (`MeasureTheory.integral_add` and `MeasureTheory.integral_smul` in Mathlib; Bass (2024, Theorem 7.4) and Bass (2024, Proposition 7.5)).

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 615-619; proof lines 621-631; manuscript p. 38.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L26-L33)
