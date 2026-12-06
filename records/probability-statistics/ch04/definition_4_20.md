[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.20

**Depends on:** Definition 4.16

**Statement.**
**Definition 4.20** The **expectation** of $X \in ℝ^{m}$ is the vector of expectations of its elements:

$$
    𝔼[X]=\left(\begin{array}{c}
    𝔼\left[X _ {1}\right] \cr
    𝔼\left[X _ {2}\right] \cr
    \vdots \cr
    𝔼\left[X _ {m}\right]
    \end{array}\right) .
$$

**Note (addendum).** Mathematical completion: The expectation vector $𝔼[X] \in ℝ^{m}$ (`MeasureTheory.integral` Bochner integral in `Mathlib`; Magnus and Neudecker (2019, Section 12.4)) exists as a finite real vector if and only if $𝔼\vert X _ {j}\vert \lt \infty$ for every $j \in \lbrace1, \ldots, m\rbrace$, which by `Theorem 4.23` is equivalent to $𝔼\Vert X\Vert \lt \infty$ ($X \in L^{1}(\Omega; ℝ^{m}){}$).

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1181-1190; manuscript p. 102.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
