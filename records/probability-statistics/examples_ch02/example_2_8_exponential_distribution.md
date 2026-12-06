[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.8 exponential distribution)

**Depends on:** Definition 2.8, Theorem 2.2

**Statement.**
**Example**: Exponential Distribution.

$$
    F(x)=\left\lbrace\begin{array}{cc}
    0 & x\lt0 \cr
    1-\exp (-x) & x \geq 0 .
    \end{array}\right.
$$

The function $F(x)$ is globally continuous, limits to zero as $x \rightarrow-\infty$ and limits to 1 as $x \rightarrow \infty$. Therefore it satisfies the properties of a CDF.

**Note (addendum).** Mathematical completion: Verifying Theorem 2.2 also requires checking part 1 of Theorem 2.2 (monotonicity): $F(x) = 0$ on $(-\infty, 0)$, $F(0) = 1 - e^{0} = 0$, and $F'(x) = \exp(-x) \gt 0$ on $(0, \infty)$, so $F$ is non-decreasing (as well as continuous, hence right-continuous) on all of $ℝ$ (`Definition (3.9 exponential distribution)`).

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 257-266; manuscript p. 29-30.
