[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.8 uniform distribution)

**Depends on:** Definition 2.8, Theorem 2.2

**Statement.**
**Example**: Uniform Distribution

$$
    F(x)=\left\lbrace\begin{array}{cc}
    0 & x\lt0 \cr
    x & 0 \leq x \leq 1 \cr
    1 & x\gt1 .
    \end{array}\right.
$$

The function $F(x)$ is globally continuous, limits to zero as $x \rightarrow-\infty$ and limits to 1 as $x \rightarrow \infty$. Therefore it satisfies the properties of a CDF.

**Note (addendum).** Mathematical completion: Verifying Theorem 2.2 also requires checking part 1 of Theorem 2.2 (monotonicity): $F$ is constant (${0}$) on $(-\infty, 0)$, strictly increasing ($x$) on $[0, 1]$, and constant (${1}$) on $(1, \infty)$ with matching boundary values $F(0) = 0$ and $F(1) = 1$, so $F$ is non-decreasing on all of $ℝ$ (`Definition (3.8 uniform distribution)`).

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 245-255; manuscript p. 29.
