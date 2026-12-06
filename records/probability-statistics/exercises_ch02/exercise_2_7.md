[Probability and Statistics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.7

**Depends on:** Theorem 2.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.7** Let $X$ have density

$$
    f _ {X}(x)=\frac{1}{2^{r / 2} \Gamma\left(\frac{r}{2}\right)} x^{r / 2-1} \exp \left(-\frac{x}{2}\right)
$$

for $x \geq 0$. This is known as the **chi-square** distribution. Let $Y=1 / X$. Show that the density of $Y$ is

$$
    f _ {Y}(y)=\frac{1}{2^{r / 2} \Gamma\left(\frac{r}{2}\right)} y^{-r / 2-1} \exp \left(-\frac{1}{2 y}\right)
$$

for $y \geq 0$. This is known as the **inverse chi-square** distribution.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume degrees-of-freedom parameter $r \gt 0$ (omitted in the problem statement, required so $\Gamma(r/2) \in (0, \infty)$ by Definition A.20 and $f _ {X}$ integrates to ${1}$), and read both densities on the strictly positive open half-lines $x \gt 0$ and $y \gt 0$ (with $f _ {X}(x) = 0$ for $x \le 0$ and $f _ {Y}(y) = 0$ for $y \le 0$), since $x^{r/2 - 1}$ (when $0 \lt r \lt 2$), $Y = 1/X$, and $y^{-r/2 - 1}\exp(-1/(2y))$ are undefined at ${0}$ (which has probability ${0}$ under $f _ {X}$).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1444-1456; manuscript p. 53.
