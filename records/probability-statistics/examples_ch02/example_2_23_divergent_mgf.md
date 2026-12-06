[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.23 divergent MGF)

**Depends on:** Definition 2.21, Definition 2.12

**Statement.**
**Example**: $f(x)=x^{-2}$ for $x\gt1$. The MGF is

$$
    M(t)=\int _ {1}^{\infty} \exp (t x) x^{-2} d x=\infty
$$

for $t\gt0$. This non-convergence means that in this example the MGF cannot be succesfully used for calculations.

**Note (addendum).** Mathematical completion: Implicitly $f(x) = 0$ for $x \le 1$. To prove $M(t) = \infty$ for every $t \gt 0$, note from the Maclaurin series $e^{tx} = \sum _ {k=0}^{\infty}\frac{(tx)^{k}}{k!} \ge \frac{t^{2}x^{2}}{2}$ for $x \gt 0$ (Definition A.10) that $e^{tx}x^{-2} \ge t^{2}/2 \gt 0$ on $[1, \infty)$, whence $\int _ {1}^{\infty}e^{tx}x^{-2}\thinspace dx \ge \int _ {1}^{\infty}\frac{t^{2}}{2}\thinspace dx = \infty$. By contrast, for all $t \le 0$ and $x \gt 1$, $0 \lt e^{tx} \le 1$ implies $M(t) \le \int _ {1}^{\infty}x^{-2}\thinspace dx = 1 \lt \infty$, so the effective domain is $𝒟 _ {M} = (-\infty, 0]$; because ${0}$ is a boundary point rather than an interior point of $𝒟 _ {M}$, Theorem 2.17 does not apply.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1163-1169; manuscript p. 48-49.
