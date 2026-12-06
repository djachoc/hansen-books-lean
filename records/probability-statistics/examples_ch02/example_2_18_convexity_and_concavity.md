[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.18 convexity and concavity)

**Depends on:** Definition 2.20

**Statement.**
Examples of convex functions are the exponential $g(x)=\exp (x)$ and quadratic $g(x)=x^{2}$. Examples of concave functions are the logarithm $g(x)=\log (x)$ and square root $g(x)=x^{1 / 2}$ for $x \geq 0$.

Concavity is illustrated in Figure 2.9. A concave function $f(x)$ is displayed, and a chord between the points $a$ and $b$ is drawn. The chord lies below the function. The point $c$ lies on the chord, and is less than the point $d$ which lies on the function.

*[Figure 2.9: image not reproduced; see manuscript p. 43.]*
Figure 2.9: Concavity

**Note (addendum).** Mathematical completion: For $g(x) = \log(x)$ the domain must be the strictly positive open half-line $x \gt 0$ (since ${\log 0}$ is undefined, whereas $x^{1/2}$ is defined and concave on $x \ge 0$). Strict convexity and concavity follow from the second-derivative criterion on open intervals: $(\exp x)'' = \exp x \gt 0$ and $(x^{2})'' = 2 \gt 0$ on $ℝ$, while $(\log x)'' = -x^{-2} \lt 0$ and $(x^{1/2})'' = -\frac{1}{4}x^{-3/2} \lt 0$ on $(0, \infty)$ (extending to $x = 0$ for $x^{1/2}$ by continuity).

**Note.** Section 2.18 Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 848-850, 881-882; manuscript p. 42-43.
