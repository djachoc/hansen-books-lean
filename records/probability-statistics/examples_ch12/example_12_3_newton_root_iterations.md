[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.3 Newton root iterations)

**Depends on:** Procedure (12.3 Newton root finding)

**Statement.**
To illustrate consider the function $f(x)=x^{-1 / 2} \exp (x)-2^{-1 / 2} \exp (2)$ which has root $x _ {0}=2$. Figure 12.1(a) displays the function on the interval [1, 4] with the solid line. A Newton sequence is displayed by the marked points and arrows. The starting point is $x _ {1}=4$ and is marked as "1". The arrow from 1 shows the calculated derivative vector. The projected root is $x _ {2}=3.1$ and is marked as "2". The arrow from 2 shows the derivative vector. The projected root is $x _ {3}=2.4$ and is marked as "3". This continues to $x _ {4}=2.06$ and $x _ {5}=2.00$. The root is marked with the open circle In this example the algorithm converges in 5 iterations, which requires 10 function evaluations (5 function and 5 derivative calls).

**Note (addendum).** Mathematical completion: On its natural domain $(0, \infty)$, $f(x) = x^{-1/2}e^{x} - 2^{-1/2}e^{2}$ has $f^{\prime}(x) = x^{-1/2}e^{x}(1 - \frac{1}{2x})$ and $f^{\prime\prime}(x) = x^{-1/2}e^{x}((1 - \frac{1}{2x})^{2} + \frac{1}{2x^{2}}) \gt 0$, so $f$ is strictly convex on $(0, \infty)$ rather than globally monotonic (it decreases strictly on $(0, 1/2]$ and has a second root at $x \approx 0.03965$). Restricted to $[1, 4]$, however, $f^{\prime}(x) \gt 0$, $f^{\prime\prime}(x) \gt 0$, and $f(4)f^{\prime\prime}(4) \gt 0$, so the Fourier–Darboux condition (`Procedure (12.3 Newton root finding)`) guarantees strictly decreasing quadratic convergence $x _ {1} = 4 \gt x _ {2} \approx 3.0759 \gt x _ {3} \approx 2.3867 \gt x _ {4} \approx 2.0604 \gt x _ {5} \approx 2.0016 \gt x _ {6} \approx 2.000001 \downarrow 2$ (note that reaching $x _ {5}$ from $x _ {1}$ is ${4}$ Newton update steps using ${4}$ derivative calls and ${5}$ function calls if $f(x _ {5})$ is checked, whereas ${5}$ update steps reach $x _ {6}$).

**Note.** Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 210-210; manuscript p. 254.
