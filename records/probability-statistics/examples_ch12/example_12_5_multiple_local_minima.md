[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.5 multiple local minima)

**Depends on:** Procedure (12.4 scalar Newton minimization), Procedure (12.4 golden-section search)

**Statement.**
*[Figure 12.3: image not reproduced; see manuscript p. 258.]*

Figure 12.3: Multiple Local Minima

The problem of multiple local minima is illustrated by Figure 12.3. Displayed is a $\text{function}{ }^{2}$ $f(x)$ with a local minimum at $x _ {1}=-0.5$ and a global minimum at $x _ {0} \simeq 1$. The Newton and golden section methods can converge to either $x _ {1}$ or $x _ {0}$ depending on the starting value and other idiosyncratic choices. If the iteration sequence converges to $x _ {1}$ a user can mistakenly believe that the function has been minimized.

${ }^{2}$ The function is $f(x)=-\phi(x+1 / 2)-\phi(6 x-6)$.

**Note (addendum).** Mathematical completion: Using $\phi^{\prime}(z) = -z\phi(z)$ for the standard normal density $\phi(z) = (2\pi)^{-1/2}e^{-z^{2}/2}$ (`Definition (3.12 normal distribution)`), the derivative $f^{\prime}(x) = (x + 1/2)\phi(x + 1/2) + 36(x - 1)\phi(6x - 6)$ vanishes at exactly three points on $ℝ$: a strict local minimizer near $-0.5$ (analytically $x _ {1} \approx -0.5 + 1.39 \times 10^{-16}$, since $f^{\prime}(-0.5) = -54\phi(9) \approx -5.55 \times 10^{-17} \ne 0$, with $f(x _ {1}) \approx -0.39894$ and $f^{\prime\prime}(x _ {1}) \approx 0.39894 \gt 0$), an intervening strict local maximizer at $x _ {\max} \approx 0.57637$ ($f(x _ {\max}) \approx -0.23930$, $f^{\prime\prime}(x _ {\max}) \approx -3.1368 \lt 0$) that separates the basins of attraction, and the unique strict global minimizer at $x _ {0} \approx 0.98627$ ($f(x _ {0}) \approx -0.52979 \lt f(x _ {1})$, $f^{\prime\prime}(x _ {0}) \approx 14.0564 \gt 0$, with $\lim _ {\vert x\vert \to \infty}f(x) = 0$ confirming global optimality).

**Note.** The source gives the function in footnote 2. Section 3.12 uses φ for the standard normal density. Section 12.5 Failures of Minimization. Source passage: Ch_12/Ch_12.md, lines 360-362, 368-368, 823-823; manuscript p. 258.
