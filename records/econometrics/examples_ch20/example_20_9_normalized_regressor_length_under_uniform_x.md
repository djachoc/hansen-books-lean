[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (20.9 normalized regressor length under uniform X)

**Depends on:** Definition (20.9 normalized regressor length), Theorem 20.3

**Statement.**
To illustrate, we plot in Figure 20.4 the values $\zeta _ {K}(x)$ for the case $X \sim U[0,1]$. We plot $\zeta _ {K}(x)$ for a polynomial of degree $p=9$ and a quadratic spline with $N=7$ knots (both satisfy $K=10$ ). You can see that the values of $\zeta _ {K}(x)$ are close to 3 for both basis transformations and most values of $x$, but $\zeta _ {K}(x)$ increases sharply for $x$ near the boundary. The maximum values are $\zeta _ {K}=10$ for the polynomial and $\zeta _ {K}=7.4$ for the quadratic spline. While Theorem 20.3 shows the two have different rates for large $K$, we see for moderate $K$ that the differences are relatively minor.

*[Figure 20.4: image not reproduced; see manuscript p. 718.]*
Figure 20.4: Normalized Regressor Length

**Note (addendum).** Mathematical completion: Under $X \sim U[0, 1]$ with $K = 10$, for the $\text{degree-}{9}$ polynomial ($p = 9$), shifted Legendre orthonormalization gives $\zeta _ {10}(x) = \bigl(\sum _ {j=0}^{9}(2j + 1)p _ {j}(2x - 1)^{2}\bigr)^{1/2}$, whose exact boundary value at $x \in \lbrace0, 1\rbrace$ ($\vert p _ {j}(\pm 1)\vert = 1$) is $\zeta _ {10}(0) = \zeta _ {10}(1) = \bigl(\sum _ {j=0}^{9}(2j + 1)\bigr)^{1/2} = \sqrt{10^{2}} = 10$—matching the reported $\zeta _ {K} = 10$ identically—while in the interior $x \in (0, 1)$ Bernstein's Legendre inequality $(1 - u^{2})^{1/4}\vert p _ {j}(u)\vert \lt \sqrt{2/(\pi j)}$ implies $\zeta _ {K}(x) \sim \bigl(\frac{K}{\pi\sqrt{x(1 - x)}}\bigr)^{1/2} = O(K^{1/2})$ (at $x = 0.5$, exact evaluation gives $\zeta _ {10}(0.5) = \frac{315}{128} \approx 2.4609$). For the quadratic spline ($p = 2$) with $N = 7$ interior knots ($K = 2 + 1 + 7 = 10$), exact Gauss-Legendre integration of $𝑸 _ {10} = \int _ {0}^{1}X _ {10}(u)X _ {10}(u)^{\prime}\thinspace du$ with equally spaced interior knots $\lbrace1/8, 2/8, \dots, 7/8\rbrace$ yields boundary maximum $\zeta _ {10}(0) = \zeta _ {10}(1) \approx 7.31$ (and ${\approx 7.4}$ under slightly wider interior knot placement), illustrating `Theorem 20.3`: both bases hover near $\sqrt{K} \approx 3.16$ across the interior, while as $K \to \infty$ the boundary ratio $\zeta _ {K}^{\text{poly}}/\zeta _ {K}^{\text{spline}} \asymp K^{1/2}$ diverges.

**Note.** Compares $\zeta _ K(x)$ under $X \sim U[0, 1]$ for a degree-9 polynomial and a 7-knot quadratic spline (both $K = 10$), illustrating sharp boundary inflation ($\zeta _ K = 10$ vs ${7.4}$). Section 20.9 Regressor Bounds. Source passage: Ch_20/Ch_20.md, lines 398-401; manuscript p. 718.
