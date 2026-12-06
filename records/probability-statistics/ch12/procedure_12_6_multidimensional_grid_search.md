[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 multidimensional grid search)

**Depends on:** Definition (12.6 vector minimizer)

**Statement.**
**Grid Search**. Let [ $a, b$ ] be an $m$-dimensional bracket for $x _ {0}$ in the sense that $a \leq x _ {0} \leq b$. For some integer $G$ create a grid of values on each axis. Taking all combinations we obtain $G^{m}$ gridpoints $x _ {i}$. The function $f\left(x _ {i}\right)$ is evaluated at each gridpoint and the point selected which minimizes $f\left(x _ {i}\right)$. The computational cost of grid search increases exponentially with $m$. It has the advantage of providing a full characterization of the function $f(x)$. The disadvantages are high computation cost if $G$ is moderately large, and imprecision if the number of gridpoints $G$ is small.

**Note (addendum).** Mathematical completion: Here $a \le x _ {0} \le b$ denotes the componentwise hyperrectangle $\prod _ {j=1}^{m}[a _ {j}, b _ {j}] \subset ℝ^{m}$. Using $G \ge 2$ equally spaced points per coordinate gives step sizes $h _ {j} = (b _ {j} - a _ {j})/(G - 1)$, so every $x \in \prod _ {j=1}^{m}[a _ {j}, b _ {j}]$ lies within Euclidean distance $\frac{1}{2}(\sum _ {j=1}^{m}h _ {j}^{2})^{1/2}$ of a grid point. If $f$ is $L$-Lipschitz with respect to $\Vert\cdot\Vert _ {2}$ on the box and $x _ {0}$ lies in the box, the grid minimizer $\widehat{x} _ {G}$ satisfies $0 \le f(\widehat{x} _ {G}) - f(x _ {0}) \le \frac{L}{2}(\sum _ {j=1}^{m}h _ {j}^{2})^{1/2}$ (so achieving worst-case objective accuracy ${\varepsilon \gt 0}$ over $L$-Lipschitz functions requires $G^{m} = \Omega((\sqrt{m}/\varepsilon)^{m})$ evaluations — the curse of dimensionality), whereas bounding $\Vert\widehat{x} _ {G} - x _ {0}\Vert _ {2}$ additionally requires a quantitative quadratic growth or strong convexity bound $f(x) - f(x _ {0}) \ge \frac{\mu}{2}\Vert x - x _ {0}\Vert _ {2}^{2}$ (${\mu \gt 0}$).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 382-382; manuscript p. 259.
