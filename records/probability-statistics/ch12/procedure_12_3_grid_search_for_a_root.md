[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.3 grid search for a root)

**Depends on:** Definition (12.3 root)

**Statement.**
**Grid Search**. Grid search is a general-purpose but computationally inefficient method for finding a root.

Let $[a, b]$ be an interval which includes $x _ {0}$. (If an appropriate choice is unknown, try an increasing sequence such as $\left[-2^{i}, 2^{i}\right]$ until the function endpoints have opposite signs.) Call $[a, b]$ a **bracket** of $x _ {0}$.

For some integer $N$ set $x _ {i}=a+(b-a) i / N$ for $i=0, \ldots, N$. This produces $N+1$ evenly spaced points on $[a, b]$. The set of points is called a **grid**. Calculate $f\left(x _ {i}\right)$ at each point. Find the point $x _ {i}$ which minimizes $\left\vert f\left(x _ {i}\right)\right\vert$. This point is the numerical approximation to $x _ {0}$. Precision is $(b-a) / N$.

The primary advantage of grid search is that it is robust to functional form and precision can be accurately stated. The primary disadvantage is computational cost; it is considerably most costly than other methods.

**Note (addendum).** Mathematical completion: Opposite endpoint signs $f(a)f(b) \lt 0$ guarantee existence of a root $x _ {0} \in (a, b)$ only when $f$ is continuous on $[a, b]$ by Bolzano's Intermediate Value Theorem (Apostol (1974, Theorem 4.30)), and sign-change bracketing on $[-2^{i}, 2^{i}]$ cannot detect roots of even multiplicity where $f$ touches zero without changing sign (such as $f(x) = x^{2}$). Furthermore, while some grid point always lies within $\frac{b - a}{2N}$ of $x _ {0}$, the selected grid minimizer $\widehat{x} _ {N} \in \mathop{\mathrm{argmin}}\nolimits _ {0 \le i \le N}\vert f(x _ {i})\vert$ is guaranteed to satisfy the root-location bound $\vert\widehat{x} _ {N} - x _ {0}\vert \le (b - a)/N$ when $f$ is strictly monotonic on $[a, b]$ with $x _ {0} \in [a, b]$ (since $x _ {0} \in [x _ {k}, x _ {k+1}]$ then implies $\vert f(x _ {j})\vert \gt \min(\vert f(x _ {k})\vert, \vert f(x _ {k+1})\vert)$ for all $j \notin \lbrace k, k + 1\rbrace$, forcing $\widehat{x} _ {N} \in \lbrace x _ {k}, x _ {k+1}\rbrace$); without monotonicity (or an inverse-stability bound $\vert f(x)\vert \ge c\vert x - x _ {0}\vert$ with $c \gt 0$), a continuous function can dip closer to zero near a distant grid point than near $x _ {0}$, making $\vert\widehat{x} _ {N} - x _ {0}\vert$ exceed $(b - a)/N$.

**Note.** The interval containing the root is the bracket. This passage also defines the equally spaced grid. Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 160-164, 172-172; manuscript p. 252-253.

**Note (references).** (1) Apostol, Tom M. (1974): *Mathematical Analysis*, Second Edition, Addison-Wesley. · [ISBN 0-201-00288-4](https://openlibrary.org/books/OL5291289M)
