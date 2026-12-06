[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.3 Newton root finding)

**Depends on:** Definition (12.3 root)

**Statement.**
**Newton's Method**. Newton's method (or rule) is appropriate for monotonic differentiable functions $f(x)$. It makes a sequence of linear approximations to $f(x)$ to produce an iterative sequence $x _ {i}, i=1,2, \ldots$ which converges to $x _ {0}$.

$$
    x _ {i+1}=x _ {i}-\frac{f\left(x _ {i}\right)}{f^{\prime}\left(x _ {i}\right)} .
$$

Newton's method repeats this rule until convergence is obtained. Convergence occurs when $\left\vert f\left(x _ {i+1}\right)\right\vert$ falls below a pre-determined threshold. The method requires a starting value $x _ {1}$ and either algebraic or numerical calculation of the derivative $f^{\prime}(x)$.

The advantage of Newton's method is that convergence can be obtained in a small number of iterations when the function $f(x)$ is approximately linear. It has several disadvantages: (1) If $f(x)$ is nonmonotonic the iterations may not converge. (2) The method can be sensitive to starting value. (3) It requires that $f(x)$ is differentiable, and may require numerical calculation of the derivative.

**Proof.**
Let $x _ {1}$ be an initial guess for $x _ {0}$. By a Taylor approximation of $f(x)$ about $x _ {1}$

$$
    f(x) \simeq f\left(x _ {1}\right)+f^{\prime}\left(x _ {1}\right)\left(x-x _ {1}\right) .
$$

Evaluated at $x=x _ {0}$ and using the knowledge that $f\left(x _ {0}\right)=0$ we find that

$$
    x _ {0} \simeq x _ {1}-\frac{f\left(x _ {1}\right)}{f^{\prime}\left(x _ {1}\right)} .
$$

This suggests using the right-hand-side as an updated guess for $x _ {0}$. Write this as

$$
    x _ {2}=x _ {1}-\frac{f\left(x _ {1}\right)}{f^{\prime}\left(x _ {1}\right)} .
$$

In other words, given an initial guess $x _ {1}$ we calculate an updated guess $x _ {2}$. Repeating this argument we obtain the sequence of approximations

$$
    f(x) \simeq f\left(x _ {i}\right)+f^{\prime}\left(x _ {i}\right)\left(x-x _ {i}\right)
$$

and iteration rule

$$
    x _ {i+1}=x _ {i}-\frac{f\left(x _ {i}\right)}{f^{\prime}\left(x _ {i}\right)} .
$$

**Note (addendum).** Mathematical completion: Each step requires $f^{\prime}(x _ {i}) \ne 0$, and monotonicity plus $C^{\infty}$ smoothness alone do not ensure global convergence: for $f(x) = \arctan(x)$, $f^{\prime}(x) = (1 + x^{2})^{-1} \gt 0$ everywhere with unique root $x _ {0} = 0$, yet $\vert x _ {i+1}\vert \gt \vert x _ {i}\vert \to \infty$ whenever $\vert x _ {1}\vert \gt x^{\ast} \approx 1.3917$ (where $2x^{\ast} = (1 + x^{\ast2})\arctan x^{\ast}$), while $f(x) = x^{3} - 1$ is strictly increasing on $ℝ$ with $f^{\prime}(0) = 0$. Rigorous convergence holds in two standard regimes: (1) *Local quadratic convergence* (Kantorovich (1948); Nocedal and Wright (2006, Theorem 11.1)): if $f \in C^{1}(U)$ near a simple root $x _ {0}$ ($f(x _ {0}) = 0$, $\mu _ {0} := \vert f^{\prime}(x _ {0})\vert \gt 0$) with $\vert f^{\prime}(x) - f^{\prime}(y)\vert \le L\vert x - y\vert$ on $B(x _ {0}, r _ {0}) \subseteq U$, then $0 = f(x _ {0}) = f(x _ {i}) + \int _ {0}^{1}f^{\prime}(x _ {i} + t(x _ {0} - x _ {i}))(x _ {0} - x _ {i})\thinspace dt$ gives $x _ {i+1} - x _ {0} = f^{\prime}(x _ {i})^{-1}\int _ {0}^{1}(f^{\prime}(x _ {i}) - f^{\prime}(x _ {i} + t(x _ {0} - x _ {i})))(x _ {i} - x _ {0})\thinspace dt$, hence $\vert x _ {i+1} - x _ {0}\vert \le \frac{L}{2\vert f^{\prime}(x _ {i})\vert}\vert x _ {i} - x _ {0}\vert^{2} \le \frac{L}{2(\mu _ {0} - L\vert x _ {i} - x _ {0}\vert)}\vert x _ {i} - x _ {0}\vert^{2}$ for $\vert x _ {i} - x _ {0}\vert \lt \min(r _ {0}, \frac{\mu _ {0}}{2L})$ (and $\lim _ {i \to \infty}\frac{\vert x _ {i+1} - x _ {0}\vert}{(x _ {i} - x _ {0})^{2}} = \frac{\vert f^{\prime\prime}(x _ {0})\vert}{2\vert f^{\prime}(x _ {0})\vert}$ when $f \in C^{2}$ by `Theorem A.16`); (2) *Global monotonic convergence (Fourier–Darboux)*: if $f \in C^{2}([a, b])$ has $f(x _ {0}) = 0$ ($x _ {0} \in [a, b]$), $f^{\prime} \ne 0$ and constant-sign $f^{\prime\prime} \ne 0$ on $[a, b]$, and $f(x _ {1})f^{\prime\prime}(x _ {1}) \gt 0$, then `Theorem A.16` keeps $x _ {i}$ strictly between $x _ {0}$ and $x _ {i-1}$ with $f(x _ {i})f^{\prime\prime}(x _ {i}) \gt 0$, so $x _ {i} \to x _ {0}$ monotonically. Also, $\vert f(x _ {i+1})\vert \le \tau$ bounds root error only via $\vert x _ {i+1} - x _ {0}\vert \approx \vert f(x _ {i+1})\vert/\vert f^{\prime}(x _ {0})\vert$.

**Note.** The argument linearizes the function at each iterate and sets the approximation to zero. Its last display is the update in the statement. Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 174-174, 202-208; proof lines 176-204; manuscript p. 253-254.

**Note (references).** (1) Kantorovich, Leonid V. (1948): “Functional analysis and applied mathematics,” *Uspekhi Matematicheskikh Nauk*, 3(6), 89-185. · No DOI, ISBN or JSTOR identifier found. (2) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
