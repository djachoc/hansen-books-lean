[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.4 scalar Newton minimization)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Newton's Method**. Newton's rule is appropriate for smooth (second order differentiable) convex functions with a single local minimum. It makes a sequence of quadratic approximations to $f(x)$ to produce an iterative sequence $x _ {i}, i=1,2,\ldots$ which converges to $x _ {0}$.

$$
    x _ {i+1}=x _ {i}-\frac{f^{\prime}\left(x _ {i}\right)}{f^{\prime \prime}\left(x _ {i}\right)} .
$$

Newton's method iterates this rule until convergence. Convergence occurs when $\left\vert f^{\prime}\left(x _ {i+1}\right)\right\vert,\left\vert x _ {i+1}-x _ {i}\right\vert$ and/or $\left\vert f\left(x _ {i+1}\right)-f\left(x _ {i}\right)\right\vert$ falls below a pre-determined threshold. The method requires a starting value $x _ {1}$ and algorithms to calculate the first and second derivatives.

If $f(x)$ is locally concave (if $f^{\prime \prime}(x)\lt0$ ) a Newton iteration will effectively try to maximize $f(x)$ rather than minimize $f(x)$, and thus send the iterations in the wrong direction. A simple and useful modification is to constrain the estimated second derivative. One such modification is the iteration rule

$$
    x _ {i+1}=x _ {i}-\frac{f^{\prime}\left(x _ {i}\right)}{\left\vert f^{\prime \prime}\left(x _ {i}\right)\right\vert} .
$$

The primary advantage of Newton's method is that when the function $f(x)$ is close to quadratic it will converge in a small number of iterations. It can be a good choice when $f(x)$ is globally convex and $f^{\prime \prime}(x)$ is available algebraically. It's disadvantages are: (1) it relies on first and second derivatives - which may require numerical evaluation; (2) it is sensitive to departures from convexity; (3) it is sensitive to departures from a quadratic; (4) it is sensitive to the starting value.

**Proof.**
Let $x _ {1}$ be an initial guess. By a Taylor approximation of $f(x)$ about $x _ {1}$

$$
    f(x) \simeq f\left(x _ {1}\right)+f^{\prime}\left(x _ {1}\right)\left(x-x _ {1}\right)+\frac{1}{2} f^{\prime \prime}\left(x _ {1}\right)\left(x-x _ {1}\right)^{2} .
$$

The right side is a quadratic function of $x$. It is minimized at

$$
    x=x _ {1}-\frac{f^{\prime}\left(x _ {1}\right)}{f^{\prime \prime}\left(x _ {1}\right)} .
$$

This suggests the sequence of approximations

$$
    f(x) \simeq f\left(x _ {i}\right)+f^{\prime}\left(x _ {i}\right)\left(x-x _ {i}\right)+\frac{1}{2} f^{\prime \prime}\left(x _ {i}\right)\left(x-x _ {i}\right)^{2}
$$

and iteration rule

$$
    x _ {i+1}=x _ {i}-\frac{f^{\prime}\left(x _ {i}\right)}{f^{\prime \prime}\left(x _ {i}\right)} .
$$

**Note (addendum).** Mathematical completion: In the proof, the quadratic Taylor model $q _ {i}(x) = f(x _ {i}) + f^{\prime}(x _ {i})(x - x _ {i}) + \frac{1}{2}f^{\prime\prime}(x _ {i})(x - x _ {i})^{2}$ has a unique global minimizer at $x _ {i} - f^{\prime}(x _ {i})/f^{\prime\prime}(x _ {i})$ if and only if $f^{\prime\prime}(x _ {i}) \gt 0$ (if $f^{\prime\prime}(x _ {i}) = 0$ the update is undefined, and if $f^{\prime\prime}(x _ {i}) \lt 0$ that stationary point *maximizes* $q _ {i}$). Moreover, global strict convexity ($f^{\prime\prime}(x) \gt 0$ everywhere) with a unique minimum does not ensure global convergence of undamped Newton: for $f(x) = \sqrt{1 + x^{2}} \in C^{\infty}(ℝ)$, $f^{\prime\prime}(x) = (1 + x^{2})^{-3/2} \gt 0$ everywhere with unique minimizer $x _ {0} = 0$, yet $x _ {i+1} = x _ {i} - f^{\prime}(x _ {i})/f^{\prime\prime}(x _ {i}) = -x _ {i}^{3}$, which diverges for $\vert x _ {1}\vert \gt 1$ and cycles between ${\pm 1}$ for $\vert x _ {1}\vert = 1$. Locally, if $f \in C^{2}(U)$ near $x _ {0}$ with $f^{\prime}(x _ {0}) = 0$, $\mu _ {0} := f^{\prime\prime}(x _ {0}) \gt 0$, and $\vert f^{\prime\prime}(x) - f^{\prime\prime}(y)\vert \le L\vert x - y\vert$ on $B(x _ {0}, r _ {0}) \subseteq U$, expanding $0 = f^{\prime}(x _ {0}) = f^{\prime}(x _ {i}) + \int _ {0}^{1}f^{\prime\prime}(x _ {0} + t(x _ {i} - x _ {0}))(x _ {0} - x _ {i})\thinspace dt$ yields $\vert x _ {i+1} - x _ {0}\vert \le \frac{L}{2f^{\prime\prime}(x _ {i})}\vert x _ {i} - x _ {0}\vert^{2} \le \frac{L}{2(\mu _ {0} - L\vert x _ {i} - x _ {0}\vert)}\vert x _ {i} - x _ {0}\vert^{2}$ for $\vert x _ {i} - x _ {0}\vert \lt \min(r _ {0}, \frac{\mu _ {0}}{2L})$, giving quadratic convergence with asymptotic constant $\frac{L}{2f^{\prime\prime}(x _ {0})}$ (Kantorovich (1948); Nocedal and Wright (2006, Theorem 3.5); at a flat minimum like $f(x) = x^{4}$ this degrades to linear convergence $x _ {i+1} = \frac{2}{3}x _ {i}$). Finally, the modified rule $x _ {i+1} = x _ {i} - f^{\prime}(x _ {i})/\vert f^{\prime\prime}(x _ {i})\vert$ still requires flooring $\max(\vert f^{\prime\prime}(x _ {i})\vert, \delta) \gt 0$ and step-size damping (`Procedure (12.4 backtracking)`).

**Note.** The text minimizes the quadratic Taylor approximation. The derivation ends with the scalar update in the statement. Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 245-245, 267-279; proof lines 247-269; manuscript p. 255-256.

**Note (references).** (1) Kantorovich, Leonid V. (1948): “Functional analysis and applied mathematics,” *Uspekhi Matematicheskikh Nauk*, 3(6), 89-185. · No DOI, ISBN or JSTOR identifier found. (2) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
