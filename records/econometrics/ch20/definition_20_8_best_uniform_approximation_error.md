[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.8 best uniform approximation error)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
Define the $\beta$ which minimizes the left-side of (20.7) as

$$
    \beta _ {K}^{\ast}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert, \qquad (20.8)
$$

define the approximation error

$$
    r _ {K}^{\ast}(x)=m(x)-X _ {K}(x)^{\prime} \beta _ {K}^{\ast}, \qquad (20.9)
$$

and define the minimized value of (20.7)

$$
    \delta _ {K}^{\ast} \stackrel{\text { def }}{=} \inf _ {\beta} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert=\sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta _ {K}^{\ast}\right\vert=\sup _ {x \in S}\left\vert r _ {K}^{\ast}(x)\right\vert . \qquad (20.10)
$$

**Referenced equations:**

$$
    \inf _ {\beta} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert \leq \epsilon . \qquad (20.7)
$$

**Note (addendum).** Mathematical completion: Assume $S$ is nonempty and compact and both $m$ and the components of $X _ {K}$ belong to the Banach space $(C(S), \Vert\cdot\Vert _ {\infty})$ where $\Vert g\Vert _ {\infty} := \sup _ {x \in S}\vert g(x)\vert$. Because the finite-dimensional linear subspace $𝒱 _ {K} := \lbrace X _ {K}(\cdot)^{\prime}\beta : \beta \in ℝ^{K}\rbrace \subset C(S)$ is closed and every closed ball in $𝒱 _ {K}$ is compact, the distance $\delta _ {K}^{\ast} = \inf _ {g \in 𝒱 _ {K}}\Vert m - g\Vert _ {\infty}$ is finite and actually attained at a minimax-optimal function $g _ {K}^{\ast} = X _ {K}^{\prime}\beta _ {K}^{\infty} \in 𝒱 _ {K}$ ($\delta _ {K}^{\ast} = \min _ {\beta \in ℝ^{K}}\sup _ {x \in S}\vert m(x) - X _ {K}(x)^{\prime}\beta\vert$, uniquely so whenever $𝒱 _ {K}$ satisfies the Haar Chebyshev-alternation condition on $[a, b]$ as polynomials and fixed-knot splines do; Lorentz (1986, Section 2.2)), and $\delta _ {K}^{\ast}$ is invariant under nonsingular basis transformations $Z _ {K} = 𝑨X _ {K}$. Whenever $𝒱 _ {K} \subset 𝒱 _ {K+1}$ is nested (as for polynomials, though not necessarily for redistributed uniform-knot splines unless knots are dyadically refined), $\delta _ {K+1}^{\ast} \le \delta _ {K}^{\ast}$ is non-increasing in $K$.

**Note.** Defines the best uniform approximation coefficient $\beta _ K^\ast$ in (20.8), the uniform approximation error function $r _ K^\ast(x)$ in (20.9), and the worst-case sup-norm approximation error $\delta _ K^\ast$ on $S$ in (20.10). Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 293-309; manuscript p. 715.

**Note (references).** (1) Lorentz, George G. (1986): *Approximation of Functions*, Second Edition, Chelsea. · [ISBN 0-8284-0322-8](https://openlibrary.org/books/OL2558418M/Approximation_of_functions)
