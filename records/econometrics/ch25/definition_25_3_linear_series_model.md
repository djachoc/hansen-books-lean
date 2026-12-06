[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.3 linear series model)

**Depends on:** Definition (25.2 response probability), Definition (25.3 linear probability model)

**Statement.**
**Linear Series Model**: $P(x)=x _ {K}^{\prime} \beta _ {K}$ where $x _ {K}=x _ {K}(x)$ is a vector of transformations of $x$ and $\beta _ {K}$ is a coefficient vector. A series expansion has the ability to approximate any continuous function including the response probability $P(x)$. The advantage of a linear series model is that its linear form allows the application of linear econometric methods. It is not guaranteed, however, to be boundary-respecting.

**Note (addendum).** Mathematical completion: Uniform series approximation $\lim _ {K \to \infty}\sup _ {x \in 𝒳}\vert P(x) - x _ {K}(x)^{\prime}\beta _ {K}\vert = 0$ for arbitrary continuous $P \in C(𝒳)$ (by the Stone–Weierstrass theorem for polynomials, splines, or trigonometric bases whose span is dense in $(C(𝒳), \Vert\cdot\Vert _ {\infty}){}$) requires the regressor support $𝒳 \subset ℝ^{k}$ to be compact: on an unbounded support such as $𝒳 = ℝ^{k}$, any nonconstant polynomial $x _ {K}(x)^{\prime}\beta _ {K}$ satisfies $\sup _ {x \in ℝ^{k}}\vert x _ {K}(x)^{\prime}\beta _ {K}\vert = +\infty$, violating $[0, 1]$ and failing uniform approximation. Even on compact $𝒳$ when $\sup _ {x \in 𝒳}\vert P(x) - x _ {K}(x)^{\prime}\beta _ {K}\vert \lt \varepsilon$, if $P(x _ {0}) \in \lbrace0, 1\rbrace$ at some $x _ {0} \in 𝒳$ then $x _ {K}(x _ {0})^{\prime}\beta _ {K}$ can still fall outside $[0, 1]$ in $\text{finite-}K$ or finite-sample fits.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 90-90; manuscript p. 813.
