[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Definition (12.3 root)

**Depends on:** none

**Statement.**
A **root** of a function $f(x)$ is a number $x _ {0}$ such that $f\left(x _ {0}\right)=0$. The method of moments estimator, for example, is the root of a set of nonlinear equations.

**Note (addendum).** Mathematical completion: Section 12.3 analyzes scalar equations $f : U \to ℝ$ on $U \subseteq ℝ$ where a root $x _ {0} \in U$ satisfies $f(x _ {0}) = 0 \in ℝ$, whereas the second sentence refers to a multivariate nonlinear system $f : \Theta \to ℝ^{m}$ on $\Theta \subseteq ℝ^{m}$ ($m \ge 1$) with $f(x _ {0}) = 0 \in ℝ^{m}$, as in just-identified method-of-moments estimation (`Procedure (11.7 parametric method of moments)` and `Definition (11.9 moment equation estimator)`) or likelihood score equations (`Result (10.7 score at an interior maximum)`). For $f \in C^{1}(U, ℝ^{m})$ on open $U \subseteq ℝ^{m}$, `Procedure (12.3 Newton root finding)` extends to multivariate Newton–Raphson $x _ {i+1} = x _ {i} - [\frac{\partial}{\partial x^{\prime}}f(x _ {i})]^{-1}f(x _ {i})$ whenever the $m \times m$ Jacobian $\frac{\partial}{\partial x^{\prime}}f(x _ {i})$ is nonsingular (Nocedal and Wright (2006, Theorem 11.1)).

**Note.** Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 156-156; manuscript p. 252.

**Note (references).** (1) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
