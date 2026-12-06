[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Definition (12.2 Hessian)

**Depends on:** none

**Statement.**
The matrix of second derivatives

$$
    𝑯(x)=\frac{\partial^{2}}{\partial x \partial x^{\prime}} f(x)
$$

is called the **Hessian**.

**Note (addendum).** Mathematical completion: For $f : U \to ℝ$ on an open set $U \subseteq ℝ^{m}$, the Hessian is the $m \times m$ matrix with $(j, k)$ entry $[𝑯(x)] _ {jk} = \frac{\partial^{2}f}{\partial x _ {j}\partial x _ {k}}(x)$ (Magnus and Neudecker (2019, Definition 6.1); cf. `Definition (10.7 likelihood Hessian)` for minus the log-likelihood Hessian). Symmetry $𝑯(x)^{\prime} = 𝑯(x)$ (Magnus and Neudecker (2019, Theorem 6.4), invoked implicitly when taking real spectral decompositions in Section 12.6) and the Peano second-order Taylor expansion $f(x + h) = f(x) + g(x)^{\prime}h + \frac{1}{2}h^{\prime}𝑯(x)h + o(\Vert h\Vert _ {2}^{2})$ (Magnus and Neudecker (2019, Theorem 6.7)) hold when $f$ is twice Fréchet differentiable at $x \in U$ (Magnus and Neudecker (2019, Definition 6.2)) — in particular when $f \in C^{2}(U)$ by Schwarz's theorem (Magnus and Neudecker (2019, Theorem 6.3)) — whereas existence of all second partial derivatives without continuity need not imply symmetry (Peano's counterexample $f(x _ {1}, x _ {2}) = x _ {1}x _ {2}(x _ {1}^{2} - x _ {2}^{2})/(x _ {1}^{2} + x _ {2}^{2})$ for $x \ne 0$ and $f(0) = 0$ satisfies $\frac{\partial^{2}f}{\partial x _ {1}\partial x _ {2}}(0) = -1 \ne 1 = \frac{\partial^{2}f}{\partial x _ {2}\partial x _ {1}}(0){}$).

**Note.** Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 32-38; manuscript p. 250.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
