[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Definition (12.2 gradient)

**Depends on:** none

**Statement.**
Some numerical optimization methods require calculation of derivatives of $f(x)$. The vector of first derivatives

$$
    g(x)=\frac{\partial}{\partial x} f(x)
$$

is called the **gradient**.

**Note (addendum).** Mathematical completion: For $f : U \to ℝ$ defined on an open neighborhood $U \subseteq ℝ^{m}$ ($m \ge 1$) of $x$, Hansen writes the gradient as the $m \times 1$ column vector $g(x) = (\frac{\partial f}{\partial x _ {1}}(x), \dots, \frac{\partial f}{\partial x _ {m}}(x))^{\prime}$ (matching `hansen_2022_econometrics :: Definition (A.20 vector derivative)` and `Definition (10.7 likelihood score)`, whereas Magnus and Neudecker (2019, Section 5.8) defines the Jacobian $\mathrm{D}f(x) = g(x)^{\prime}$ as a $1 \times m$ row vector). Mere existence of coordinate partial derivatives at $x$ does not suffice for continuity, the linear Taylor approximation $f(x + h) = f(x) + g(x)^{\prime}h + o(\Vert h\Vert _ {2})$, or the directional-derivative identity $\lim _ {\alpha \to 0}\alpha^{-1}(f(x + \alpha d) - f(x)) = g(x)^{\prime}d$ used in gradient-based optimization — for example, $f(x _ {1}, x _ {2}) = x _ {1}x _ {2}/(x _ {1}^{2} + x _ {2}^{2})$ for $x \ne 0$ with $f(0) = 0$ has $g(0) = 0$ yet is discontinuous at ${0}$. Those properties hold when $f$ is Fréchet differentiable at $x \in U$ (Magnus and Neudecker (2019, Definition 5.2) and Magnus and Neudecker (2019, Theorem 5.6)), which is guaranteed whenever $f \in C^{1}(U)$ (Magnus and Neudecker (2019, Theorem 5.7)).

**Note.** Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 25-31; manuscript p. 250.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
