[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 steepest descent)

**Depends on:** Definition (12.2 gradient), Definition (12.4 line search), Procedure (12.4 backtracking)

**Statement.**
**Steepest Descent**. Also known as **gradient descent**, this method is appropriate for differentiable functions. The iteration sequence is

$$
    g _ {i}  =\frac{\partial}{\partial x} f\left(x _ {i}\right)
$$

$$
    \alpha _ {i}  =\underset{\alpha}{\mathop{\mathrm{argmin}}\nolimits} f\left(x _ {i}-\alpha g _ {i}\right)  \qquad (12.1)
$$

$$
    x _ {i+1}  =x _ {i}-\alpha _ {i} g _ {i} .
$$

The vector $g$ is called the **direction** and the scalar $\alpha$ is called the **step length**.

The minimization (12.1) can be replaced by the backtracking algorithm to produce an approximation which reduces (but only approximately minimizes) the criterion at each iteration.

The method requires a starting value $x _ {1}$ and an algorithm to calculate the first derivative.

The method can work well when the function $f(x)$ is convex or "well behaved" but can fail to converge in other cases. In some cases it can be useful as a starting method as it can swiftly move through the first iterations.

**Proof.**
A motivation for the method is that for some $\alpha\gt0, f\left(x _ {i}-\alpha g _ {i}\right)\lt f\left(x _ {i}\right)$. Thus each iteration reduces $f(x)$. Gradient descent can be intrepreted as making a local linear approximation to $f(x)$.

**Note (addendum).** Mathematical completion: In the proof, strict decrease $f(x _ {i} - \alpha g _ {i}) \lt f(x _ {i})$ for small ${\alpha \gt 0}$ requires $x _ {i} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $f$ Fréchet differentiable at $x _ {i}$ (Magnus and Neudecker (2019, Definition 5.2)), and $g _ {i} \ne 0$: then $f(x _ {i} - \alpha g _ {i}) - f(x _ {i}) = -\alpha\Vert g _ {i}\Vert _ {2}^{2} + o(\alpha) \lt 0$ for sufficiently small ${\alpha \gt 0}$ (and by Cauchy–Schwarz $-g _ {i}/\Vert g _ {i}\Vert _ {2}$ uniquely solves $\min _ {\Vert d\Vert _ {2}=1}g _ {i}^{\prime}d$, whereas at $g _ {i} = 0$ the algorithm is already stationary). In (12.1), $\alpha$ should be restricted to ${\alpha \ge 0}$ with $x _ {i} - \alpha g _ {i} \in \Theta$, and attainment of $\alpha _ {i}$ requires closedness and coercivity of $\lbrace x \in \Theta : f(x) \le f(x _ {1})\rbrace$; when backtracking replaces (12.1), $f^{\prime}(x _ {i})/f^{\prime\prime}(x _ {i})$ in `Procedure (12.4 backtracking)` is replaced by $g _ {i}$ with the Armijo condition $f(x _ {i} - \alpha _ {i}g _ {i}) \le f(x _ {i}) - c _ {1}\alpha _ {i}\Vert g _ {i}\Vert _ {2}^{2}$ ($c _ {1} \in (0, 1){}$). If $f \in C^{1}(ℝ^{m})$ is bounded below with $L$-Lipschitz gradient, exact or Wolfe line search guarantees $\lim _ {i \to \infty}\Vert g _ {i}\Vert _ {2} = 0$ by Zoutendijk's theorem (Nocedal and Wright (2006, Theorem 3.2)), and if $0 \lt \mu 𝑰 _ {m} \le 𝑯(x) \le L𝑰 _ {m}$ ($\kappa = L/\mu$, cf. Horn and Johnson (2012, Theorem 4.2.2)), exact line search satisfies the Kantorovich linear contraction $f(x _ {i+1}) - f(x _ {0}) \le (\frac{\kappa - 1}{\kappa + 1})^{2}(f(x _ {i}) - f(x _ {0}))$ (Nocedal and Wright (2006, Theorem 3.3)).

**Note.** The motivation follows the direction and step-length definitions. The text explains the decrease along the negative gradient. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 386-400, 402-404, 412-412; proof lines 401-401; manuscript p. 259-260.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
