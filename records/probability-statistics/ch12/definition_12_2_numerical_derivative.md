[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Definition (12.2 numerical derivative)

**Depends on:** Definition (12.2 gradient)

**Statement.**
When explicit algebraic evalulation of derivatives are not available we turn to numerical methods. To understand how this is done it is useful to recall the definition.

$$
    g(x)=\lim _ {\epsilon \rightarrow 0} \frac{f(x+\epsilon)-f(x)}{\epsilon} .
$$

A **numerical derivative** exploits this formula. A small value of $\epsilon$ is selected. The function $f$ is evaluated at $x$ and at $x+\epsilon$. We then have the numerical approximation

$$
    g(x) \simeq \frac{f(x+\epsilon)-f(x)}{\epsilon} .
$$

This approximation will be good if $f(x)$ is smooth at $x$ and $\epsilon$ is suitably small. The approximation will fail if $f(x)$ is discontinuous at $x$ (in which case the derivative is not defined) or if $f(x)$ is discontinuous near $x$ and $\epsilon$ is too large. This calculation is also called a **discrete derivative**.

When $x$ is a vector, numerical derivatives are a vector. In the two dimensional case the gradient equals

$$
    g(x)=\binom{\lim _ {\epsilon \rightarrow 0} \frac{f\left(x _ {1}+\epsilon, x _ {2}\right)-f\left(x _ {1}, x _ {2}\right)}{\epsilon}}{\lim _ {\epsilon \rightarrow 0} \frac{f\left(x _ {1}, x _ {2}+\epsilon\right)-f\left(x _ {1}, x _ {2}\right)}{\epsilon}} .
$$

A numerical approximation is

$$
    g(x, \epsilon)=\binom{\frac{f\left(x _ {1}+\epsilon, x _ {2}\right)-f\left(x _ {1}, x _ {2}\right)}{\epsilon}}{\frac{f\left(x _ {1}, x _ {2}+\epsilon\right)-f\left(x _ {1}, x _ {2}\right)}{\epsilon}} .
$$

In general, numerical computation of an $m$-dimensional gradient requires $m+1$ function evalutions.

Standard packages have functions to implement numerical (discrete) differentiation. In MATLAB use `gradient`; in R use `Deriv`.

An important practical challenge is selection of the step size $\epsilon$. It may be tempting to set $\epsilon$ extremely small (e.g. near machine precision) but this can be unwise because numerical evaluation of $f(x)$ may not be sufficiently accurate. Implementations in standard packages select $\epsilon$ automatically based on scaling.

**Note (addendum).** Mathematical completion: Well-posedness requires ${\epsilon \ne 0}$ with $x \pm \epsilon e _ {j}$ in the open domain of $f$ for each coordinate unit vector $e _ {j}$ ($j = 1, \dots, m$). By `Theorem A.16`, if $f \in C^{2}$ near $x$, the forward-difference truncation error is $\epsilon^{-1}(f(x + \epsilon e _ {j}) - f(x)) - \frac{\partial f}{\partial x _ {j}}(x) = \frac{\epsilon}{2}\frac{\partial^{2}f}{\partial x _ {j}^{2}}(\xi _ {j}) = O(\epsilon)$, whereas the centered difference $(2\epsilon)^{-1}(f(x + \epsilon e _ {j}) - f(x - \epsilon e _ {j}))$ (costing ${2}m$ evaluations) cancels the quadratic term when $f \in C^{3}$ to give $\frac{\epsilon^{2}}{6}\frac{\partial^{3}f}{\partial x _ {j}^{3}}(\tilde{\xi} _ {j}) = O(\epsilon^{2})$ (Nocedal and Wright (2006, Section 8.1); cf. `hansen_2022_econometrics :: Definition (23.5 estimated linearized regressor)`). In floating-point arithmetic with unit roundoff $u$ ($u \approx 2.2 \times 10^{-16}$ in IEEE double precision), subtractive cancellation adds roundoff error $O(u\vert f(x)\vert/\vert\epsilon\vert)$, yielding total error $O(\vert\epsilon\vert + u/\vert\epsilon\vert)$ for forward differences (optimal $\vert\epsilon\vert \asymp u^{1/2} \approx 10^{-8}$) and $O(\epsilon^{2} + u/\vert\epsilon\vert)$ for centered differences (optimal $\vert\epsilon\vert \asymp u^{1/3} \approx 6 \times 10^{-6}$). By contrast, when numerically differentiating a *nonsmooth* stochastic sample moment function $\widehat{g} _ {n}(\widehat{\theta})$ to estimate the population Jacobian $G = \frac{\partial}{\partial\theta^{\prime}}g _ {0}(\theta _ {0})$, consistency requires a sample-size-dependent step $\varepsilon _ {n} \to 0$ with $\varepsilon _ {n}\sqrt{n} \to \infty$ (Newey and McFadden (1994, Theorem 7.4)).

**Note.** Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 97-127; manuscript p. 251-252.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
