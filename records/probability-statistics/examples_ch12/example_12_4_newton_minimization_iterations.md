[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.4 Newton minimization iterations)

**Depends on:** Procedure (12.4 scalar Newton minimization)

**Statement.**
To illustrate, consider the function $f(x)=-\log (x)+x / 2$ which has the minimizer $x _ {0}=2$. The function was evaluated on the interval [0.1, 4] and is displayed in Figure 12.2(a) with the solid line. The Newton iteration sequence is displayed by the marked points and arrows, using the starting value $x _ {1}=0.1$. The derivatives are $f^{\prime}(x)=-x^{-1}+1 / 2$ and $f^{\prime \prime}(x)=x^{-2}$. Thus the updating rule is

$$
    x _ {i+1}=2 x _ {i}-\frac{x _ {i}^{2}}{2} .
$$

This produces the iteration sequence $x _ {2}=0.195, x _ {3}=0.37, x _ {4}=0.67, x _ {5}=1.12, x _ {6}=1.61, x _ {7}=1.92$, and $x _ {8}=2.00$, which is the minimum, marked with the open circle. Since each iteration requires 3 function calls this requires $N=24$ function evaluations.

**Note (addendum).** Mathematical completion: On $(0, \infty)$, $f(x) = -\log(x) + x/2$ is globally strictly convex ($f^{\prime\prime}(x) = x^{-2} \gt 0$) with unique minimizer $x _ {0} = 2$, and the Newton update $x _ {i+1} = 2x _ {i} - x _ {i}^{2}/2$ obeys the exact quadratic error recursion $2 - x _ {i+1} = \frac{1}{2}(2 - x _ {i})^{2}$, equivalently $x _ {i} = 2(1 - (1 - x _ {1}/2)^{2^{i-1}})$ so long as $x _ {i} \gt 0$. This identity shows that undamped Newton converges to ${2}$ if and only if $x _ {1} \in (0, 4)$: even on the plotted interval $[0.1, 4]$, starting at the right endpoint $x _ {1} = 4$ gives $x _ {2} = 0 \notin (0, \infty)$ (where $\log x$ is undefined), and any $x _ {1} \gt 4$ jumps to $x _ {2} \lt 0$ outside the domain in one step. From $x _ {1} = 0.1$, ${7}$ update steps reach $x _ {8} = 2(1 - 0.95^{128}) \approx 1.9972$ (the stated ${24}$ calls count evaluating all three of $(f, f^{\prime}, f^{\prime\prime})$ at $x _ {1}, \dots, x _ {8}$, though the pure update formula itself uses only $f^{\prime}$ and $f^{\prime\prime}$).

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 281-287; manuscript p. 256.
