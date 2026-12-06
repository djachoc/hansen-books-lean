[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 trust-region size update)

**Depends on:** Procedure (12.6 trust-region minimization)

**Statement.**
We mentioned above that the trust region $\Delta$ constant can be modified across iterations. Here is a standard recommendation, where we now index $\Delta _ {i}$ by iteration.

1. After calculating the iteration $x _ {i+1}=x _ {i}-\left(𝑯 _ {i}+\alpha _ {i} 𝑫\right)^{-1} g _ {i}$, calculate the percentage improvement in the function relative to that predicted by the approximation (12.4). This is

$$
    \rho _ {i}=\frac{f\left(x _ {i}\right)-f\left(x _ {i+1}\right)}{-g _ {i}^{\prime}\left(x _ {i+1}-x _ {i}\right)-\frac{1}{2}\left(x _ {i+1}-x _ {i}\right)^{\prime} 𝑯 _ {i}\left(x _ {i+1}-x _ {i}\right)} .
$$

2. If $\rho _ {i} \geq 0.9$ then increase $\Delta _ {i}$, e.g. $\Delta _ {i+1}=2 \Delta _ {i}$.
3. If $0.1 \leq \rho _ {i} \geq 0.9$ then keep $\Delta _ {i}$ constant.
4. If $\rho _ {i}\lt0.1$ then decrease $\Delta _ {i}$, e.g. $\Delta _ {i+1}=\frac{1}{2} \Delta _ {i}$.

This modification increases $\Delta$ when the quadratic approximation is excellent and decreases $\Delta$ when the quadratic approximation is poor.

**Referenced equations:**

$$
    f(x) \simeq f\left(x _ {i}\right)+g _ {i}^{\prime}\left(x-x _ {i}\right)+\frac{1}{2}\left(x-x _ {i}\right)^{\prime} 𝑯 _ {i}\left(x-x _ {i}\right) . \qquad (12.4)
$$

**Note (printed slip).** Step 3 prints 0.1 ≤ ρᵢ ≥ 0.9 where the middle case between steps 2 and 4 requires 0.1 ≤ ρᵢ < 0.9.

**Note (addendum).** Mathematical completion: Two details are essential for well-posedness and global convergence: (1) *Positivity of predicted reduction*: when the candidate step $p _ {i} = x _ {\mathrm{trial}} - x _ {i}$ globally solves the trust-region subproblem (`Procedure (12.6 trust-region minimization)`, so $(𝑯 _ {i} + \alpha _ {i}𝑫)p _ {i} = -g _ {i}$ with $\alpha _ {i} \ge 0$ and $𝑯 _ {i} + \alpha _ {i}𝑫 \ge 0$) at a non-stationary iterate ($p _ {i} \ne 0$), substituting $-g _ {i} = (𝑯 _ {i} + \alpha _ {i}𝑫)p _ {i}$ into the denominator of $\rho _ {i}$ gives $\mathop{\mathrm{pred}}\nolimits _ {i} := -g _ {i}^{\prime}p _ {i} - \frac{1}{2}p _ {i}^{\prime}𝑯 _ {i}p _ {i} = \frac{1}{2}p _ {i}^{\prime}(𝑯 _ {i} + \alpha _ {i}𝑫)p _ {i} + \frac{1}{2}\alpha _ {i}p _ {i}^{\prime}𝑫p _ {i} \gt 0$ (strictly positive both when $\alpha _ {i} \gt 0$, since $p _ {i}^{\prime}𝑫p _ {i} = \Delta _ {i} \gt 0$, and when $\alpha _ {i} = 0$ with $𝑯 _ {i} \gt 0$ and $g _ {i} \ne 0$); (2) *Step rejection on poor or negative improvement*: the text writes $x _ {i+1}$ unconditionally before checking $\rho _ {i}$, but whenever $\rho _ {i} \le \eta$ ($\eta \in [0, 0.1]$, in particular whenever $\rho _ {i} \le 0$ so $f(x _ {\mathrm{trial}}) \ge f(x _ {i}){}$), the trial step must be *rejected* by setting $x _ {i+1} = x _ {i}$ while shrinking $\Delta _ {i+1} = \frac{1}{2}\Delta _ {i}$ (Nocedal and Wright (2006, Section 4.1) and Nocedal and Wright (2006, Theorem 4.5); note also that in (12.5) $\Delta _ {i}$ is the squared $𝑫$-norm radius, so scaling $\Delta _ {i}$ by ${2}$ or ${1}/2$ scales the linear radius by $\sqrt{2}$ or $1/\sqrt{2}$).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 575-587; manuscript p. 264.

**Note (references).** (1) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
