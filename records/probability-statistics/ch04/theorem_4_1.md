[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.1

**Depends on:** Definition 4.10, Definition 4.2, Definition 4.5, Theorem A.12

**Regime.** Bivariate distribution differentiable in x with positive marginal density at x.

**Delivers.** Formula for the conditional distribution as the partial derivative of the joint distribution divided by the marginal density.

**Statement.**
**Theorem 4.1** If $F(x, y)$ is differentiable with respect to $x$ and $f _ {X}(x)\gt0$ then $F _ {Y \mid X}(y \mid x)=\frac{\frac{\partial}{\partial x} F(x, y)}{f _ {X}(x)}$.

**Proof.**
To prove this theorem we use the definition of conditional probability and L'Hôpital's rule (Theorem A.12), which states that the ratio of two limits which each tend to zero equals the ratio of the two derivatives. We find that

$$
    \begin{aligned}
    F _ {Y \mid X}(y \mid x) & =\lim _ {\epsilon \downarrow 0} ℙ[Y \leq y \mid x-\epsilon \leq X \leq x+\epsilon] \cr
    & =\lim _ {\epsilon \downarrow 0} \frac{ℙ[Y \leq y, x-\epsilon \leq X \leq x+\epsilon]}{ℙ[x-\epsilon \leq X \leq x+\epsilon]} \cr
    & =\lim _ {\epsilon \downarrow 0} \frac{F(x+\epsilon, y)-F(x-\epsilon, y)}{F _ {X}(x+\epsilon)-F _ {X}(x-\epsilon)} \cr
    & =\lim _ {\epsilon \downarrow 0} \frac{\frac{\partial}{\partial x} F(x+\epsilon, y)+\frac{\partial}{\partial x} F(x-\epsilon, y)}{\frac{\partial}{\partial x} F _ {X}(x+\epsilon)+\frac{\partial}{\partial x} F _ {X}(x-\epsilon)} \cr
    & =\frac{2 \frac{\partial}{\partial x} F(x, y)}{2 \frac{\partial}{\partial x} F _ {X}(x)} \cr
    & =\frac{\frac{\partial}{\partial x} F(x, y)}{f _ {X}(x)} .
    \end{aligned}
$$

This proves the result.

**Note (addendum).** Mathematical completion (hypotheses and valid proof without extra derivative-continuity assumptions): Three refinements make the statement and proof fully rigorous: (1) Writing $ℙ[Y \le y, x - \epsilon \le X \le x + \epsilon] = F(x + \epsilon, y) - F(x - \epsilon, y)$ and $ℙ[x - \epsilon \le X \le x + \epsilon] = F _ {X}(x + \epsilon) - F _ {X}(x - \epsilon)$ is exact only when $ℙ[X = x - \epsilon] = 0$; in general the left sides exceed these differences by $ℙ[Y \le y, X = x - \epsilon] \le ℙ[X = x - \epsilon] \le F _ {X}(x - \epsilon) - F _ {X}(x - \epsilon - \epsilon^{2}) = o(\epsilon)$ (by differentiability of $F _ {X}$ at $x$), which vanishes after division by ${2\epsilon}$, so no continuity of $F _ {X}$ near $x$ is needed; the argument uses $f _ {X}(x) = F _ {X}^{\prime}(x) \gt 0$. (2) Applying L'Hôpital's rule (`Theorem A.12`) in the fourth and fifth lines implicitly assumes $u \mapsto F(u, y)$ and $u \mapsto F _ {X}(u)$ are differentiable throughout $(x - \delta, x + \delta)$ and have continuous derivatives at $x$. In fact, single-point differentiability of $u \mapsto F(u, y)$ and $u \mapsto F _ {X}(u)$ at $x$ with $F _ {X}^{\prime}(x) = f _ {X}(x) \gt 0$ already suffices directly from the definition of the derivative: dividing numerator and denominator by ${2\epsilon \gt 0}$, $\frac{F(x+\epsilon, y) - F(x-\epsilon, y)}{2\epsilon} = \frac{1}{2}\frac{F(x+\epsilon, y) - F(x, y)}{\epsilon} + \frac{1}{2}\frac{F(x-\epsilon, y) - F(x, y)}{-\epsilon} \to \frac{\partial}{\partial x}F(x, y)$ as ${\epsilon \downarrow 0}$, and identically $\frac{F _ {X}(x+\epsilon) - F _ {X}(x-\epsilon)}{2\epsilon} \to F _ {X}^{\prime}(x) = f _ {X}(x) \gt 0$ (which also ensures $F _ {X}(x+\epsilon) - F _ {X}(x-\epsilon) \gt 0$ for small ${\epsilon \gt 0}$), giving the ratio $\frac{\partial F(x, y)/\partial x}{f _ {X}(x)}$. (3) In the subsequent differentiation with respect to $y$ to recover $f _ {Y \mid X}(y \mid x) = f(x, y)/f _ {X}(x)$, equating $\frac{\partial^{2}}{\partial y \partial x}F(x, y)$ with $f(x, y) = \frac{\partial^{2}}{\partial x \partial y}F(x, y)$ holds when $F \in C^{2}$ near $(x, y)$ by Clairaut's theorem (Rudin (1976, Theorem 9.41); or when $f$ is continuous near $(x, y)$ by `Theorem A.20` and `Theorem A.22`).

**Note.** The argument follows the statement on the next page and ends with “This proves the result.” Section 4.9 Conditional Distribution for Continuous $X$. Source passage: Ch_04/Ch_04.md, lines 403-403; proof lines 407-420; manuscript p. 86.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L390-L476)
