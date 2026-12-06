[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.1 nonlinear regression model)

**Depends on:** none

**Statement.**
A **nonlinear regression model** is a parametric regression function $m(x, \theta)=𝔼[Y \mid X=x]$ which is nonlinear in the parameters $\theta \in \Theta$. We write the model as

$$
    \begin{aligned}
    Y & =m(X, \theta)+e \cr
    𝔼[e \mid X] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness of the conditional expectation function $𝔼[Y \mid X]$ requires $𝔼\vert Y\vert \lt \infty$ and Borel measurability of $x \mapsto m(x, \theta)$ for each $\theta \in \Theta$, and the model equations $m(X, \theta _ {0}) = 𝔼[Y \mid X]$ and $𝔼[e \mid X] = 0$ (for $e := Y - m(X, \theta _ {0}){}$) hold $P$-almost surely rather than pointwise on $P _ {X}$-null sets. Formally, $m(x, \theta)$ is linear in the parameters when $m(x, \theta) = g(x)^{\prime}\theta$ for a known measurable map $g : 𝒳 \to ℝ^{k}$ (even if $g(x)$ is nonlinear in $x$), and genuinely nonlinear in $\theta \in \Theta$ when $\lbrace m(\cdot, \theta) : \theta \in \Theta\rbrace$ cannot be represented as an unconstrained linear combination of a fixed finite dictionary of known functions of $x$ (for differentiable models on open $\Theta \subset ℝ^{k}$, $\frac{\partial}{\partial\theta}m(x, \theta)$ varies with $\theta$).

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 7-14; manuscript p. 772.
