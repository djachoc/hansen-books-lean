[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.2 marginal effect)

**Depends on:** Definition (25.2 response probability)

**Statement.**
The **marginal effect** is

$$
    \frac{\partial}{\partial x} P(x)=\frac{\partial}{\partial x} ℙ[Y=1 \mid X=x]=\frac{\partial}{\partial x} 𝔼[Y \mid X=x] .
$$

This equals the regression derivative. Economic applications often focus on the marginal effect.

**Note (addendum).** Mathematical completion: Well-definedness of the $k \times 1$ gradient $\frac{\partial}{\partial x}P(x)$ at $x \in ℝ^{k}$ requires $x$ to lie in the interior of the support of $X$, a distinguished smooth representative $P : U \to [0, 1]$ differentiable at $x$ on an open neighborhood $U \subset ℝ^{k}$ (since conditional expectations are otherwise defined only $ℙ _ {X}$-a.e.), and functionally independent continuous coordinates of $X$. When a regressor $X _ {j} \in \lbrace0, 1\rbrace$ is binary/discrete, the partial derivative $\partial P(x)/\partial x _ {j}$ does not exist on ${\lbrace0, 1\rbrace}$ and the economically meaningful marginal effect is the finite difference $\Delta _ {j}P(x _ {-j}) := P(x _ {-j}, x _ {j} = 1) - P(x _ {-j}, x _ {j} = 0)$; similarly, if $X = x(W)$ contains deterministic nonlinear transformations (such as $(W, W^{2})^{\prime}$) or a constant intercept $X _ {1} \equiv 1$, the covariate marginal effect is the total derivative $dP(x(w))/dw = (Dx(w))^{\prime}\nabla P(x(w))$ rather than a ceteris paribus partial derivative off the support manifold.

**Note.** Section 25.2 Binary Choice Models. Source passage: Ch_25/Ch_25.md, lines 24-30; manuscript p. 811.
