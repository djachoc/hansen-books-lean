[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.3 binary choice index model)

**Depends on:** Definition (25.2 response probability), Definition (25.2 marginal effect)

**Statement.**
**Index Models**: $P(x)=G\left(x^{\prime} \beta\right)$ where $G(u)$ is a **link** function and $\beta$ is a coefficient vector. This framework is also called a **single index** model where $x^{\prime} \beta$ is a **linear index** function. In binary choice models $G(u)$ is distribution function which respects the probability bounds $0 \leq G(u) \leq 1$. In economic applications $G(u)$ is typically the normal or logistic distribution function, both of which are symmetric about zero so that $G(-u)=1-G(u)$. We assume throughout this chapter that this symmetry condition holds. Let $g(u)=\frac{\partial}{\partial u} G(u)$ denote the density function of $G(u)$. In an index model the marginal effect function is

$$
    \frac{\partial}{\partial x} P(x)=\beta g\left(x^{\prime} \beta\right) .
$$

Index models are only slightly more complicated than the linear probability model but have the advantage of respecting the [0,1] boundary. The two most common index models are the probit and logit.

**Note (addendum).** Mathematical completion: Let $G : ℝ \to [0, 1]$ be a cumulative distribution function satisfying the zero-symmetry identity $G(-u) = 1 - G(u)$ for all $u \in ℝ$. Because right-continuity of $G$ gives $ℙ[e = u] = G(u) - G(u-) = G(u) - (1 - ℙ[e \ge -u])$ while $e \stackrel{d}{=} -e$ implies $ℙ[e \lt u] = ℙ[e \gt -u] = 1 - G(-u)$, requiring $G(-u) = 1 - G(u)$ at every $u \in ℝ$ automatically forces $G(u-) = G(u)$ everywhere (no atoms, with $G(0) = 1/2$); when $G$ is differentiable on $ℝ$ with density $g(u) = G^{\prime}(u) \ge 0$, differentiating $G(-u) = 1 - G(u)$ yields $-g(-u) = -g(u)$, so $g$ is even ($g(-u) = g(u){}$). By the chain rule, $\frac{\partial}{\partial x}G(x^{\prime}\beta) = \beta g(x^{\prime}\beta)$ holds for continuously varying, functionally independent coordinates of $x$ (excluding the constant intercept coordinate $x _ {1} \equiv 1$ and binary indicators).

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 78-84; manuscript p. 813.
