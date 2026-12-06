[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.2 correct specification and point identification)

**Depends on:** Definition (23.1 nonlinear regression model)

**Statement.**
The regression model $m(x, \theta)$ is **correctly specified** if there exists a parameter value $\theta _ {0}$ such that $m\left(x, \theta _ {0}\right)=𝔼[Y \mid X=x]$. The parameter is **point identified** if $\theta _ {0}$ is unique. In correctly-specified nonlinear regression models the parameter is point identified if there is a unique true parameter.

**Note (addendum).** Mathematical completion: Assuming $𝔼\vert Y\vert \lt \infty$ and Borel measurability of $x \mapsto m(x, \theta)$ for each $\theta \in \Theta$, conditional expectations $𝔼[Y \mid X]$ are uniquely defined only up to $P _ {X}$-null sets, so both concepts must be stated $P _ {X}$-almost surely: the model is correctly specified if there exists $\theta _ {0} \in \Theta$ with $ℙ[m(X, \theta _ {0}) = 𝔼[Y \mid X]] = 1$, and $\theta _ {0}$ is point identified under correct specification if $ℙ[m(X, \theta) \ne m(X, \theta _ {0})] \gt 0$ for every $\theta \in \Theta \setminus \lbrace\theta _ {0}\rbrace$ (Newey and McFadden (1994, Section 2.2)). Pointwise distinctness of the deterministic functions $x \mapsto m(x, \theta)$ on $𝒳$ is insufficient if they agree on the support of $X$: for example, $m(x, \theta) = \theta\mathbb{1}\lbrace x \gt 1\rbrace$ on $\Theta = ℝ$ defines distinct functions for every $\theta$, yet if $ℙ[X \le 1] = 1$ then $m(X, \theta) = 0$ a.s. for all $\theta \in ℝ$ and $\theta _ {0}$ is unidentified.

**Note.** Section 23.2 Identification. Source passage: Ch_23/Ch_23.md, lines 75-75; manuscript p. 773.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
