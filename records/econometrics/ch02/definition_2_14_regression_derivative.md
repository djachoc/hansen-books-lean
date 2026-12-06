[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.14 regression derivative)

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
One way to interpret the CEF $m(x)=𝔼[Y \mid X=x]$ is in terms of how marginal changes in the regressors $X$ imply changes in the conditional expectation of the response variable $Y$. It is typical to consider marginal changes in a single regressor, say $X _ {1}$, holding the remainder fixed. When a regressor $X _ {1}$ is continuously distributed, we define the marginal effect of a change in $X _ {1}$, holding the variables $X _ {2}, \ldots, X _ {k}$ fixed, as the partial derivative of the CEF

$$
    \frac{\partial}{\partial x _ {1}} m\left(x _ {1}, \ldots, x _ {k}\right) .
$$

When $X _ {1}$ is discrete we define the marginal effect as a discrete difference. For example, if $X _ {1}$ is binary, then the marginal effect of $X _ {1}$ on the CEF is

$$
    m\left(1, x _ {2}, \ldots, x _ {k}\right)-m\left(0, x _ {2}, \ldots, x _ {k}\right) .
$$

We can unify the continuous and discrete cases with the notation

$$
    \nabla _ {1} m(x)=\left\lbrace\begin{array}{cl}
    \frac{\partial}{\partial x _ {1}} m\left(x _ {1}, \ldots, x _ {k}\right), & \text { if } X _ {1} \text { is continuous } \cr
    m\left(1, x _ {2}, \ldots, x _ {k}\right)-m\left(0, x _ {2}, \ldots, x _ {k}\right), & \text { if } X _ {1} \text { is binary. }
    \end{array}\right.
$$

Collecting the $k$ effects into one $k \times 1$ vector, we define the **regression derivative** with respect to $X$ :

$$
    \nabla m(x)=\left[\begin{array}{c}
    \nabla _ {1} m(x) \cr
    \nabla _ {2} m(x) \cr
    \vdots \cr
    \nabla _ {k} m(x)
    \end{array}\right] .
$$

When all elements of $X$ are continuous, then we have the simplification $\nabla m(x)=\frac{\partial}{\partial x} m(x)$, the vector of partial derivatives.

There are two important points to remember concerning our definition of the regression derivative.

First, the effect of each variable is calculated holding the other variables constant. This is the **ceteris paribus** concept commonly used in economics. But in the case of a regression derivative, the conditional expectation does not literally hold *all else* constant. It only holds constant the variables included in the conditional expectation. This means that the regression derivative depends on which regressors are included.

Second, the regression derivative is the change in the conditional expectation of $Y$, not the change in the actual value of $Y$ for an individual. It is tempting to think of the regression derivative as the change in the actual value of $Y$, but this is not a correct interpretation. The regression derivative $\nabla m(x)$ is the change in the actual value of $Y$ only if the error $e$ is unaffected by the change in the regressor $X$. We return to a discussion of causal effects in Section 2.30.

**Note (addendum).** Mathematical completion: Because $m(x) = 𝔼[Y \mid X = x]$ is identified only $ℙ _ {X}$-almost everywhere (`Theorem 2.14`), pointwise partial derivatives $\frac{\partial}{\partial x _ {j}}m(x)$ are *not* invariant to $ℙ _ {X}$-null modifications (e.g., adding $\mathbb{1} _ {ℚ}(x _ {1})$ to a smooth $m(x)$ when $X _ {1}$ has a Lebesgue density leaves $m(X)$ unchanged $ℙ$-a.s. while destroying differentiability everywhere). Well-posedness of $\nabla _ {j} m(x)$ therefore requires: (1) for continuous $X _ {j}$, selecting the unique version of $m$ continuous on an open neighborhood of $x$ in $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ (unique on $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ whenever one exists) and assuming $m$ is partially differentiable with respect to $x _ {j}$ at $x$; (2) for binary $X _ {j} \in \lbrace0, 1\rbrace$, covariate-slice overlap so both $(x _ {1}, \ldots, 1, \ldots, x _ {k})$ and $(x _ {1}, \ldots, 0, \ldots, x _ {k})$ lie in $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$; and (3) functional independence across coordinates (excluding deterministic nonlinear transformations such as $X _ {2} = X _ {1}^{2}$ in Section 2.16 and constant coordinates $X _ {k} \equiv 1$ in Section 2.15).

**Note.** Section 2.14 Regression Derivative. Source passage: Ch_02/Ch_02.md, lines 665-697, 699-701, 704-704; manuscript p. 29.
