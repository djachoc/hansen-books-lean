[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.16 quadratic conditional mean)

**Depends on:** Definition (2.15 linear CEF model), Definition (2.14 regression derivative)

**Statement.**
For example, suppose we have two scalar variables $X _ {1}$ and $X _ {2}$. The CEF could take the quadratic form

$$
    m\left(x _ {1}, x _ {2}\right)=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}+x _ {1}^{2} \beta _ {3}+x _ {2}^{2} \beta _ {4}+x _ {1} x _ {2} \beta _ {5}+\beta _ {6} . \qquad (2.14)
$$

This equation is quadratic in the regressors $\left(x _ {1}, x _ {2}\right)$ yet linear in the coefficients $\beta=\left(\beta _ {1}, \ldots, \beta _ {6}\right)^{\prime}$. We still call (2.14) a linear CEF because it is a linear function of the coefficients. At the same time, it has nonlinear effects because it is nonlinear in the underlying variables $x _ {1}$ and $x _ {2}$. The key is to understand that (2.14) is quadratic in the variables $\left(x _ {1}, x _ {2}\right)$ yet linear in the coefficients $\beta$.

To simplify the expression we define the transformations $x _ {3}=x _ {1}^{2}, x _ {4}=x _ {2}^{2}, x _ {5}=x _ {1} x _ {2}$, and $x _ {6}=1$, and redefine the regressor vector as $x=\left(x _ {1}, \ldots, x _ {6}\right)^{\prime}$. With this redefinition, $m\left(x _ {1}, x _ {2}\right)=x^{\prime} \beta$ which is linear in $\beta$. For most econometric purposes (estimation and inference on $\beta$ ) the linearity in $\beta$ is all that is important.

An exception is in the analysis of regression derivatives. In nonlinear equations such as (2.14) the regression derivative should be defined with respect to the original variables not with respect to the transformed variables. Thus

$$
    \begin{aligned}
    & \frac{\partial}{\partial x _ {1}} m\left(x _ {1}, x _ {2}\right)=\beta _ {1}+2 x _ {1} \beta _ {3}+x _ {2} \beta _ {5} \cr
    & \frac{\partial}{\partial x _ {2}} m\left(x _ {1}, x _ {2}\right)=\beta _ {2}+2 x _ {2} \beta _ {4}+x _ {1} \beta _ {5} .
    \end{aligned}
$$

We see that in the model (2.14), the regression derivatives are not a simple coefficient, but are functions of several coefficients plus the levels of $\left(x _ {1}, x _ {2}\right)$. Consequently it is difficult to interpret the coefficients individually. It is more useful to interpret them as a group.

**Note (addendum).** Mathematical completion: Expressing (2.14) as $m(x _ {1}, x _ {2}) = x^{\prime}\beta$ on the lifted vector $x = (x _ {1}, x _ {2}, x _ {1}^{2}, x _ {2}^{2}, x _ {1}x _ {2}, 1)^{\prime} \in ℝ^{6}$ requires fourth moments $𝔼[X _ {1}^{4}] \lt \infty$ and $𝔼[X _ {2}^{4}] \lt \infty$ for $𝔼\Vert x\Vert^{2} \lt \infty$ in `Assumption 2.1` (since $x _ {1}^{2}x _ {2}^{2} \le \frac{1}{2}(x _ {1}^{4} + x _ {2}^{4}){}$), and $𝔼[xx^{\prime}] \gt 0$ requires the joint support of $(X _ {1}, X _ {2})$ in $ℝ^{2}$ not to lie $ℙ$-almost surely on any algebraic conic $c _ {1}x _ {1} + c _ {2}x _ {2} + c _ {3}x _ {1}^{2} + c _ {4}x _ {2}^{2} + c _ {5}x _ {1}x _ {2} + c _ {6} = 0$ with $(c _ {1}, \ldots, c _ {6}) \ne 0$ (for example, if $X _ {1} \in \lbrace0, 1\rbrace$ is binary, $X _ {1}^{2} - X _ {1} = 0$ makes $𝔼[xx^{\prime}]$ singular).

**Note.** Section 2.16 Linear CEF with Nonlinear Effects. Source passage: Ch_02/Ch_02.md, lines 772-791; manuscript p. 31.
