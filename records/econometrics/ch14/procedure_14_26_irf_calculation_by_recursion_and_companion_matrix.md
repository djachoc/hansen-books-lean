[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.26 IRF calculation by recursion and companion matrix)

**Depends on:** Definition (14.25 AR(p) process and companion matrix), Definition (14.26 impulse response function)

**Statement.**
The first uses a simple recursion. In the linear AR(p) model, we can see that the coefficient $b _ {j}$ is the simple derivative

$$
    b _ {j}=\frac{\partial}{\partial e _ {t}} Y _ {t+j}=\frac{\partial}{\partial e _ {0}} Y _ {j}
$$

We can calculate $b _ {j}$ by generating a history and perturbing the shock $e _ {0}$. Since this calculation is unaffected by all other shocks we can simply set $e _ {t}=0$ for $t \neq 0$ and set $e _ {0}=1$. This implies the recursion

$$
    \begin{aligned}
    & b _ {0}=1 \cr
    & b _ {1}=\alpha _ {1} b _ {0} \cr
    & b _ {2}=\alpha _ {1} b _ {1}+\alpha _ {2} b _ {0} \cr
    & \vdots \cr
    & b _ {j}=\alpha _ {1} b _ {j-1}+\alpha _ {2} b _ {j-2}+\cdots+\alpha _ {p} b _ {j-p} .
    \end{aligned}
$$

This recursion is conveniently calculated by the following simulation. Set $Y _ {t}=0$ for $t \leq 0$. Set $e _ {0}=1$ and $e _ {t}=0$ for $t \geq 1$. Generate $Y _ {t}$ for $t \geq 0$ by $Y _ {t}=\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t}$. Then $Y _ {j}=b _ {j}$.

A second method uses the vector representation (14.33) of the AR(p) model with coefficient matrix (14.40). By recursion

$$
    \widetilde{Y} _ {t}=\sum _ {j=0}^{\infty} 𝑨^{j} \widetilde{e} _ {t-j} .
$$

Here, $𝑨^{j}=𝑨 \cdots 𝑨$ means the $j^{t h}$ matrix product of $𝑨$ with itself. Setting $S=(1,0, \ldots 0)^{\prime}$ we find

$$
    Y _ {t}=\sum _ {j=0}^{\infty} S^{\prime} 𝑨^{j} S e _ {t-j} .
$$

By linearity

$$
    b _ {j}=\frac{\partial}{\partial e _ {t}} Y _ {t+j}=S^{\prime} 𝑨^{j} S . \qquad (14.42)
$$

Thus the coefficient $b _ {j}$ can be calculated by forming the matrix $𝑨$, its $j$-fold product $𝑨^{j}$, and then taking the upper-left element.

**Referenced equations:**

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

$$
    𝑨=\left(\begin{array}{ccccc}
    \alpha _ {1} & \alpha _ {2} & \cdots & \alpha _ {p-1} & \alpha _ {p} \cr
    1 & 0 & \cdots & 0 & 0 \cr
    0 & 1 & \cdots & 0 & 0 \cr
    \vdots & \vdots & \ddots & \vdots & \vdots \cr
    0 & 0 & \cdots & 1 & 0
    \end{array}\right) . \qquad (14.40)
$$

**Note (printed slip).** The simulation recipe initializes $\text{'}Y _ {t}=0$ for $t \leq 0$' before generating $Y _ {t}$ for $t \geq 0$ with $e _ {0}=1$; read 'Set $Y _ {t}=0$ for $t \lt 0$', since at $t=0$ the recursion generates $Y _ {0}=e _ {0}=1=b _ {0}$.

**Note (addendum).** Mathematical completion: Verify rigorously why both methods in Section 14.26 produce the identical impulse response sequence $(b _ j) _ {j \ge 0}$ of $Y _ t = \mu + \sum _ {j=0}^\infty b _ j e _ {t-j}$ under `Theorem 14.24` (Lütkepohl (2005, Proposition 2.1)): (1) From `Theorem 14.24`, $Y _ t - \mu = \sum _ {j=0}^\infty (e _ 1'𝑨^j e _ 1)e _ {t-j}$, so $b _ j = [𝑨^j] _ {1,1}$ for all $j \ge 0$ (Method 2), with $b _ 0 = [𝑰 _ p] _ {1,1} = 1$. (2) By the resolvent power-series identity on $\vert z\vert \le 1$, $\sum _ {j=0}^\infty 𝑨^j z^j = (𝑰 _ p - 𝑨z)^{-1}$; using Cramer's rule and `Definition (14.25 AR(p) process and companion matrix)`, the $(1, 1)$ cofactor of $𝑰 _ p - 𝑨z$ is $\det(𝑰 _ {p-1}) = 1$ (the submatrix after deleting row 1 and column 1 has ${1}$'s on the diagonal, $-z$'s on the subdiagonal, and ${0}$'s above the diagonal!), so $e _ 1'(𝑰 _ p - 𝑨z)^{-1}e _ 1 = \frac{1}{\det(𝑰 _ p - 𝑨z)} = \frac{1}{\alpha(z)}$! Multiplying $\big(\sum _ {j=0}^\infty b _ j z^j\big)\big(1 - \sum _ {\ell=1}^p \alpha _ \ell z^\ell\big) = 1$ and equating coefficients of $z^j$ ($j \ge 1$, setting $b _ k := 0$ for $k \lt 0$) yields $b _ j = \sum _ {\ell=1}^{\min(j, p)} \alpha _ \ell b _ {j-\ell}$, which coincides step-by-step with the deterministic forward simulation $Y _ j = \alpha _ 1 Y _ {j-1} + \cdots + \alpha _ p Y _ {j-p}$ initialized at $Y _ 0 = 1$ and $Y _ {-1} = \cdots = Y _ {1-p} = 0$ (Method 1).

**Note.** Section 14.26 Impulse Response Function. Source passage: Ch_14/Ch_14.md, lines 1161-1199; manuscript p. 475-476.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
