[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.2 polynomial regression model)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
The prototypical series regression model for $m(x)$ is a $p^{\text {th }}$ order polynomial

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\cdots+\beta _ {p} x^{p} .
$$

We can write it in vector notation as (20.4) where

$$
    X _ {K}(x)=\left(\begin{array}{c}
    1 \cr
    x \cr
    \vdots \cr
    x^{p}
    \end{array}\right) .
$$

The number of parameters is $K=p+1$. Notice that we index $X _ {K}(x)$ and $\beta _ {K}$ by $K$ as their dimensions and values vary with $K$.

The implied **polynomial regression model** for the random pair $(Y, X)$ is (20.2) with

$$
    X _ {K}=X _ {K}(X)=\left(\begin{array}{c}
    1 \cr
    X \cr
    \vdots \cr
    X^{p}
    \end{array}\right) .
$$

**Referenced equations:**

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.2)
$$

$$
    m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K} . \qquad (20.4)
$$

**Note (addendum).** Mathematical completion: For scalar $X$ with finite moments $𝔼[X^{2p}] \lt \infty$, the $(p+1) \times (p+1)$ Hankel moment matrix $𝑸 _ {p+1} = (𝔼[X^{j+\ell}]) _ {0 \le j, \ell \le p}$ is strictly positive definite if and only if the support of $P _ {X}$ has cardinality $\vert\mathop{\mathrm{supp}}\nolimits(P _ {X})\vert \ge p + 1$: indeed, for $c = (c _ {0}, \dots, c _ {p})^{\prime} \ne 0$, $c^{\prime}𝑸 _ {p+1}c = 𝔼[(\sum _ {j=0}^{p}c _ {j}X^{j})^{2}] = 0$ if and only if the nonzero $\text{degree-}\le p$ polynomial $P(x) = \sum _ {j=0}^{p}c _ {j}x^{j}$ vanishes $P _ {X}$-a.s., and $P$ has at most $p$ real roots. Conversely, for discrete regressors taking $M$ distinct values, polynomial orders $p \ge M$ violate $𝑸 _ {p+1} \gt 0$, whereas $p = M - 1$ saturates the conditional expectation $m(x)$ on $\mathop{\mathrm{supp}}\nolimits(P _ {X})$ identically.

**Note.** Defines the $p^{\text{th}}$-order polynomial series approximation with $K = p + 1$ parameters and power regressor vector $X _ K(x) = (1, x, \ldots, x^p)^{\prime}$. Section 20.2 Polynomial Regression. Source passage: Ch_20/Ch_20.md, lines 62-90; manuscript p. 708.
