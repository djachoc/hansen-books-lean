[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.15 linear CEF model)

**Depends on:** Definition (2.15 augmented regressor vector), Definition (2.8 CEF error)

**Statement.**
With this redefinition, the CEF is

$$
    m(x)=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}+\cdots+\beta _ {k}=x^{\prime} \beta \qquad (2.13)
$$

where

$$
    \beta=\left(\begin{array}{c}
    \beta _ {1} \cr
    \vdots \cr
    \beta _ {k}
    \end{array}\right)
$$

is a $k \times 1$ coefficient vector. This is the **linear CEF model**. It is also often called the **linear regression model**, or the regression of $Y$ on $X$.

**Linear CEF Model**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Formally, on $(\Omega, ℱ, ℙ)$ with $𝔼\vert Y\vert \lt \infty$, the linear CEF model asserts the existence of $\beta \in ℝ^{k}$ such that $𝔼[Y \mid X] = X^{\prime}\beta$ $ℙ$-almost surely (equivalently $Y = X^{\prime}\beta + e$ with $𝔼\vert e\vert \lt \infty$ and $𝔼[e \mid X] = 0$ $ℙ$-a.s.). Under $𝔼\vert Y\vert \lt \infty$ alone, $\beta \in ℝ^{k}$ is uniquely identified if and only if no non-zero $c \in ℝ^{k}$ satisfies $c^{\prime}X = 0$ $ℙ$-almost surely (even without finite second moments of $X$, whereas adding `Assumption 2.1` yields the closed-form representation $\beta = (𝔼[XX^{\prime}])^{-1}𝔼[XY]$).

**Note.** Section 2.15 Linear CEF. Source passage: Ch_02/Ch_02.md, lines 726-742, 746-753; manuscript p. 30.
