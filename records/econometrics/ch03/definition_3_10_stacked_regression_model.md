[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.10 stacked regression model)

**Depends on:** Definition (3.2 population linear projection)

**Statement.**
For many purposes, including computation, it is convenient to write the model and statistics in matrix notation. The $n$ linear equations $Y _ {i}=X _ {i}^{\prime} \beta+e _ {i}$ make a system of $n$ equations. We can stack these $n$ equations together as

$$
    \begin{aligned}
    & Y _ {1}=X _ {1}^{\prime} \beta+e _ {1} \cr
    & Y _ {2}=X _ {2}^{\prime} \beta+e _ {2} \cr
    & \quad \vdots \cr
    & Y _ {n}=X _ {n}^{\prime} \beta+e _ {n} .
    \end{aligned}
$$

Define

$$
    𝒀=\left(\begin{array}{c}
    Y _ {1} \cr
    Y _ {2} \cr
    \vdots \cr
    Y _ {n}
    \end{array}\right), \quad 𝑿=\left(\begin{array}{c}
    X _ {1}^{\prime} \cr
    X _ {2}^{\prime} \cr
    \vdots \cr
    X _ {n}^{\prime}
    \end{array}\right), \quad 𝒆=\left(\begin{array}{c}
    e _ {1} \cr
    e _ {2} \cr
    \vdots \cr
    e _ {n}
    \end{array}\right) .
$$

Observe that $𝒀$ and $𝒆$ are $n \times 1$ vectors and $𝑿$ is an $n \times k$ matrix. The system of $n$ equations can be compactly written in the single equation

$$
    𝒀=𝑿 \beta+𝒆 . \qquad (3.19)
$$

**Note.** Section 3.10 Model in Matrix Notation. Source passage: Ch_03/Ch_03.md, lines 433-469; manuscript p. 72.
