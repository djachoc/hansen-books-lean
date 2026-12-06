[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.22 partitioned linear projection)

**Depends on:** Definition (2.18 linear projection model)

**Statement.**
Let the regressors be partitioned as

$$
    X=\binom{X _ {1}}{X _ {2}} . \qquad (2.41)
$$

We can write the projection of $Y$ on $X$ as

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e  \qquad (2.42)\cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

In this section we derive formulae for the sub-vectors $\beta _ {1}$ and $\beta _ {2}$.

Partition $𝑸 _ {X X}$ conformably with $X$

$$
    𝑸 _ {X X}=\left[\begin{array}{ll}
    𝑸 _ {11} & 𝑸 _ {12} \cr
    𝑸 _ {21} & 𝑸 _ {22}
    \end{array}\right]=\left[\begin{array}{ll}
    𝔼\left[X _ {1} X _ {1}^{\prime}\right] & 𝔼\left[X _ {1} X _ {2}^{\prime}\right] \cr
    𝔼\left[X _ {2} X _ {1}^{\prime}\right] & 𝔼\left[X _ {2} X _ {2}^{\prime}\right]
    \end{array}\right]
$$

and similarly

$$
    𝑸 _ {X Y}=\left[\begin{array}{l}
    𝑸 _ {1 Y} \cr
    𝑸 _ {2 Y}
    \end{array}\right]=\left[\begin{array}{l}
    𝔼\left[X _ {1} Y\right] \cr
    𝔼\left[X _ {2} Y\right]
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: For $X = (X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime} \in ℝ^{k}$ with $X _ {1} \in ℝ^{k _ {1}}$ and $X _ {2} \in ℝ^{k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$, $k _ {1} + k _ {2} = k$), conformal block dimensions are $\beta _ {1}, 𝑸 _ {1Y} \in ℝ^{k _ {1}}$, $\beta _ {2}, 𝑸 _ {2Y} \in ℝ^{k _ {2}}$, $𝑸 _ {11} \in ℝ^{k _ {1} \times k _ {1}}$, $𝑸 _ {22} \in ℝ^{k _ {2} \times k _ {2}}$, and $𝑸 _ {12} = 𝑸 _ {21}^{\prime} \in ℝ^{k _ {1} \times k _ {2}}$, and $𝔼[X e] = 0$ splits into the coupled normal equations $𝑸 _ {11}\beta _ {1} + 𝑸 _ {12}\beta _ {2} = 𝑸 _ {1Y}$ and $𝑸 _ {21}\beta _ {1} + 𝑸 _ {22}\beta _ {2} = 𝑸 _ {2Y}$.

**Note.** Section 2.22 Regression Sub-Vectors. Source passage: Ch_02/Ch_02.md, lines 1310-1350; manuscript p. 41.
