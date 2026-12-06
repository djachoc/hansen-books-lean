[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.1 exclusion restriction)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
In the linear projection model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0
    \end{aligned}
$$

a common task is to impose a constraint on the coefficient vector $\beta$. For example, partitioning $X^{\prime}= \left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$ and $\beta^{\prime}=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)$ a typical constraint is an exclusion restriction of the form $\beta _ {2}=0$. In this case the constrained model is

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+e \cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

At first glance this appears the same as the linear projection model but there is one important difference: the error $e$ is uncorrelated with the entire regressor vector $X^{\prime}=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$ not just the included regressor $X _ {1}$.

The constraint $\beta _ {2}=0$ discussed above is a special case of the constraint (8.1) with

$$
    𝑹=\binom{0}{𝑰 _ {k _ {2}}}, \qquad (8.2)
$$

a selector matrix, and $𝒄=0$.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: Partitioning $X = (X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1}+k _ {2}}$ and $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1}+k _ {2}}$ with $k _ {1} \ge 1$, $k _ {2} \ge 1$, and $k _ {1} + k _ {2} = k$, well-posedness of the population linear projection requires $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$ (`Assumption 7.1`). Structurally, imposing $\beta _ {2} = 0$ alongside the full orthogonality condition $𝔼[X e] = 0$ subjects the $k _ {1}$ free parameters $\beta _ {1}$ to $k = k _ {1} + k _ {2}$ moment equations $𝔼[X _ {1}(Y - X _ {1}^{\prime}\beta _ {1})] = 0$ and $𝔼[X _ {2}(Y - X _ {1}^{\prime}\beta _ {1})] = 0$ ($k _ {2}$ overidentifying restrictions), whereas the short linear projection of $Y$ on $X _ {1}$ alone imposes only $𝔼[X _ {1}e _ {1}] = 0$; the selector matrix $𝑹 = (0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})^{\prime} \in ℝ^{k \times k _ {2}}$ satisfies $𝑹^{\prime}𝑹 = 𝑰 _ {k _ {2}}$, so $\mathop{\mathrm{rank}}\nolimits(𝑹) = k _ {2} = q \lt k$.

**Note.** Section 8.1 Introduction. Source passage: Ch_08/Ch_08.md, lines 7-25, 41-47; manuscript p. 196.
