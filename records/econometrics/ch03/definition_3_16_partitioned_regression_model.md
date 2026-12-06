[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.16 partitioned regression model)

**Depends on:** Definition (3.10 stacked regression model)

**Statement.**
Partition $𝑿=\left[𝑿 _ {1} \quad 𝑿 _ {2}\right]$ and $\beta=\left(\beta _ {1}, \beta _ {2}\right)$. The regression model can be written as

$$
    𝒀=𝑿 _ {1} \beta _ {1}+𝑿 _ {2} \beta _ {2}+𝒆 . \qquad (3.31)
$$

The OLS estimator of $\beta=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)^{\prime}$ is obtained by regression of $𝒀$ on $𝑿=\left[𝑿 _ {1} 𝑿 _ {2}\right]$ and can be written as

$$
    𝒀=𝑿 \widehat{\beta}+\widehat{𝒆}=𝑿 _ {1} \widehat{\boldsymbol{\beta}} _ {1}+𝑿 _ {2} \widehat{\boldsymbol{\beta}} _ {2}+\widehat{𝒆} . \qquad (3.32)
$$

**Note (addendum).** Mathematical completion: Conformal block partitioning (`Definition (A.1 partitioned matrix)`) requires $𝑿 _ {1} \in ℝ^{n \times k _ {1}}$, $𝑿 _ {2} \in ℝ^{n \times k _ {2}}$, $\beta _ {1} \in ℝ^{k _ {1}}$, and $\beta _ {2} \in ℝ^{k _ {2}}$ with $k _ {1}, k _ {2} \ge 1$ and $k _ {1} + k _ {2} = k$ (the opening shorthand $\beta = (\beta _ {1}, \beta _ {2})$ denotes the stacked column vector $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1}+k _ {2}}$ written in the next sentence), and unique existence of $(\widehat{\beta} _ {1}, \widehat{\beta} _ {2})$ in (3.32) requires $n \ge k _ {1} + k _ {2}$ and $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = k _ {1} + k _ {2}$.

**Note.** Section 3.16 Regression Components. Source passage: Ch_03/Ch_03.md, lines 786-796; manuscript p. 77.
