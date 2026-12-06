[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.20 leave-one-out regression estimator)

**Depends on:** Definition 3.1, Definition (3.10 stacked regression model)

**Statement.**
There are a number of statistical procedures – residual analysis, jackknife variance estimation, cross-validation, two-step estimation, hold-out sample evaluation – which make use of estimators constructed on sub-samples. Of particular importance is the case where we exclude a single observation and then repeat this for all observations. This is called **leave-one-out** (LOO) regression.

Specifically, the leave-one-out estimator of the regression coefficient $\beta$ is the least squares estimator constructed using the full sample excluding a single observation $i$. This can be written as

$$
    \begin{aligned}
    \widehat{\beta} _ {(-i)} & =\left(\sum _ {j \neq i} X _ {j} X _ {j}^{\prime}\right)^{-1}\left(\sum _ {j \neq i} X _ {j} Y _ {j}\right) \cr
    & =\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right) \cr
    & =\left(𝑿 _ {(-i)}^{\prime} 𝑿 _ {(-i)}\right)^{-1} 𝑿 _ {(-i)}^{\prime} 𝒀 _ {(-i)} . \qquad (3.42)
    \end{aligned}
$$

Here, $𝑿 _ {(-i)}$ and $𝒀 _ {(-i)}$ are the data matrices omitting the $i^{t h}$ row. The notation $\widehat{\beta} _ {(-i)}$ or $\widehat{\beta} _ {-i}$ is commonly used to denote an estimator with the $i^{t h}$ observation omitted. There is a leave-one-out estimator for each observation, $i=1, \ldots, n$, so we have $n$ such estimators.

**Note (addendum).** Mathematical completion: Here $𝑿 _ {(-i)} \in ℝ^{(n-1) \times k}$ and $𝒀 _ {(-i)} \in ℝ^{n-1}$, so unique existence of $\widehat{\beta} _ {(-i)}$ in (3.42) requires $n - 1 \ge k$ (i.e., $n \gt k \ge 1$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$, because $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k \iff \det(𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime}) = \det(𝑿^{\prime}𝑿)(1 - h _ {ii}) \gt 0 \iff (\mathop{\mathrm{rank}}\nolimits(𝑿) = k \text{ and } h _ {ii} \lt 1)$ (`Theorem 3.7`; Horn and Johnson (2012, Section 0.8.5)).

**Note.** Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1087-1099; manuscript p. 83.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
