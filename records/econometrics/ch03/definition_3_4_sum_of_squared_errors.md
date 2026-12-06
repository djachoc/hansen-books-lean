[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.4 sum of squared errors)

**Depends on:** Definition (3.2 population linear projection), Definition (3.3 moment estimator)

**Statement.**
The linear projection coefficient $\beta$ is defined in (3.3) as the minimizer of the expected squared error $S(\beta)$ defined in (3.4). For given $\beta$, the expected squared error is the expectation of the squared error $\left(Y-X^{\prime} \beta\right)^{2}$. The moment estimator of $S(\beta)$ is the sample average:

$$
    \widehat{S}(\beta)=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}=\frac{1}{n} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (3.6)
$$

where

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}
$$

is called the **sum of squared errors** function.

**Referenced equations:**

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b), \qquad (3.3)
$$

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] . \qquad (3.4)
$$

**Note (addendum).** Mathematical completion: For any $n \ge 1$ and deterministic or random sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n} \subset ℝ \times ℝ^{k}$, $\mathop{\mathrm{SSE}}\nolimits(\beta) = \sum _ {i=1}^{n}(Y _ {i} - X _ {i}^{\prime}\beta)^{2}$ and $\widehat{S}(\beta) = n^{-1}\mathop{\mathrm{SSE}}\nolimits(\beta)$ are nonnegative $C^{\infty}$ convex quadratic functions on $ℝ^{k}$ (since $\nabla^{2}\mathop{\mathrm{SSE}}\nolimits(\beta) = 2\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} \ge 0$ by item 1 of `Theorem A.4`), well-defined pointwise without population moment assumptions; under `Assumption 3.1` with $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert _ {2}^{2} \lt \infty$, linearity of expectation gives $𝔼[\widehat{S}(\beta)] = S(\beta)$ for every fixed $\beta \in ℝ^{k}$.

**Note.** Section 3.4 Least Squares Estimator. Source passage: Ch_03/Ch_03.md, lines 100-112; manuscript p. 63.
