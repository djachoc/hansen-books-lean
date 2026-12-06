[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.18 multivariate regression GMM formulation)

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function)

**Statement.**
The general multivariate regression (projection) model is

$$
    \begin{aligned}
    Y _ {j} & =X _ {j}^{\prime} \beta _ {j}+e _ {j} \cr
    𝔼\left[X _ {j} e _ {j}\right] & =0
    \end{aligned}
$$

for $j=1, \ldots, m$. Using the notation from Section 11.2 the equations can be written jointly as $Y=\bar{X} \beta+e$ and for the full sample as $𝒀=\overline{𝑿} \beta+𝒆$. The $\bar{k}$ moment conditions are

$$
    𝔼\left[\bar{X}^{\prime}(Y-\bar{X} \beta)\right]=0 . \qquad (13.24)
$$

Given a $\bar{k} \times \bar{k}$ weight matrix $𝑾$ the GMM criterion is

$$
    J(\beta)=n(𝒀-\overline{𝑿} \beta)^{\prime} \overline{𝑿} 𝑾 \overline{𝑿}^{\prime}(𝒀-\overline{𝑿} \beta) .
$$

**Note (printed slip).** Writing the multivariate GMM criterion in terms of the full-sample stacked matrices multiplies $(𝒀 - \overline{𝑿}\beta)^{\prime}\overline{𝑿}𝑾\overline{𝑿}^{\prime}(𝒀 - \overline{𝑿}\beta)$ by $n$ rather than $n^{-1}$.

**Note (addendum).** Mathematical completion: For $m \ge 1$ equations where $X _ {ij} \in ℝ^{k _ {j}}$ ($j = 1, \dots, m$) and $\bar{k} = \sum _ {j=1}^{m}k _ {j}$, observation $i$ has $Y _ {i} = (Y _ {i1}, \dots, Y _ {im})^{\prime} \in ℝ^{m}$, block-diagonal regressor matrix $\bar{X} _ {i} = \mathop{\mathrm{diag}}\nolimits(X _ {i1}^{\prime}, \dots, X _ {im}^{\prime}) \in ℝ^{m \times \bar{k}}$, and stacked parameter $\beta = (\beta _ {1}^{\prime}, \dots, \beta _ {m}^{\prime})^{\prime} \in ℝ^{\bar{k}}$; stacking $i = 1, \dots, n$ forms $𝒀 \in ℝ^{nm}$ and $\overline{𝑿} = [\bar{X} _ {1}^{\prime}, \dots, \bar{X} _ {n}^{\prime}]^{\prime} \in ℝ^{nm \times \bar{k}}$. With $\bar{g} _ {n}(\beta) = n^{-1}\overline{𝑿}^{\prime}(𝒀 - \overline{𝑿}\beta) \in ℝ^{\bar{k}}$ and symmetric $𝑾 \gt 0$, $J(\beta) = n\bar{g} _ {n}(\beta)^{\prime}𝑾\bar{g} _ {n}(\beta) = n^{-1}(𝒀 - \overline{𝑿}\beta)^{\prime}\overline{𝑿}𝑾\overline{𝑿}^{\prime}(𝒀 - \overline{𝑿}\beta)$ (matching the printed-slip note).

**Note.** Section 13.18 Multivariate Regression. Source passage: Ch_13/Ch_13.md, lines 514-533; manuscript p. 426.
