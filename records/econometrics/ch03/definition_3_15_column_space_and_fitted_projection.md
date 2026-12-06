[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.15 column space and fitted projection)

**Depends on:** Definition (3.11 projection and hat matrix), Definition (3.10 stacked regression model)

**Statement.**
One way to visualize least squares fitting is as a projection operation.

Write the regressor matrix as $𝑿=\left[𝑿 _ {1} \quad 𝑿 _ {2} \quad \ldots \quad 𝑿 _ {k}\right]$ where $𝑿 _ {j}$ is the $j^{t h}$ column of $𝑿$. The range space $ℛ(𝑿)$ of $𝑿$ is the space consisting of all linear combinations of the columns $𝑿 _ {1}, 𝑿 _ {2}, \ldots, 𝑿 _ {k} . ℛ(𝑿)$ is a $k$ dimensional surface contained in $ℝ^{n}$. If $k=2$ then $ℛ(𝑿)$ is a plane. The operator $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$ projects vectors onto $ℛ(𝑿)$. The fitted values $\widehat{𝒀}=𝑷 𝒀$ are the projection of $𝒀$ onto $ℛ(𝑿)$.

**Note (addendum).** Mathematical completion: For $𝑿 = [𝑿 _ {1} \cdots 𝑿 _ {k}] \in ℝ^{n \times k}$, the column (range) space $ℛ(𝑿) := \lbrace 𝑿b : b \in ℝ^{k}\rbrace \subseteq ℝ^{n}$ is a linear subspace of dimension $\dim ℛ(𝑿) = \mathop{\mathrm{rank}}\nolimits(𝑿) \le \min(n, k)$, so $ℛ(𝑿)$ has dimension $k$ (a plane when $k = 2$) **if and only if** $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, which is also required for $𝑷 = 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}$. Moreover, $\widehat{𝒀} = 𝑷𝒀 \in ℛ(𝑿)$ is the unique Euclidean metric projection of $𝒀$ onto $ℛ(𝑿)$ (`Submodule.starProjection` in `Mathlib`; Horn and Johnson (2012, Section 0.6.6)): for every $𝒘 = 𝑿b \in ℛ(𝑿)$, $(\widehat{𝒀} - 𝒘)^{\prime}(𝒀 - \widehat{𝒀}) = (\widehat{\beta} - b)^{\prime}𝑿^{\prime}\widehat{𝒆} = 0$, so $\Vert 𝒀 - 𝒘\Vert _ {2}^{2} = \Vert 𝒀 - \widehat{𝒀}\Vert _ {2}^{2} + \Vert\widehat{𝒀} - 𝒘\Vert _ {2}^{2} \gt \Vert 𝒀 - \widehat{𝒀}\Vert _ {2}^{2}$ whenever $𝒘 \ne \widehat{𝒀}$.

**Note.** Section 3.15 Projections. Source passage: Ch_03/Ch_03.md, lines 775-777; manuscript p. 77.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
