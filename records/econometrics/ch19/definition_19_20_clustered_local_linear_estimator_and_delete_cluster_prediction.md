[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.20 clustered local linear estimator and delete-cluster prediction errors)

**Depends on:** Definition 19.1, Definition (19.4 local linear estimator)

**Statement.**
Clustered observations are $\left(Y _ {i g}, X _ {i g}\right)$ for individuals $i=1, \ldots, n _ {g}$ in cluster $g=1, \ldots, G$. The model is

$$
    \begin{aligned}
    Y _ {i g} & =m\left(X _ {i g}\right)+e _ {i g} \cr
    𝔼\left[e _ {i g} \mid 𝑿 _ {g}\right] & =0
    \end{aligned}
$$

where $𝑿 _ {g}$ is the stacked $X _ {i g}$. The assumption is that the clusters are mutually independent. Dependence within each cluster is unstructured.

Write

$$
    Z _ {i g}(x)=\binom{1}{X _ {i g}-x} .
$$

Stack $Y _ {i g}, e _ {i g}$ and $Z _ {i g}(x)$ into cluster-level variables $𝒀 _ {g}, 𝒆 _ {g}$ and $𝒁 _ {g}(x)$. Let $𝑲 _ {g}(x)=\mathop{\mathrm{diag}}\nolimits\left\lbrace K\left(\frac{X _ {i g}-x}{h}\right)\right\rbrace$. The local linear estimator can be written as

$$
    \begin{aligned}
    \widehat{\beta}(x) & =\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} K\left(\frac{X _ {i g}-x}{h}\right) Z _ {i g}(x) Z _ {i g}(x)^{\prime}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} K\left(\frac{X _ {i g}-x}{h}\right) Z _ {i g}(x) Y _ {i g}\right) \cr
    & =\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒀 _ {g}\right) . \qquad (19.21)
    \end{aligned}
$$

The local linear estimator $\widehat{m}(x)=\widehat{\beta} _ {1}(x)$ is the intercept in (19.21).

The natural method to obtain prediction errors is by delete-cluster regression. The delete-cluster estimator of $\beta$ is

$$
    \widetilde{\beta} _ {(-g)}(x)=\left(\sum _ {j \neq g} 𝒁 _ {j}(x)^{\prime} 𝑲 _ {j}(x) 𝒁 _ {j}(x)\right)^{-1}\left(\sum _ {j \neq g} 𝒁 _ {j}(x)^{\prime} 𝑲 _ {j}(x) 𝒀 _ {j}\right) . \qquad (19.22)
$$

The delete-cluster estimator of $m(x)$ is the intercept $\widetilde{m} _ {1}(x)=\widetilde{\beta} _ {1(-g)}(x)$ from (19.22). The delete-cluster prediction error for observation $i g$ is

$$
    \widetilde{e} _ {i g}=Y _ {i g}-\widetilde{\beta} _ {1(-g)}\left(X _ {i g}\right) . \qquad (19.23)
$$

Let $\widetilde{𝒆} _ {g}$ be the stacked $\widetilde{e} _ {i g}$ for cluster $g$.

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{\beta}(x)$ in (19.21) requires at least two observations across all $G$ clusters with distinct $X _ {i g}$ in $\lbrace v : K((v - x)/h) \gt 0\rbrace$, while well-posedness of $\widetilde{\beta} _ {(-g)}(X _ {ig})$ in (19.22)–(19.23) requires $G \ge 2$ and at least two observations outside cluster $g$ ($j \ne g$) with distinct $X _ {\ell j}$ in $\lbrace v : K((v - X _ {ig})/h) \gt 0\rbrace$. Notice that the full-cluster conditional mean-independence condition $𝔼[e _ {ig} \mid 𝑿 _ {g}] = 0$ is strictly stronger than marginal $𝔼[e _ {ig} \mid X _ {ig}] = 0$ and is essential here: if $𝔼[e _ {ig} \mid X _ {ig}] = 0$ held while $e _ {i g}$ correlated with peer regressors $X _ {\ell g}$ ($\ell \ne i$) in the same cluster, conditioning on $𝑿$ would fail $𝔼[e _ {ig} \mid 𝑿] = 0$ and bias (19.21). Under mutual independence across clusters $g = 1, \dots, G$ and $𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$, $\widetilde{\beta} _ {1(-g)}(X _ {ig})$ is a function solely of $((𝒀 _ {j}, 𝑿 _ {j})) _ {j \ne g}$ and $X _ {i g}$, so $𝔼[e _ {ig} \mid 𝑿 _ {g}, ((𝒀 _ {j}, 𝑿 _ {j})) _ {j \ne g}] = 𝔼[e _ {ig} \mid 𝑿 _ {g}] = 0$ makes $m(X _ {ig}) - \widetilde{\beta} _ {1(-g)}(X _ {ig})$ conditionally orthogonal to $e _ {i g}$ (whereas leave-one-unit-out $\widetilde{m} _ {-ig}(X _ {ig})$ retains same-cluster outcomes $Y _ {\ell g}$, $\ell \ne i$, whose errors $e _ {\ell g}$ correlate with $e _ {i g}$). Computationally, letting $𝑴(x) := \sum _ {j=1}^{G}𝒁 _ {j}(x)^{\prime}𝑲 _ {j}(x)𝒁 _ {j}(x) \in ℝ^{2 \times 2}$ and $𝑴 _ {g}(x) := 𝒁 _ {g}(x)^{\prime}𝑲 _ {g}(x)𝒁 _ {g}(x) \in ℝ^{2 \times 2}$, $\widetilde{\beta} _ {(-g)}(x) = (𝑴(x) - 𝑴 _ {g}(x))^{-1}(𝑴(x)\widehat{\beta}(x) - 𝒁 _ {g}(x)^{\prime}𝑲 _ {g}(x)𝒀 _ {g})$ requires only subtracting cluster $g$'s ${2 \times 2}$ and ${2 \times 1}$ sufficient statistics at $x = X _ {i g}$.

**Note.** Section 19.20 Clustered Observations. Source passage: Ch_19/Ch_19.md, lines 728-768; manuscript p. 693-694.
