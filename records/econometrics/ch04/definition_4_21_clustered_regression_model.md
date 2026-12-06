[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.21 clustered regression model)

**Depends on:** Definition (4.21 cluster indexing and notation)

**Statement.**
The model is a linear regression under the assumption

$$
    𝔼\left[𝒆 _ {g} \mid 𝑿 _ {g}\right]=0 . \qquad (4.50)
$$

This is the same as assuming that the individual errors are conditionally mean zero

$$
    𝔼\left[e _ {i g} \mid 𝑿 _ {g}\right]=0
$$

or that the conditional expectation of $𝒀 _ {g}$ given $𝑿 _ {g}$ is linear. As in the independent case equation (4.50) means that the linear regression model is correctly specified. In the clustered regression model this requires that all interaction effects within clusters have been accounted for in the specification of the individual regressors $X _ {i g}$.

**Note (addendum).** Mathematical completion: Cluster-level strict exogeneity $𝔼[𝒆 _ {g} \mid 𝑿 _ {g}] = 𝟎$ a.s. in (4.50) (requiring $𝔼[e _ {ig} \mid X _ {1g}, \dots, X _ {n _ {g}g}] = 0$ a.s. for every $i = 1, \dots, n _ {g}$, with $𝔼\Vert 𝒆 _ {g}\Vert \lt \infty$) is **strictly stronger** than individual-level CEF linearity $𝔼[e _ {ig} \mid X _ {ig}] = 0$: if $n _ {g} \ge 2$, $X _ {1g}, \dots, X _ {n _ {g}g} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, and $Y _ {ig} = \beta X _ {ig} + \delta\bar{X} _ {g} + u _ {ig}$ (${\delta \ne 0}$, $u _ {ig} \perp 𝑿 _ {g}$, $𝔼[u _ {i g}] = 0$), then the individual CEF $𝔼[Y _ {ig} \mid X _ {ig}] = (\beta + n _ {g}^{-1}\delta)X _ {ig}$ is linear in $X _ {i g}$ alone, yet omitting the peer mean $\bar{X} _ {g}$ yields $𝔼[Y _ {ig} - (\beta + n _ {g}^{-1}\delta)X _ {ig} \mid 𝑿 _ {g}] = \delta(\bar{X} _ {g} - n _ {g}^{-1}X _ {ig}) \ne 0$, violating (4.50).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1406-1418; manuscript p. 126.
