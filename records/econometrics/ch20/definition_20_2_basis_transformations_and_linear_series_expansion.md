[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.2 basis transformations and linear series expansion)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
In general, a **linear series regression model** takes the form

$$
    m _ {K}(x)=\beta _ {1} \tau _ {1}(x)+\beta _ {2} \tau _ {2}(x)+\cdots+\beta _ {K} \tau _ {K}(x)
$$

where the functions $\tau _ {j}(x)$ are called the **basis transformations**. The polynomial regression model uses the power basis $\tau _ {j}(x)=x^{j-1}$. The model $m _ {K}(x)$ is called a series regression because it is obtained by sequentially adding the series of variables $\tau _ {j}(x)$.

**Note (addendum).** Mathematical completion: For any nonsingular $K \times K$ matrix $𝑨$ ($\det(𝑨) \ne 0$) and transformed basis $Z _ {K}(x) = 𝑨X _ {K}(x)$, both the population $L^{2}(P _ {X})$ projection $m _ {K}(x)$ and—whenever $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$—the sample fitted regression $\widehat{m} _ {K}(x)$, residual vector $\widehat{𝒆} _ {K}$, leverage scores $h _ {Kii} = Z _ {Ki}^{\prime}(𝒁 _ {K}^{\prime}𝒁 _ {K})^{-1}Z _ {Ki}$, cross-validation criterion $\mathop{\mathrm{CV}}\nolimits(K)$, and HC/CR standard errors $\widehat{s} _ {K}(x)$ are algebraically invariant: $𝒁 _ {K} = 𝑿 _ {K}𝑨^{\prime}$ satisfies $(𝒁 _ {K}^{\prime}𝒁 _ {K})^{-1} = (𝑨^{\prime})^{-1}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}𝑨^{-1}$, so $\widehat{\gamma} _ {K} = (𝑨^{\prime})^{-1}\widehat{\beta} _ {K}$ and $Z _ {K}(x)^{\prime}\widehat{\gamma} _ {K} = X _ {K}(x)^{\prime}\widehat{\beta} _ {K}$ identically for all $x$. In particular, whenever $𝟎 \lt 𝑸 _ {K} \lt \infty$, setting $𝑨 = 𝑸 _ {K}^{-1/2}$ (`Definition (A.13 matrix square root)`) orthonormalizes the basis in $L^{2}(P _ {X})$ so $𝔼[Z _ {K}(X)Z _ {K}(X)^{\prime}] = 𝑰 _ {K}$ without altering any estimator or test statistic (Newey (1997, Section 2)).

**Note.** Defines general basis transformations $\tau _ 1(x), \ldots, \tau _ K(x)$ spanning a linear series regression model $m _ K(x) = \sum _ {j=1}^K \beta _ j \tau _ j(x)$. Section 20.2 Polynomial Regression. Source passage: Ch_20/Ch_20.md, lines 94-100; manuscript p. 708.

**Note (references).** (1) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)
