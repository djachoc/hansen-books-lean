[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.19 leverage value)

**Depends on:** Definition (3.11 projection and hat matrix)

**Statement.**
The **leverage** values for the regressor matrix $𝑿$ are the diagonal elements of the projection matrix $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$. There are $n$ leverage values, and are typically written as $h _ {i i}$ for $i=1, \ldots, n$. Since

$$
    𝑷=\left(\begin{array}{c}
    X _ {1}^{\prime} \cr
    X _ {2}^{\prime} \cr
    \vdots \cr
    X _ {n}^{\prime}
    \end{array}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\begin{array}{llll}
    X _ {1} & X _ {2} & \cdots & X _ {n}
    \end{array}\right)
$$

they are

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

The leverage value $h _ {i i}$ is a normalized length of the observed regressor vector $X _ {i}$. They appear frequently in the algebraic and statistical analysis of least squares regression, including leave-one-out regression, influential observations, robust covariance matrix estimation, and cross-validation.

**Note (addendum).** Mathematical completion: Formula (3.40) $h _ {ii} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} = (𝑷) _ {ii}$ requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (extending to $h _ {i i} = (𝑿𝑿^{-}) _ {i i}$ when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$). Because $𝑷$ is invariant under nonsingular reparameterizations $𝒁 = 𝑿𝑪$ (`Definition (3.11 projection and hat matrix)`), every leverage value $h _ {i i}$ depends only on $\mathop{\mathrm{col}}\nolimits(𝑿)$ and equals $\frac{\partial \widehat{Y} _ {i}}{\partial Y _ {i}}$, the exact marginal weight observation $i$ places on its own outcome $Y _ {i}$ in $\widehat{Y} _ {i} = \sum _ {j=1}^{n} P _ {ij}Y _ {j}$.

**Note.** Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1018-1037; manuscript p. 81.
